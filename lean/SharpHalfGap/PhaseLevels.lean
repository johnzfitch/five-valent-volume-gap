/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 3.1: the positive eigenvalues of the two
families of Section 1.2 are the numbers `2 d p ω`, `p = M + 1`, where `ω` runs over the `M` positive zeros
of the end value of the shooting recurrence with the resistances and masses `phRho`, `phMu`.
-/
import SharpHalfGap.PhaseShoot
import SharpHalfGap.Even
import VolumeGap.SpinOne

namespace SharpHalfGap

open Matrix Finset Module.End VolumeGap

/-! ### Multiplicities -/

section Count

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- A bipartite symmetric matrix has at most as many positive eigenvalues as a colour class has
sites. -/
lemma card_pos_le (hA : A.IsHermitian) {col : ι → Bool} (hcol : ∀ i j, col i = col j → A i j = 0) :
    (univ.filter fun i => 0 < hA.eigenvalues i).card ≤ Fintype.card {i // col i = false} := by
  set S := univ.filter fun i => 0 < hA.eigenvalues i with hS
  obtain ⟨v, hv⟩ : ∃ v : ι → ι → ℝ, v = fun k => ⇑(hA.eigenvectorBasis k) := ⟨_, rfl⟩
  have hvA : ∀ k, A *ᵥ v k = hA.eigenvalues k • v k := fun k => by
    rw [hv]; exact hA.mulVec_eigenvectorBasis k
  have ho : ∀ s t, v s ⬝ᵥ v t = if s = t then 1 else 0 := fun s t => by
    have := orthonormal_iff_ite.1 hA.eigenvectorBasis.orthonormal s t
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at this
    rw [hv]; exact this
  let f : (S → ℝ) →ₗ[ℝ] ({i // col i = false} → ℝ) :=
    { toFun := fun a j => (∑ s : S, a s • v s) j
      map_add' := fun a b => by
        funext j; simp [add_smul, sum_add_distrib]
      map_smul' := fun c a => by
        funext j; simp [mul_sum, mul_assoc] }
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun a ha => ?_
    set x : ι → ℝ := ∑ s : S, a s • v s with hx
    have h0 : ∀ i, col i = false → x i = 0 := fun i hi => congrFun ha ⟨i, hi⟩
    have h1 : ∀ i, col i = true → (A *ᵥ x) i = 0 := fun i hi =>
      mulVec_eq_zero_of_class (col := fun i => !col i) (fun i j h => hcol i j (by simpa using h))
        (fun i hi => h0 i (by simpa using hi)) (by simpa using hi)
    have h2 : x ⬝ᵥ A *ᵥ x = 0 := sum_eq_zero fun i _ => by
      cases hi : col i
      · rw [h0 i hi, zero_mul]
      · rw [h1 i hi, mul_zero]
    have h3 : x ⬝ᵥ A *ᵥ x = ∑ s : S, hA.eigenvalues s * a s ^ 2 := by
      have e : A *ᵥ x = ∑ s : S, (a s * hA.eigenvalues s) • v s := by
        rw [hx, mulVec_sum]
        exact sum_congr rfl fun s _ => by rw [mulVec_smul, hvA, smul_smul]
      rw [e, hx, sum_dotProduct]
      refine sum_congr rfl fun s _ => ?_
      rw [dotProduct_sum, sum_eq_single s]
      · rw [smul_dotProduct, dotProduct_smul, ho, ite_eq_left rfl]; simp only [smul_eq_mul]; ring
      · intro t _ hts
        rw [smul_dotProduct, dotProduct_smul, ho, ite_eq_right (fun h => hts (Subtype.ext h.symm))]
        simp
      · simp
    have hpos : ∀ s : S, 0 < hA.eigenvalues s := fun s => (mem_filter.1 s.2).2
    rw [h2, eq_comm, sum_eq_zero_iff_of_nonneg fun s _ => mul_nonneg (hpos s).le (sq_nonneg _)] at h3
    funext s
    have := (mul_eq_zero.1 (h3 s (mem_univ s))).resolve_left (hpos s).ne'
    simpa using this
  have := card_le_of_injective ℝ f hinj
  simpa using this

/-- `M` positive eigenvalues of a bipartite matrix with a colour class of at most `M` sites are all
positive eigenvalues, and they are simple. -/
lemma count_of_zeros (hA : A.IsHermitian) {col : ι → Bool} (hcol : ∀ i j, col i = col j → A i j = 0)
    {M : ℕ} (hM : Fintype.card {i // col i = false} ≤ M) {E : Finset ℝ} (hE : E.card = M)
    (hev : ∀ q ∈ E, 0 < q ∧ HasEigenvalue (toLin' A) q) :
    (∀ i, 0 < hA.eigenvalues i → hA.eigenvalues i ∈ E) ∧ (∀ q ∈ E, ∃ i, hA.eigenvalues i = q) ∧
      ∀ (P : ℝ → Prop) [DecidablePred P],
        (univ.filter fun i => 0 < hA.eigenvalues i ∧ P (hA.eigenvalues i)).card =
          (E.filter P).card := by
  set S := univ.filter fun i => 0 < hA.eigenvalues i with hS
  have hex : ∀ q ∈ E, ∃ i, hA.eigenvalues i = q := fun q hq => by
    have : q ∈ spectrum ℝ A := by
      rw [← spectrum_toLin', ← hasEigenvalue_iff_mem_spectrum]; exact (hev q hq).2
    rwa [hA.spectrum_real_eq_range_eigenvalues, Set.mem_range] at this
  have h1 : E ⊆ S.image hA.eigenvalues := fun q hq => by
    obtain ⟨i, hi⟩ := hex q hq
    exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, by rw [hi]; exact (hev q hq).1⟩, hi⟩
  have h2 : S.card ≤ M := (card_pos_le hA hcol).trans hM
  have h3 := card_le_card h1
  have h4 : (S.image hA.eigenvalues).card ≤ S.card := card_image_le
  have h5 : E = S.image hA.eigenvalues := eq_of_subset_of_card_le h1 (by omega)
  have h6 : Set.InjOn hA.eigenvalues S := card_image_iff.1 (by omega)
  refine ⟨fun i hi => ?_, hex, fun P _ => ?_⟩
  · rw [h5]; exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hi⟩)
  · rw [h5, filter_image, card_image_of_injOn (h6.mono fun i hi => (mem_filter.1 hi).1), hS,
      filter_filter]

end Count

/-! ### The two families -/

/-- The resistances (6): `1/i + 1/(p - i)` and `1/i + i/(p² - i²)` at `i + 1`. -/
noncomputable def phRho (d M i : ℕ) : ℝ :=
  if d = 1 then ((M : ℝ) + 1) / ((i + 1) * (M - i)) else
    ((M : ℝ) + 1) ^ 2 / ((i + 1) * ((M - i) * (M + 2 + i)))

/-- The masses (6): `1/i - 1/(p + i)` and `(1/i + 1/(i + 1))/2` at `i + 1`. -/
noncomputable def phMu (d M i : ℕ) : ℝ :=
  if d = 1 then ((M : ℝ) + 1) / ((i + 1) * (M + 2 + i)) else (2 * i + 3) / (2 * ((i + 1) * (i + 2)))

lemma phRho_pos {d M i : ℕ} (hi : i < M) : 0 < phRho d M i := by
  have : (0 : ℝ) < M - i := sub_pos.2 (by exact_mod_cast hi)
  unfold phRho; split_ifs <;> positivity

lemma phMu_pos (d M i : ℕ) : 0 < phMu d M i := by
  unfold phMu; split_ifs <;> positivity

/-- The links of the first family. -/
lemma link_first (a k : ℕ) (h1 : 1 ≤ k) (hk : k < 2 * (a + 1)) :
    halfLink 2 2 a (a + 1) (a + 1) (a + 1) (1 + k) =
      2 * ((a + 1 : ℕ) + 1) * shLink (phRho 1 (a + 1)) (phMu 1 (a + 1)) k := by
  have key : ∀ r m x : ℝ, 0 < r → 0 < m → 0 ≤ x → ((a + 1 : ℕ) + 1 : ℝ) ^ 2 = x * (r * m) →
      2 * √x = 2 * ((a + 1 : ℕ) + 1) * (1 / (√r * √m)) := by
    intro r m x hr hm hx h
    have h2 : ((a + 1 : ℕ) + 1 : ℝ) = √x * (√r * √m) := by
      rw [← Real.sqrt_mul hr.le, ← Real.sqrt_mul hx, ← h, Real.sqrt_sq (by positivity)]
    have := Real.sqrt_pos.2 hr
    have := Real.sqrt_pos.2 hm
    rw [h2]; field_simp
  rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
    have hi : i + 1 < a + 1 := by omega
    have hi' : (0 : ℝ) < a - i := sub_pos.2 (by exact_mod_cast (by omega : i < a))
    have e := even_h0 a (a + 1) (a + 1) 1 i
    have hv : vh a 1 (i + 1) = ((i : ℝ) + 2) * (a - i) := by unfold vh; push_cast; ring
    rw [e, show 2 * (i + 1) = 2 * i + 2 by ring, shLink_even, mul_comm (√(phMu 1 (a + 1) i)), hv]
    refine key _ _ _ (phRho_pos hi) (phMu_pos _ _ _) (mul_nonneg (uu_pos _ _).le (by positivity)) ?_
    have e2 : ((a + 1 : ℕ) : ℝ) - ((i + 1 : ℕ) : ℝ) = a - i := by push_cast; ring
    unfold phRho phMu uu
    rw [ite_eq_left rfl, ite_eq_left rfl, e2]
    push_cast
    field_simp
    ring
  · have hi : i < a + 1 := by omega
    have hi' : (0 : ℝ) < a + 1 - i := sub_pos.2 (by exact_mod_cast hi)
    rw [link_odd, shLink_odd]
    have hx : (((((a + 1 : ℕ) : ℝ) + ((a + 1 : ℕ) : ℝ) + 2) ^ 2 - (((1 : ℕ) : ℝ) + (2 * i + 1)) ^ 2) *
      ((((1 : ℕ) : ℝ) + (2 * i + 1)) ^ 2 - (((a + 1 : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ)) ^ 2) / 16) =
        ((i : ℝ) + 1) ^ 2 * (a + 1 - i) * (a + 3 + i) := by push_cast; ring
    rw [hx]
    refine key _ _ _ (phRho_pos hi) (phMu_pos _ _ _) (by positivity) ?_
    unfold phRho phMu
    rw [ite_eq_left rfl, ite_eq_left rfl]
    push_cast
    field_simp
    ring

/-- Scaling a matrix. -/
lemma hasEigenvalue_smul_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {c w : ℝ}
    (hc : c ≠ 0) : HasEigenvalue (toLin' (c • A)) (c * w) ↔ HasEigenvalue (toLin' A) w := by
  rw [hasEigenvalue_iff_mulVec, hasEigenvalue_iff_mulVec]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [smul_mulVec, mul_smul]
  exact (smul_right_injective _ hc).eq_iff

/-- The first family is a chain. -/
lemma first_reindex (a : ℕ) : ∃ e : Fin (2 * (a + 1)) ≃ gridSite 1 a (a + 1) (a + 1) (a + 1),
    (gridMatrix 2 2 1 a (a + 1) (a + 1) (a + 1)).submatrix e e =
      (2 * ((a + 1 : ℕ) + 1 : ℝ)) •
        jacobi (2 * (a + 1)) (shLink (phRho 1 (a + 1)) (phMu 1 (a + 1))) := by
  have hpar : (1 + a + (a + 1) + (a + 1) + (a + 1)) % 2 = 0 := by omega
  have key : ∀ n d, halfLow a (a + 1) (a + 1) (a + 1) = d →
      halfHigh a (a + 1) (a + 1) (a + 1) - halfLow a (a + 1) (a + 1) (a + 1) = n →
      ∃ e : Fin n ≃ gridSite 1 a (a + 1) (a + 1) (a + 1),
        (gridMatrix 2 2 1 a (a + 1) (a + 1) (a + 1)).submatrix e e =
          jacobi n fun k => halfLink 2 2 a (a + 1) (a + 1) (a + 1) (d + k) := by
    rintro _ _ rfl rfl
    exact ⟨halfEquiv hpar, halfGrid_eq_jacobi 2 2 hpar⟩
  obtain ⟨e, he⟩ := key (2 * (a + 1)) 1 (by simp only [halfLow, pairLow]; omega)
    (by simp only [halfLow, halfHigh, pairLow, pairHigh]; omega)
  refine ⟨e, he.trans ?_⟩
  rw [jacobi_congr fun k h1 h2 => link_first a k h1 h2]
  ext i j
  simp only [jacobi, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The eigenvalues of the first family. -/
lemma first_eigenvalue_iff (a : ℕ) (w : ℝ) :
    HasEigenvalue (toLin' (gridMatrix 2 2 1 a (a + 1) (a + 1) (a + 1)))
        (2 * ((a + 1 : ℕ) + 1 : ℝ) * w) ↔ sZ (phRho 1 (a + 1)) (phMu 1 (a + 1)) w (a + 1) = 0 := by
  obtain ⟨e, he⟩ := first_reindex a
  rw [← hasEigenvalue_submatrix e, he, hasEigenvalue_smul_iff (by positivity)]
  exact chain_eigenvalue_iff a.succ_pos (fun i hi => phRho_pos hi) fun i _ => phMu_pos _ _ _

/-- The colouring of the first family. -/
lemma first_colour (a : ℕ) : ∃ col : gridSite 1 a (a + 1) (a + 1) (a + 1) → Bool,
    (∀ i j, col i = col j → gridMatrix 2 2 1 a (a + 1) (a + 1) (a + 1) i j = 0) ∧
      Fintype.card {i // col i = false} ≤ a + 1 := by
  obtain ⟨e, he⟩ := first_reindex a
  refine ⟨fun p => oddSite _ (e.symm p), fun i j h => ?_, ?_⟩
  · have h1 := congrFun (congrFun he (e.symm i)) (e.symm j)
    rw [submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.smul_apply,
      jacobi_bipartite _ _ _ _ h, smul_zero] at h1
    exact h1
  · refine (Fintype.card_le_of_injective (β := Fin (a + 1))
      (fun p => ⟨(e.symm p.1 : ℕ) / 2, by have := (e.symm p.1).2; omega⟩) ?_).trans (by simp)
    rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    have hp' : ¬Odd (e.symm p : ℕ) := by simpa [oddSite] using hp
    have hq' : ¬Odd (e.symm q : ℕ) := by simpa [oddSite] using hq
    rw [Nat.not_odd_iff] at hp' hq'
    have h' : (e.symm p : ℕ) / 2 = (e.symm q : ℕ) / 2 := congrArg Fin.val h
    exact Subtype.ext (e.symm.injective (Fin.ext (show (e.symm p : ℕ) = e.symm q by omega)))

/-! ### The second family -/

lemma second_lo (M : ℕ) : pencilLo M M M M = 2 := by simp [pencilLo]

lemma second_len (M : ℕ) : pencilLen M M M M = M := by
  unfold pencilLen; rw [second_lo]; omega

lemma second_L (M i : ℕ) : pencilL M M M M i = (i : ℝ) + 1 := by
  unfold pencilL; rw [second_lo]; push_cast; ring

lemma second_minus (M : ℕ) (e : ℝ) : pencilMinus M M M M e = 0 := by simp [pencilMinus]

lemma second_plus {M i : ℕ} (hi : i ≤ M) : pencilPlus M M M M ((i : ℝ) + 1) =
    (i + 1) * ((M - i) * (M + 2 + i)) / 2 := by
  have hi' : (0 : ℝ) ≤ M - i := sub_nonneg.2 (by exact_mod_cast hi)
  have hP : pencilP M M ((i : ℝ) + 1) = (M - i) * (M + 2 + i) * (i + 1) ^ 2 := by
    unfold pencilP
    rw [show (((M : ℝ) + M) / 2 + 1) ^ 2 - ((i : ℝ) + 1) ^ 2 = (M - i) * (M + 2 + i) by ring,
      show ((i : ℝ) + 1) ^ 2 - (((M : ℝ) - M) / 2) ^ 2 = (i + 1) ^ 2 by ring]
    exact max_eq_right (by positivity)
  have h0 : 0 ≤ pencilP M M ((i : ℝ) + 1) := le_max_left _ _
  unfold pencilPlus
  rw [← two_mul, mul_pow, Real.sq_sqrt h0, hP]
  field_simp
  ring

lemma second_plus_rho {M i : ℕ} (hi : i < M) : pencilPlus M M M M ((i : ℝ) + 1) =
    ((M : ℝ) + 1) ^ 2 / (2 * phRho 2 M i) := by
  have hi' : (0 : ℝ) < M - i := sub_pos.2 (by exact_mod_cast hi)
  rw [second_plus hi.le, phRho, ite_eq_right (by norm_num)]
  field_simp

lemma second_mass (M i : ℕ) : pencilMass ((i : ℝ) + 1) = 2 * phMu 2 M i := by
  rw [phMu, ite_eq_right (by norm_num), pencilMass, show (i : ℝ) + 1 + 1 = i + 2 by ring]
  field_simp
  ring

lemma second_row {M i : ℕ} (hi : i < M) (Φ : ℕ → ℝ) : pencilRow M M M M Φ i =
    ((M : ℝ) + 1) ^ 2 / 2 * ((Φ (i + 1) - Φ i) / phRho 2 M i -
      if i + 1 < M then (Φ (i + 2) - Φ (i + 1)) / phRho 2 M (i + 1) else 0) := by
  have h1 := (phRho_pos (d := 2) hi).ne'
  unfold pencilRow
  rw [second_minus, second_minus, second_L, second_L, second_plus_rho hi]
  split_ifs with h
  · have h2 := (phRho_pos (d := 2) h).ne'
    rw [second_plus_rho h]
    field_simp
    ring
  · obtain rfl : i + 1 = M := by omega
    rw [second_plus le_rfl]
    push_cast
    field_simp
    ring

/-- The eigenvalues of the second family. -/
lemma second_eigenvalue_iff {M : ℕ} (hM : 0 < M) {w : ℝ} (hw : 0 < w) :
    HasEigenvalue (toLin' (gridMatrix 2 2 2 M M M M)) (4 * ((M : ℝ) + 1) * w) ↔
      sZ (phRho 2 M) (phMu 2 M) w M = 0 := by
  have hν : 0 < (((M : ℝ) + 1) * w / 2) ^ 2 := by positivity
  have e : 4 * ((M : ℝ) + 1) * w = 8 * √((((M : ℝ) + 1) * w / 2) ^ 2) := by
    rw [Real.sqrt_sq (by positivity)]; ring
  have hp : ((M : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  rw [e, pencil_one (by omega) hν]
  simp only [pencil_weak_iff, second_len, second_L, second_mass M]
  constructor
  · rintro ⟨Φ, hs, hne, hr⟩
    have h0 : Φ 0 = 0 := hs 0 (Or.inl rfl)
    obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℝ, Z = fun i => if i < M then
      (Φ (i + 1) - Φ i) / (w * phRho 2 M i) else 0 := ⟨_, rfl⟩
    have h1 : ∀ i < M, Φ (i + 1) = Φ i + w * phRho 2 M i * Z i := fun i hi => by
      have := (phRho_pos (d := 2) hi).ne'
      rw [hZ]; dsimp only; rw [ite_eq_left hi]; field_simp; ring
    have h2 : ∀ i < M, Z (i + 1) = Z i - w * phMu 2 M i * Φ (i + 1) := fun i hi => by
      have a := (phRho_pos (d := 2) hi).ne'
      have r := hr i hi
      rw [second_row hi] at r
      rw [hZ]; dsimp only; rw [ite_eq_left hi]
      split_ifs at r ⊢ with h
      · have b := (phRho_pos (d := 2) h).ne'
        field_simp at r ⊢
        linear_combination -r
      · field_simp at r ⊢
        linear_combination -r
    have h3 := eq_smul_shoot h0 h1 h2
    have h4 := (h3 M le_rfl).1
    rw [show Z M = 0 by rw [hZ]; simp, eq_comm] at h4
    refine (mul_eq_zero.1 h4).resolve_left fun hz => hne (funext fun i => ?_)
    by_cases hi : i ≤ M
    · rw [(h3 i hi).2, hz]; simp
    · exact hs i (Or.inr (by rw [second_len]; omega))
  · intro h
    refine ⟨fun i => if i ≤ M then sY (phRho 2 M) (phMu 2 M) w i else 0, ?_, fun h0 => ?_,
      fun i hi => ?_⟩
    · rintro i (rfl | hi)
      · simp
      · rw [second_len] at hi; exact ite_eq_right (by omega)
    · have := congrFun h0 1
      simp only [ite_eq_left (show 1 ≤ M from hM), Pi.zero_apply] at this
      rw [show (1 : ℕ) = 0 + 1 by rfl, sY_succ, sY_zero, sZ_zero] at this
      have h3 := mul_pos hw (phRho_pos (d := 2) hM)
      linarith
    · have a := (phRho_pos (d := 2) hi).ne'
      have s := sZ_succ (ρ := phRho 2 M) (μ := phMu 2 M) (w := w) i
      rw [second_row hi]
      dsimp only
      rw [ite_eq_left (show i + 1 ≤ M from hi), ite_eq_left hi.le,
        sY_succ (ρ := phRho 2 M) (μ := phMu 2 M) (w := w) i]
      rw [sY_succ (ρ := phRho 2 M) (μ := phMu 2 M) (w := w) i] at s
      split_ifs with h1 h2
      · have b := (phRho_pos (d := 2) h1).ne'
        rw [sY_succ (ρ := phRho 2 M) (μ := phMu 2 M) (w := w) (i + 1),
          sY_succ (ρ := phRho 2 M) (μ := phMu 2 M) (w := w) i, s]
        field_simp
        ring
      · omega
      · obtain rfl : i + 1 = M := by omega
        rw [h] at s
        have s' : sZ (phRho 2 (i + 1)) (phMu 2 (i + 1)) w i = w * phMu 2 (i + 1) i *
          (sY (phRho 2 (i + 1)) (phMu 2 (i + 1)) w i + w * phRho 2 (i + 1) i *
            sZ (phRho 2 (i + 1)) (phMu 2 (i + 1)) w i) := by linarith
        have : ∀ p r m y z : ℝ, r ≠ 0 → z = w * m * (y + w * r * z) →
            p ^ 2 / 2 * ((y + w * r * z - y) / r - 0) =
              (p * w / 2) ^ 2 * (2 * m * (y + w * r * z)) := by
          intro p r m y z hr hz
          have : (y + w * r * z - y) / r = w * z := by field_simp; ring
          rw [this]
          linear_combination (p ^ 2 / 2 * w) * hz
        exact this _ _ _ _ _ a s'

lemma second_colour (M : ℕ) :
    Fintype.card {p : gridSite 2 M M M M // wallColour p = false} ≤ M := by
  have h1 : ∀ p : {p : gridSite 2 M M M M // wallColour p = false},
      ∃ i < M, (p.1 : ℤ × ℤ) = ((2 : ℤ) + 2 * i, (2 : ℤ) + 2 * i) := by
    rintro ⟨⟨⟨x, y⟩, hp⟩, hc⟩
    have hxy : x = y := by simpa [wallColour] using hc
    subst hxy
    obtain ⟨i, hi, h⟩ := (diag_mem_iff (by omega) x).1 hp
    rw [second_len] at hi
    rw [second_lo] at h
    exact ⟨i, hi, by simp only [h]; rfl⟩
  choose f hf hf2 using h1
  refine (Fintype.card_le_of_injective (β := Fin M) (fun p => ⟨f p, hf p⟩) ?_).trans (by simp)
  intro p q h
  have h' : f p = f q := by simpa using h
  refine Subtype.ext (Subtype.ext ?_)
  rw [hf2, hf2, h']

/-! ### The levels -/

/-- **The positive eigenvalues of the two families.** There are `M`, all simple, and they are
`2 d p ω` for the positive zeros `ω` of the end value. -/
theorem exists_levels {d M : ℕ} (hd : d = 1 ∨ d = 2) (hM : 1 ≤ M)
    (hA : (gridMatrix 2 2 d (M + d - 2) M M M).IsHermitian) : ∃ E : Finset ℝ, E.card = M ∧
      (∀ w, w ∈ E ↔ 0 < w ∧ sZ (phRho d M) (phMu d M) w M = 0) ∧
      (∀ i, 0 < hA.eigenvalues i → hA.eigenvalues i / (2 * d * (M + 1)) ∈ E) ∧
      (∀ w ∈ E, ∃ i, hA.eigenvalues i = 2 * d * (M + 1) * w) ∧
      (∀ (P : ℝ → Prop) [DecidablePred P],
        (univ.filter fun i => 0 < hA.eigenvalues i ∧ P (hA.eigenvalues i)).card =
          (E.filter fun w => P (2 * d * (M + 1) * w)).card) ∧
      IsLeast (E : Set ℝ) (qmin (gridMatrix 2 2 d (M + d - 2) M M M) / (2 * d * (M + 1))) := by
  obtain ⟨E, hE, hmem⟩ := exists_zeros (ρ := phRho d M) (μ := phMu d M) hM
    (fun i hi => phRho_pos hi) fun i _ => phMu_pos _ _ _
  have hd0 : (0 : ℝ) < d := by rcases hd with rfl | rfl <;> norm_num
  have hc : (0 : ℝ) < 2 * d * (M + 1) := by positivity
  obtain ⟨col, hcol, hcl, hev⟩ : ∃ col : gridSite d (M + d - 2) M M M → Bool,
      (∀ i j, col i = col j → gridMatrix 2 2 d (M + d - 2) M M M i j = 0) ∧
      Fintype.card {i // col i = false} ≤ M ∧
      ∀ w, 0 < w → (HasEigenvalue (toLin' (gridMatrix 2 2 d (M + d - 2) M M M))
        (2 * d * (M + 1) * w) ↔ sZ (phRho d M) (phMu d M) w M = 0) := by
    rcases hd with rfl | rfl
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' hM
      obtain ⟨col, h1, h2⟩ := first_colour a
      refine ⟨col, h1, h2, fun w _ => ?_⟩
      have := first_eigenvalue_iff a w
      rw [Nat.cast_one, mul_one]
      exact this
    · refine ⟨fun p => wallColour p, gridMatrix_wallColour, second_colour M, fun w hw => ?_⟩
      have := second_eigenvalue_iff hM hw
      rw [show 2 * ((2 : ℕ) : ℝ) * (M + 1) * w = 4 * (M + 1) * w by push_cast; ring]
      exact this
  have hinj : Function.Injective fun w : ℝ => 2 * d * (M + 1) * w := mul_right_injective₀ hc.ne'
  obtain ⟨h1, h2, h3⟩ := count_of_zeros hA hcol hcl (E := E.image fun w => 2 * d * (M + 1) * w)
    (by rw [card_image_of_injective _ hinj, hE]) (fun q hq => by
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hq
      rw [hmem] at hw
      exact ⟨mul_pos hc hw.1, (hev w hw.1).2 hw.2⟩)
  have h1' : ∀ i, 0 < hA.eigenvalues i → hA.eigenvalues i / (2 * d * (M + 1)) ∈ E := fun i hi => by
    obtain ⟨w, hw, h⟩ := mem_image.1 (h1 i hi)
    rw [← h, mul_div_cancel_left₀ _ hc.ne']; exact hw
  refine ⟨E, hE, hmem, h1', fun w hw => h2 _ (mem_image_of_mem _ hw), fun P _ => ?_, ?_⟩
  · rw [h3 P, filter_image, card_image_of_injective _ hinj]
  · obtain ⟨w, hw⟩ : E.Nonempty := card_pos.1 (by omega)
    have hne : gridMatrix 2 2 d (M + d - 2) M M M ≠ 0 := by
      intro h0
      obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1
        ((hev w ((hmem w).1 hw).1).2 ((hmem w).1 hw).2)
      rw [h0, zero_mulVec] at hx
      exact (smul_ne_zero (mul_pos hc ((hmem w).1 hw).1).ne' hx0) hx.symm
    have hl := qmin_isLeast_pos hne hA hcol
    constructor
    · have h4 : 0 < qmin (gridMatrix 2 2 d (M + d - 2) M M M) / (2 * d * (M + 1)) :=
        div_pos hl.1.2 hc
      refine (hmem _).2 ⟨h4, (hev _ h4).1 ?_⟩
      rw [mul_div_cancel₀ _ hc.ne']; exact hl.1.1
    · intro v hv
      have hv' := (hmem v).1 hv
      rw [div_le_iff₀ hc, mul_comm]
      exact hl.2 ⟨(hev v hv'.1).2 hv'.2, mul_pos hc hv'.1⟩

end SharpHalfGap

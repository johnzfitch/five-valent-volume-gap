/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 3.1: the shooting recurrence
`Y_i = Y_{i-1} + ω ρ_i Z_i`, `Z_{i+1} = Z_i - ω μ_i Y_i` for arbitrary resistances and masses, and the
chain with `2M` sites whose eigenvalues are the zeros of the end value.
All sequences are counted from `0`: `rho i`, `mu i` are the paper's `ρ_{i+1}`, `μ_{i+1}`, and `sZ i` is
the paper's `Z_{i+1}`.
-/
import VolumeGap.EvenChain

namespace SharpHalfGap

open Matrix Finset Module.End VolumeGap

/-- The pair `(Z_{n+1}, Y_n)` of the shooting recurrence. -/
def shoot (ρ μ : ℕ → ℝ) (w : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 => ((shoot ρ μ w n).1 - w * μ n * ((shoot ρ μ w n).2 + w * ρ n * (shoot ρ μ w n).1),
      (shoot ρ μ w n).2 + w * ρ n * (shoot ρ μ w n).1)

/-- `Z_{n+1}`. -/
def sZ (ρ μ : ℕ → ℝ) (w : ℝ) (n : ℕ) : ℝ := (shoot ρ μ w n).1

/-- `Y_n`. -/
def sY (ρ μ : ℕ → ℝ) (w : ℝ) (n : ℕ) : ℝ := (shoot ρ μ w n).2

variable {ρ μ : ℕ → ℝ} {w : ℝ}

@[simp] lemma sZ_zero : sZ ρ μ w 0 = 1 := rfl
@[simp] lemma sY_zero : sY ρ μ w 0 = 0 := rfl
lemma sY_succ (n : ℕ) : sY ρ μ w (n + 1) = sY ρ μ w n + w * ρ n * sZ ρ μ w n := rfl
lemma sZ_succ (n : ℕ) : sZ ρ μ w (n + 1) = sZ ρ μ w n - w * μ n * sY ρ μ w (n + 1) := rfl

/-- Every solution that starts at `Y = 0` is a multiple of the normalised one. -/
lemma eq_smul_shoot {Z Y : ℕ → ℝ} {M : ℕ} (hY0 : Y 0 = 0)
    (hY : ∀ i < M, Y (i + 1) = Y i + w * ρ i * Z i)
    (hZ : ∀ i < M, Z (i + 1) = Z i - w * μ i * Y (i + 1)) :
    ∀ i ≤ M, Z i = Z 0 * sZ ρ μ w i ∧ Y i = Z 0 * sY ρ μ w i := by
  intro i
  induction i with
  | zero => intro _; simp [hY0]
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : Y (i + 1) = Z 0 * sY ρ μ w (i + 1) := by
      rw [hY i (by omega), h1, h2, sY_succ]; ring
    refine ⟨?_, h3⟩
    rw [hZ i (by omega), h3, h1, sZ_succ]; ring

/-- The solution depends only on the coefficients that are used. -/
lemma shoot_congr {ρ' μ' : ℕ → ℝ} {n : ℕ} (h1 : ∀ i < n, ρ i = ρ' i) (h2 : ∀ i < n, μ i = μ' i) :
    sZ ρ μ w n = sZ ρ' μ' w n ∧ sY ρ μ w n = sY ρ' μ' w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega))
    have e : sY ρ μ w (n + 1) = sY ρ' μ' w (n + 1) := by
      rw [sY_succ, sY_succ, a, b, h1 n (by omega)]
    exact ⟨by rw [sZ_succ, sZ_succ, a, e, h2 n (by omega)], e⟩

/-! ### The chain -/

/-- The links `1/√(μ_i ρ_i)`, `1/√(μ_i ρ_{i+1})` of the chain that belongs to the recurrence. -/
noncomputable def shLink (ρ μ : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 1 then 1 / (√(ρ (k / 2)) * √(μ (k / 2))) else 1 / (√(μ (k / 2 - 1)) * √(ρ (k / 2)))

lemma shLink_odd (i : ℕ) : shLink ρ μ (2 * i + 1) = 1 / (√(ρ i) * √(μ i)) := by
  rw [shLink, ite_eq_left (by omega), show (2 * i + 1) / 2 = i by omega]

lemma shLink_even (i : ℕ) : shLink ρ μ (2 * i + 2) = 1 / (√(μ i) * √(ρ (i + 1))) := by
  rw [shLink, ite_eq_right (by omega), show (2 * i + 2) / 2 - 1 = i by omega,
    show (2 * i + 2) / 2 = i + 1 by omega]

/-- An eigenvector of the chain is a multiple of the shooting solution. -/
lemma chain_vector {M : ℕ} (hρ' : ∀ i < M, 0 < ρ i)
    (hμ : ∀ i < M, 0 < μ i) {X : ℕ → ℝ} (hX : ∀ k, 2 * M ≤ k → X k = 0)
    (h : (jacobi (2 * M) (shLink ρ μ) *ᵥ fun j : Fin (2 * M) => X j) =
      w • fun j : Fin (2 * M) => X j) :
    ∃ κ : ℝ, (0 < M → κ * √(ρ 0) = X 0) ∧ κ * sZ ρ μ w M = 0 ∧
      ∀ i < M, X (2 * i) = (-1) ^ i * √(ρ i) * (κ * sZ ρ μ w i) ∧
        X (2 * i + 1) = (-1) ^ i * √(μ i) * (κ * sY ρ μ w (i + 1)) := by
  have hrow : ∀ k, k < 2 * M → w * X k =
      (if k = 0 then 0 else shLink ρ μ k * X (k - 1)) + shLink ρ μ (k + 1) * X (k + 1) := by
    intro k hk
    have := congrFun h ⟨k, hk⟩
    rw [jacobi_mulVec_apply _ hX] at this
    exact this.symm
  have hs : ∀ i : ℕ, ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := fun i => by rw [← mul_pow]; norm_num
  have ha : ∀ i < M, 0 < √(ρ i) := fun i hi => Real.sqrt_pos.2 (hρ' i hi)
  have hb : ∀ i < M, 0 < √(μ i) := fun i hi => Real.sqrt_pos.2 (hμ i hi)
  have ha2 : ∀ i < M, √(ρ i) * √(ρ i) = ρ i := fun i hi => Real.mul_self_sqrt (hρ' i hi).le
  have hb2 : ∀ i < M, √(μ i) * √(μ i) = μ i := fun i hi => Real.mul_self_sqrt (hμ i hi).le
  obtain ⟨Z, hZd⟩ : ∃ Z : ℕ → ℝ, Z = fun i => (-1) ^ i * X (2 * i) / √(ρ i) := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y : ℕ → ℝ, Y = fun i => if i = 0 then 0 else
    (-1) ^ (i - 1) * X (2 * i - 1) / √(μ (i - 1)) := ⟨_, rfl⟩
  have hY0 : Y 0 = 0 := by rw [hYd]; simp
  have hYs : ∀ i, Y (i + 1) = (-1) ^ i * X (2 * i + 1) / √(μ i) := fun i => by
    rw [hYd]; dsimp only; rw [ite_eq_right (by omega)]; rfl
  have hZs : ∀ i, Z i = (-1) ^ i * X (2 * i) / √(ρ i) := fun i => by rw [hZd]
  have h1 : ∀ i < M, Y (i + 1) = Y i + w * ρ i * Z i := by
    intro i hi
    have r := hrow (2 * i) (by omega)
    have a := (ha i hi).ne'
    have b := (hb i hi).ne'
    have e := ha2 i hi
    rw [hYs, hZs]
    rcases i with _ | i
    · rw [hY0]
      simp only [mul_zero, ite_true, zero_add, pow_zero, one_mul] at r ⊢
      rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, shLink_odd] at r
      generalize √(ρ 0) = A at *
      rw [← e]
      field_simp at r ⊢
      linear_combination -r
    · have b' := (hb i (by omega)).ne'
      rw [ite_eq_right (by omega), show 2 * (i + 1) - 1 = 2 * i + 1 by omega, shLink_odd,
        show 2 * (i + 1) = 2 * i + 2 by ring, shLink_even] at r
      rw [hYs, show 2 * (i + 1) = 2 * i + 2 by ring, pow_succ]
      generalize √(ρ (i + 1)) = A at *
      rw [← e]
      field_simp at r ⊢
      linear_combination r
  have h2 : ∀ i < M, Z (i + 1) = Z i - w * μ i * Y (i + 1) := by
    intro i hi
    have r := hrow (2 * i + 1) (by omega)
    have a := (ha i hi).ne'
    have b := (hb i hi).ne'
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, shLink_odd, show 2 * i + 1 + 1 = 2 * i + 2 by ring,
      shLink_even] at r
    have e := hb2 i hi
    rw [hYs, hZs, hZs, show 2 * (i + 1) = 2 * i + 2 by ring, pow_succ]
    generalize √(μ i) = B at *
    rw [← e]
    by_cases hiM : i + 1 < M
    · have a' := (ha (i + 1) hiM).ne'
      field_simp at r ⊢
      linear_combination r
    · rw [hX (2 * i + 2) (by omega)] at r ⊢
      simp only [mul_zero, zero_div, add_zero] at r ⊢
      field_simp at r ⊢
      linear_combination (-1) ^ i * r
  have h3 := eq_smul_shoot hY0 h1 h2
  refine ⟨Z 0, fun hM => ?_, ?_, fun i hi => ⟨?_, ?_⟩⟩
  · have := (ha 0 hM).ne'
    rw [hZs]; simp only [pow_zero, one_mul, mul_zero]; field_simp
  · rw [← (h3 M le_rfl).1, hZs, hX _ le_rfl]; simp
  · have := (ha i hi).ne'
    rw [← (h3 i hi.le).1, hZs]; field_simp; linear_combination -X (2 * i) * hs i
  · have := (hb i hi).ne'
    rw [← (h3 (i + 1) hi).2, hYs]; field_simp; linear_combination -X (2 * i + 1) * hs i

/-- **The eigenvalues of the chain are the zeros of the end value.** -/
theorem chain_eigenvalue_iff {M : ℕ} (hM : 0 < M) (hρ : ∀ i < M, 0 < ρ i) (hμ : ∀ i < M, 0 < μ i) :
    HasEigenvalue (toLin' (jacobi (2 * M) (shLink ρ μ))) w ↔ sZ ρ μ w M = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 h
    obtain ⟨X, hX, rfl⟩ := exists_extension x
    obtain ⟨κ, -, h2, h3⟩ := chain_vector hρ hμ hX hx
    refine (mul_eq_zero.1 h2).resolve_left fun hκ => hx0 ?_
    funext j
    obtain ⟨j, hj⟩ := j
    rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
    · simpa [hκ] using (h3 i (by omega)).1
    · simpa [hκ] using (h3 i (by omega)).2
  · intro h
    obtain ⟨X, hXd⟩ : ∃ X : ℕ → ℝ, X = fun k => if 2 * M ≤ k then 0 else
        if k % 2 = 0 then (-1) ^ (k / 2) * √(ρ (k / 2)) * sZ ρ μ w (k / 2)
        else (-1) ^ (k / 2) * √(μ (k / 2)) * sY ρ μ w (k / 2 + 1) := ⟨_, rfl⟩
    have hX : ∀ k, 2 * M ≤ k → X k = 0 := fun k hk => by rw [hXd]; exact ite_eq_left hk
    have hXe : ∀ i < M, X (2 * i) = (-1) ^ i * √(ρ i) * sZ ρ μ w i := fun i hi => by
      rw [hXd]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show 2 * i / 2 = i by omega]
    have hXo : ∀ i < M, X (2 * i + 1) = (-1) ^ i * √(μ i) * sY ρ μ w (i + 1) := fun i hi => by
      rw [hXd]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]
    have ha : ∀ i < M, 0 < √(ρ i) := fun i hi => Real.sqrt_pos.2 (hρ i hi)
    have hb : ∀ i < M, 0 < √(μ i) := fun i hi => Real.sqrt_pos.2 (hμ i hi)
    have ha2 : ∀ i < M, √(ρ i) ^ 2 = ρ i := fun i hi => Real.sq_sqrt (hρ i hi).le
    have hb2 : ∀ i < M, √(μ i) ^ 2 = μ i := fun i hi => Real.sq_sqrt (hμ i hi).le
    refine hasEigenvalue_iff_mulVec.2 ⟨fun j => X j, fun h0 => ?_, ?_⟩
    · have := congrFun h0 ⟨2 * 0, by omega⟩
      dsimp only at this
      rw [hXe 0 hM] at this
      simp only [pow_zero, one_mul, sZ_zero, mul_one, Pi.zero_apply] at this
      exact (ha 0 hM).ne' this
    · funext j
      obtain ⟨j, hj⟩ := j
      rw [jacobi_mulVec_apply _ hX]
      simp only [Pi.smul_apply, smul_eq_mul]
      rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
      · have hi : i < M := by omega
        have a := (ha i hi).ne'
        have b := (hb i hi).ne'
        have s := sY_succ (ρ := ρ) (μ := μ) (w := w) i
        rw [shLink_odd, hXo i hi, hXe i hi, s, ← ha2 i hi]
        rcases i with _ | i
        · simp only [mul_zero, ite_true, zero_add, sY_zero]
          rw [Real.sqrt_sq (ha 0 hi).le]
          field_simp
        · have b' := (hb i (by omega)).ne'
          rw [ite_eq_right (by omega), show 2 * (i + 1) - 1 = 2 * i + 1 by omega,
            show 2 * (i + 1) = 2 * i + 2 by ring, shLink_even, hXo i (by omega),
            Real.sqrt_sq (ha _ hi).le, pow_succ]
          field_simp
          ring
      · have hi : i < M := by omega
        have a := (ha i hi).ne'
        have b := (hb i hi).ne'
        have s := sZ_succ (ρ := ρ) (μ := μ) (w := w) i
        rw [ite_eq_right (by omega), Nat.add_sub_cancel, shLink_odd, hXo i hi, hXe i hi,
          show 2 * i + 1 + 1 = 2 * i + 2 by ring, shLink_even]
        by_cases hiM : i + 1 < M
        · have a' := (ha (i + 1) hiM).ne'
          rw [show 2 * i + 2 = 2 * (i + 1) by ring, hXe _ hiM, s, pow_succ, ← hb2 i hi,
            Real.sqrt_sq (hb i hi).le]
          field_simp
          ring
        · obtain rfl : i + 1 = M := by omega
          rw [hX (2 * i + 2) (by omega), mul_zero, add_zero]
          rw [h] at s
          have s' : sZ ρ μ w i = w * √(μ i) ^ 2 * sY ρ μ w (i + 1) := by rw [hb2 i hi]; linarith
          rw [s']
          field_simp

lemma chain_vector_zero {M : ℕ} (hM : 0 < M) (hρ : ∀ i < M, 0 < ρ i) (hμ : ∀ i < M, 0 < μ i)
    {x : Fin (2 * M) → ℝ} (h : jacobi (2 * M) (shLink ρ μ) *ᵥ x = w • x)
    (h0 : x ⟨0, by omega⟩ = 0) : x = 0 := by
  obtain ⟨X, hX, rfl⟩ := exists_extension x
  obtain ⟨κ, k1, -, k3⟩ := chain_vector hρ hμ hX h
  have hκ : κ = 0 := by
    have := k1 hM
    rw [show X 0 = 0 from h0] at this
    exact (mul_eq_zero.1 this).resolve_right (Real.sqrt_pos.2 (hρ 0 hM)).ne'
  funext j
  obtain ⟨j, hj⟩ := j
  rcases Nat.even_or_odd' j with ⟨i, rfl | rfl⟩
  · simpa [hκ] using (k3 i (by omega)).1
  · simpa [hκ] using (k3 i (by omega)).2

/-- The eigenvalues of the chain are simple. -/
theorem chain_eigenvalues_injective {M : ℕ} (hρ : ∀ i < M, 0 < ρ i) (hμ : ∀ i < M, 0 < μ i) :
    Function.Injective (jacobi_isHermitian (2 * M) (shLink ρ μ)).eigenvalues := by
  intro a b hab
  by_contra hne
  have hM : 0 < M := by have := a.2; omega
  have h1 := (jacobi_isHermitian (2 * M) (shLink ρ μ)).mulVec_eigenvectorBasis a
  have h2 := (jacobi_isHermitian (2 * M) (shLink ρ μ)).mulVec_eigenvectorBasis b
  have o := (jacobi_isHermitian (2 * M) (shLink ρ μ)).eigenvectorBasis.orthonormal
  have oa := o.2 hne
  have oaa := o.1 a
  have obb := o.1 b
  rw [← hab] at h2
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at oa
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at oaa obb
  simp only [Real.norm_eq_abs, sq_abs] at oaa obb
  revert h1 h2 oa oaa obb
  generalize (jacobi_isHermitian (2 * M) (shLink ρ μ)).eigenvalues a = l
  generalize (jacobi_isHermitian (2 * M) (shLink ρ μ)).eigenvectorBasis a = va
  generalize (jacobi_isHermitian (2 * M) (shLink ρ μ)).eigenvectorBasis b = vb
  intro h1 h2 oa oaa obb
  obtain ⟨x, hx⟩ : ∃ x : Fin (2 * M) → ℝ, x = ⇑va := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin (2 * M) → ℝ, y = ⇑vb := ⟨_, rfl⟩
  rw [← hx] at h1 oa oaa
  rw [← hy] at h2 oa obb
  have h3 := chain_vector_zero (x := y ⟨0, by omega⟩ • x - x ⟨0, by omega⟩ • y) (w := l) hM hρ hμ
    (by rw [mulVec_sub, mulVec_smul, mulVec_smul, h1, h2, smul_sub, smul_comm, smul_comm l (x _)])
    (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
  have h4 : y ⟨0, by omega⟩ = 0 := by
    have := congrArg (fun z => z ⬝ᵥ x) h3
    simp only [sub_dotProduct, smul_dotProduct, zero_dotProduct, oa, smul_zero, sub_zero] at this
    rw [← sum_sq_eq_dotProduct, oaa] at this
    simpa using this
  have h5 := chain_vector_zero hM hρ hμ h2 h4
  rw [h5] at obb
  simp at obb

/-- **The end value has exactly `M` positive zeros.** -/
theorem exists_zeros {M : ℕ} (hM : 0 < M) (hρ : ∀ i < M, 0 < ρ i) (hμ : ∀ i < M, 0 < μ i) :
    ∃ E : Finset ℝ, E.card = M ∧ ∀ w, w ∈ E ↔ 0 < w ∧ sZ ρ μ w M = 0 := by
  set hA := jacobi_isHermitian (2 * M) (shLink ρ μ)
  have hinj := chain_eigenvalues_injective hρ hμ
  have hev : ∀ w, sZ ρ μ w M = 0 ↔ ∃ i, hA.eigenvalues i = w := fun w => by
    rw [← chain_eigenvalue_iff hM hρ hμ]
    have : HasEigenvalue (toLin' (jacobi (2 * M) (shLink ρ μ))) w ↔
        w ∈ spectrum ℝ (jacobi (2 * M) (shLink ρ μ)) := by
      rw [hasEigenvalue_iff_mem_spectrum, spectrum_toLin']
    rw [this, hA.spectrum_real_eq_range_eigenvalues, Set.mem_range]
  have hcol := jacobi_bipartite (2 * M) (shLink ρ μ)
  obtain ⟨F, hF⟩ : ∃ F : Finset ℝ, F = univ.image hA.eigenvalues := ⟨_, rfl⟩
  have hmem : ∀ w, w ∈ F ↔ sZ ρ μ w M = 0 := fun w => by rw [hF, hev]; simp
  have hcard : F.card = 2 * M := by rw [hF, card_image_of_injective _ hinj]; simp
  have hneg : ∀ w, w ∈ F → -w ∈ F := fun w hw => by
    rw [hmem, ← chain_eigenvalue_iff hM hρ hμ] at hw ⊢
    exact hasEigenvalue_neg hcol hw
  have h0 : (0 : ℝ) ∉ F := fun h => by
    rw [hmem] at h
    have : ∀ n, sZ ρ μ 0 n = 1 ∧ sY ρ μ 0 n = 0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [sZ_succ, sY_succ, ih.1, ih.2]; simp
    rw [(this M).1] at h
    exact one_ne_zero h
  refine ⟨F.filter (0 < ·), ?_, fun w => by rw [mem_filter, hmem]; tauto⟩
  have e1 := card_filter_add_card_filter_not (s := F) (fun x => 0 < x)
  have e2 : (F.filter fun x => ¬0 < x).card = (F.filter (0 < ·)).card := by
    refine card_bij (fun a _ => -a) (fun a ha => ?_) (fun a _ b _ h => neg_injective h) fun b hb => ?_
    · rw [mem_filter] at ha ⊢
      have : a ≠ 0 := fun h => h0 (h ▸ ha.1)
      exact ⟨hneg a ha.1, neg_pos.2 (lt_of_le_of_ne (not_lt.1 ha.2) this)⟩
    · rw [mem_filter] at hb
      exact ⟨-b, mem_filter.2 ⟨hneg b hb.1, by linarith [hb.2]⟩, neg_neg b⟩
  omega

end SharpHalfGap

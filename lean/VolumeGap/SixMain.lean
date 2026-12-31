/-
Theorem 8.1 for the operator `A = -8i (X - Y)`: the kernel on the invariant space, and for odd `n` an eigenvalue
below the factorial bound, from the ladder of `VolumeGap.SixLinks`.
-/
import VolumeGap.SixLinks
import VolumeGap.SixBound

namespace VolumeGap

open Matrix Finset Module Racah

/-- `A = -8i (X - Y)` (a copy of `sixOp`). -/
noncomputable def sixA (n : ℕ) : Matrix (SpinIndex (sixSp n)) (SpinIndex (sixSp n)) ℂ :=
  (-8 * Complex.I) • (tripleProduct (sixSp n) 0 1 2 - tripleProduct (sixSp n) 1 3 4)

lemma sixA_eq (n : ℕ) : sixA n = (-8 * Complex.I) • (opX n - opY n) := rfl

lemma six_mem {n : ℕ} {ψ : EuclideanSpace ℂ (SpinIndex (sixSp n))} : ψ ∈ invariantSpace (sixSp n) ↔
    ∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ WithLp.ofLp ψ = 0 := by
  rw [mem_invariantSpace]
  exact forall_congr' fun k => ⟨fun h => congrArg WithLp.ofLp h, fun h => congrArg (WithLp.toLp 2) h⟩

section

variable {n : ℕ} {e : SixSite → SpinIndex (sixSp n) → ℂ} (h : IsSixBasis n e)
include h

/-- An invariant vector vanishes if its coefficients do. -/
lemma IsSixBasis.eq_zero {φ : SpinIndex (sixSp n) → ℂ} (hφ : ∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ φ = 0)
    (hz : ∀ ρ, ∀ i ≤ n, star (e (ρ, i, false)) ⬝ᵥ φ = 0 ∧ star (e (ρ, i, true)) ⬝ᵥ φ = 0) : φ = 0 := by
  rw [h.complete φ hφ]
  refine sum_eq_zero fun p hp => ?_
  obtain ⟨ρ, i, s⟩ := p
  simp only [sixBox, mem_product, mem_univ, mem_range, true_and, and_true] at hp
  have := hz ρ i (by omega)
  cases s
  · rw [this.1, zero_smul]
  · rw [this.2, zero_smul]

/-- The vector with given coefficients. -/
noncomputable def sixVec (n : ℕ) (e : SixSite → SpinIndex (sixSp n) → ℂ) (L R : Bool → ℕ → ℂ) :
    SpinIndex (sixSp n) → ℂ := ∑ p ∈ sixBox n, (if p.2.2 then R p.1 p.2.1 else L p.1 p.2.1) • e p

lemma sixVec_inv (L R : Bool → ℕ → ℂ) (k : Fin 3) :
    (∑ I, spinOn (sixSp n) I k) *ᵥ sixVec n e L R = 0 := by
  rw [sixVec, mulVec_sum]
  exact sum_eq_zero fun p _ => by rw [mulVec_smul, h.inv, smul_zero]

lemma sixVec_coeff {L R : Bool → ℕ → ℂ} (hL : L false 0 = 0) (hR : R false n = 0) (p : SixSite) (hp : p.2.1 ≤ n) :
    star (e p) ⬝ᵥ sixVec n e L R = if p.2.2 then R p.1 p.2.1 else L p.1 p.2.1 := by
  rw [sixVec, dotProduct_sum]
  by_cases hv : SixValid n p
  · rw [sum_eq_single p]
    · rw [dotProduct_smul, h.orth]; simp [hv]
    · intro q _ hq
      rw [dotProduct_smul, h.orth]; simp [hq.symm]
    · exact fun h' => absurd (IsSixBasis.mem_box hv) h'
  · have : (if p.2.2 then R p.1 p.2.1 else L p.1 p.2.1) = 0 := by
      obtain ⟨ρ, i, s⟩ := p
      dsimp only at hp ⊢
      cases ρ
      · cases s
        · have : i = 0 := by
            by_contra h0
            exact hv ⟨hp, fun _ => ⟨fun _ => by change 1 ≤ i; omega, by simp⟩⟩
          simp [this, hL]
        · have : i = n := by
            by_contra h0
            exact hv ⟨hp, fun _ => ⟨by simp, fun _ => by change i < n; omega⟩⟩
          simp [this, hR]
      · exact absurd ⟨hp, by simp⟩ hv
    rw [this]
    exact sum_eq_zero fun q _ => by rw [h.invalid p hv]; simp

lemma IsSixBasis.invalid_L : e (false, 0, false) = 0 := h.invalid _ (by simp [SixValid])
lemma IsSixBasis.invalid_R : e (false, n, true) = 0 := h.invalid _ (by simp [SixValid])

omit h in
lemma scalarXY : IsScalarOp (sixSp n) (opX n - opY n) := scalarX.sub scalarY

/-- For `ψ` in the invariant space `A ψ = 0` means that all equations of the ladder hold. -/
lemma ker_iff {uL uR η : Bool → ℕ → ℂ} (hlad : ∀ φ, (∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ φ = 0) → ∀ ρ i, i ≤ n →
      star (e (ρ, i, false)) ⬝ᵥ ((opX n - opY n) *ᵥ φ) = sixEqL n uL uR η (fun ρ i => star (e (ρ, i, false)) ⬝ᵥ φ)
        (fun ρ i => star (e (ρ, i, true)) ⬝ᵥ φ) ρ i ∧
      star (e (ρ, i, true)) ⬝ᵥ ((opX n - opY n) *ᵥ φ) = sixEqR n uL uR η (fun ρ i => star (e (ρ, i, false)) ⬝ᵥ φ)
        (fun ρ i => star (e (ρ, i, true)) ⬝ᵥ φ) ρ i)
    {φ : SpinIndex (sixSp n) → ℂ} (hφ : ∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ φ = 0) :
    sixA n *ᵥ φ = 0 ↔ ∀ ρ, ∀ i ≤ n,
      sixEqL n uL uR η (fun ρ i => star (e (ρ, i, false)) ⬝ᵥ φ) (fun ρ i => star (e (ρ, i, true)) ⬝ᵥ φ) ρ i = 0 ∧
      sixEqR n uL uR η (fun ρ i => star (e (ρ, i, false)) ⬝ᵥ φ) (fun ρ i => star (e (ρ, i, true)) ⬝ᵥ φ) ρ i = 0 := by
  have h8 : (-8 * Complex.I) ≠ 0 := by simp
  rw [sixA_eq, smul_mulVec, smul_eq_zero, or_iff_right h8]
  constructor
  · intro h0 ρ i hi
    obtain ⟨a, b⟩ := hlad φ hφ ρ i hi
    rw [← a, ← b, h0, dotProduct_zero, dotProduct_zero]
    exact ⟨rfl, rfl⟩
  · intro h0
    refine h.eq_zero (scalarXY.mulVec hφ) fun ρ i hi => ?_
    obtain ⟨a, b⟩ := hlad φ hφ ρ i hi
    rw [a, b]
    exact h0 ρ i hi

end

/-- **Theorem 8.1 (i).** -/
theorem six_kernel_core {n : ℕ} (hn : 1 ≤ n) :
    finrank ℂ ↥(invariantSpace (sixSp n) ⊓ LinearMap.ker (toEuclideanLin (sixA n))) =
      if Even n then 2 else 0 := by
  obtain ⟨e, b1, b2, b3, b4, b5, b6, b7⟩ := exists_six_sites hn
  have h : IsSixBasis n e := ⟨b1, b2, b3, b4, b5, b6, b7⟩
  obtain ⟨uL, uR, η, hd, hlad⟩ := h.ladder hn
  set W := invariantSpace (sixSp n) ⊓ LinearMap.ker (toEuclideanLin (sixA n)) with hW
  have hmem : ∀ ψ : EuclideanSpace ℂ (SpinIndex (sixSp n)), ψ ∈ W ↔
      (∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ WithLp.ofLp ψ = 0) ∧ sixA n *ᵥ WithLp.ofLp ψ = 0 := by
    intro ψ
    rw [hW, Submodule.mem_inf, six_mem, LinearMap.mem_ker]
    exact and_congr_right fun _ => ⟨fun h => congrArg WithLp.ofLp h, fun h => congrArg (WithLp.toLp 2) h⟩
  have huniq : ∀ ψ ∈ W, (Even n → star (e (true, n, false)) ⬝ᵥ WithLp.ofLp ψ = 0 ∧
      star (e (true, n, true)) ⬝ᵥ WithLp.ofLp ψ = 0) → ψ = 0 := by
    intro ψ hψ htop
    obtain ⟨h1, h2⟩ := (hmem ψ).1 hψ
    have h3 := (ker_iff h hlad h1).1 h2
    have := hd.unique hn (by rw [h.invalid_L]; simp) (by rw [h.invalid_R]; simp) (fun ρ i hi => (h3 ρ i hi).1)
      (fun ρ i hi => (h3 ρ i hi).2) htop
    exact (WithLp.ofLp_eq_zero 2).1 (h.eq_zero h1 this)
  split_ifs with he
  · let f : W →ₗ[ℂ] ℂ × ℂ :=
      { toFun := fun ψ => (star (e (true, n, false)) ⬝ᵥ WithLp.ofLp ψ.1, star (e (true, n, true)) ⬝ᵥ WithLp.ofLp ψ.1)
        map_add' := fun x y => by
          simp only [Submodule.coe_add, WithLp.ofLp_add, dotProduct_add, Prod.mk_add_mk]
        map_smul' := fun c x => by
          simp only [Submodule.coe_smul, WithLp.ofLp_smul, dotProduct_smul, RingHom.id_apply, Prod.smul_mk] }
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro ψ hψ
      have := Prod.mk.inj (show (_, _) = ((0 : ℂ), (0 : ℂ)) from hψ)
      exact Subtype.ext (huniq ψ.1 ψ.2 fun _ => this)
    have hsurj : Function.Surjective f := by
      rintro ⟨l₀, r₀⟩
      have hno : ¬ Odd n := Nat.not_odd_iff_even.2 he
      have hr : sixRow n = true := by simp [sixRow, Nat.even_iff.1 he]
      obtain ⟨L, R, h1, h2, h3, h4, h5, h6, -⟩ := hd.solution hn l₀ r₀ fun ho => absurd ho hno
      rw [hr] at h1 h2
      have hinv := sixVec_inv h L R
      have cL : ∀ ρ, ∀ i ≤ n, star (e (ρ, i, false)) ⬝ᵥ sixVec n e L R = L ρ i := fun ρ i hi =>
        sixVec_coeff h h3 h4 (ρ, i, false) hi
      have cR : ∀ ρ, ∀ i ≤ n, star (e (ρ, i, true)) ⬝ᵥ sixVec n e L R = R ρ i := fun ρ i hi =>
        sixVec_coeff h h3 h4 (ρ, i, true) hi
      refine ⟨⟨WithLp.toLp 2 (sixVec n e L R), (hmem _).2 ⟨hinv, (ker_iff h hlad hinv).2 fun ρ i hi => ⟨?_, ?_⟩⟩⟩,
        Prod.ext ((cL _ _ le_rfl).trans h1) ((cR _ _ le_rfl).trans h2)⟩
      · rw [← h5 ρ i hi]
        simp only [sixEqL, sixQ, cL _ i hi, cR _ i hi, cR ρ (i - 1) (by omega)]
      · rw [← h6 ρ i hi fun hc => hno hc.2.2]
        simp only [sixEqR, sixQ, cL _ i hi, cR _ i hi]
        rcases Nat.lt_or_eq_of_le hi with hi' | rfl
        · rw [cL ρ (i + 1) hi']
        · rw [hd.link_end]; simp
    rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq]
    simp
  · have : W = ⊥ := (Submodule.eq_bot_iff W).2 fun ψ hψ => huniq ψ hψ fun h' => absurd h' he
    rw [this, finrank_bot]

/-! ### From a quasimode to an eigenvalue -/

/-- A symmetric operator with trivial kernel and a vector `ψ` with `‖T ψ‖ ≤ δ ‖ψ‖` has an eigenvalue
`0 < |λ| ≤ δ`. -/
lemma exists_small_eigenvalue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) (hker : ∀ x, T x = 0 → x = 0) {ψ : E} (hψ : ψ ≠ 0) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ‖T ψ‖ ≤ δ * ‖ψ‖) : ∃ (l : ℝ) (x : E), x ≠ 0 ∧ T x = (l : ℂ) • x ∧ l ≠ 0 ∧ |l| ≤ δ := by
  set b := hT.eigenvectorBasis rfl with hb
  have hbT : ∀ i, T (b i) = ((hT.eigenvalues rfl i : ℝ) : ℂ) • b i := hT.apply_eigenvectorBasis rfl
  by_contra hcon
  push Not at hcon
  have hbig : ∀ i, δ < |hT.eigenvalues rfl i| := by
    intro i
    have h0 : b i ≠ 0 := b.orthonormal.ne_zero i
    refine hcon _ (b i) h0 (hbT i) fun hz => h0 (hker _ ?_)
    rw [hbT, hz]; simp
  have hin : ∀ i, inner ℂ (b i) (T ψ) = ((hT.eigenvalues rfl i : ℝ) : ℂ) * inner ℂ (b i) ψ := by
    intro i
    rw [← hT, hbT, inner_smul_left, Complex.conj_ofReal]
  obtain ⟨j, hj⟩ : ∃ j, inner ℂ (b j) ψ ≠ 0 := by
    by_contra hall
    push Not at hall
    refine hψ (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_))
    rw [← b.sum_sq_norm_inner_right]
    exact sum_eq_zero fun i _ => by rw [hall i]; simp
  have h1 : δ ^ 2 * ‖ψ‖ ^ 2 < ‖T ψ‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right ψ, ← b.sum_sq_norm_inner_right (T ψ), mul_sum]
    refine sum_lt_sum (fun i _ => ?_) ⟨j, mem_univ _, ?_⟩
    · rw [hin, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact (hbig i).le
    · rw [hin, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      have : 0 < ‖inner ℂ (b j) ψ‖ := norm_pos_iff.2 hj
      gcongr
      exact hbig j
  have h2 : ‖T ψ‖ ^ 2 ≤ (δ * ‖ψ‖) ^ 2 := by gcongr
  rw [mul_pow] at h2
  linarith

/-- Parseval on the invariant space. -/
lemma IsSixBasis.parseval {n : ℕ} {e : SixSite → SpinIndex (sixSp n) → ℂ} (h : IsSixBasis n e)
    {φ : SpinIndex (sixSp n) → ℂ} (hφ : ∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ φ = 0) :
    ‖WithLp.toLp 2 φ‖ ^ 2 = ∑ p ∈ sixBox n, ‖star (e p) ⬝ᵥ φ‖ ^ 2 := by
  have e1 : star φ ⬝ᵥ φ = ∑ p ∈ sixBox n, (star (e p) ⬝ᵥ φ) * star (star (e p) ⬝ᵥ φ) := by
    refine (congrArg (fun v => star φ ⬝ᵥ v) (h.complete φ hφ)).trans ?_
    rw [dotProduct_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [dotProduct_smul, smul_eq_mul, star_dotProduct]
    exact congrArg (star (star φ ⬝ᵥ e p) * ·) (star_star _).symm
  have e2 : star φ ⬝ᵥ φ = ((‖WithLp.toLp 2 φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
    exact sum_congr rfl fun i _ => by rw [← IsSixBasis.mul_star_norm, mul_comm]; rfl
  apply Complex.ofReal_injective
  rw [← e2, e1, Complex.ofReal_sum]
  exact sum_congr rfl fun p _ => IsSixBasis.mul_star_norm _

/-- **Theorem 8.1 (ii).** -/
theorem six_gap_core {n : ℕ} (hn : 7 ≤ n) (ho : Odd n) :
    ∃ μ : ℂ, IsInvEigenvalue (sixSp n) (sixA n) μ ∧ μ ≠ 0 ∧
      ‖μ‖ ≤ 22700 * (((n : ℝ) + 1) * √(2 * n) / 4 + √n / 4) * √12 *
        (((n : ℝ) + 2) ^ (((n : ℝ) - 3) / 2) / ((n - 2).factorial : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨e, b1, b2, b3, b4, b5, b6, b7⟩ := exists_six_sites hn1
  have h : IsSixBasis n e := ⟨b1, b2, b3, b4, b5, b6, b7⟩
  obtain ⟨uL, uR, η, hd, hlad⟩ := h.ladder hn1
  have hr : sixRow n = false := by simp [sixRow, Nat.odd_iff.1 ho]
  obtain ⟨L, R, h1, h2, h3, h4, h5, h6, h7⟩ := hd.solution hn1 1 0 fun _ => rfl
  rw [hr] at h1 h2
  set φ := sixVec n e L R with hφdef
  have hinv : ∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ φ = 0 := sixVec_inv h L R
  have cL : ∀ ρ, ∀ i ≤ n, star (e (ρ, i, false)) ⬝ᵥ φ = L ρ i := fun ρ i hi => sixVec_coeff h h3 h4 (ρ, i, false) hi
  have cR : ∀ ρ, ∀ i ≤ n, star (e (ρ, i, true)) ⬝ᵥ φ = R ρ i := fun ρ i hi => sixVec_coeff h h3 h4 (ρ, i, true) hi
  obtain ⟨g1, g2⟩ := hd.growth hn1 ho (by rw [h1, norm_one]) h2 h5
    (fun ρ i hi => h6 ρ i hi.le fun hc => by omega)
  set A := ‖sixQ uL uR L R true 0‖ with hA
  have hx := sixX_pos hn1
  -- the residual
  have hres : ‖toEuclideanLin (opX n - opY n) (WithLp.toLp 2 φ)‖ ≤ sixX n := by
    have hinv' := (scalarXY (n := n)).mulVec hinv
    have e1 : toEuclideanLin (opX n - opY n) (WithLp.toLp 2 φ) = WithLp.toLp 2 ((opX n - opY n) *ᵥ φ) := rfl
    have hc : ∀ p ∈ sixBox n, p ≠ (true, n, true) → star (e p) ⬝ᵥ ((opX n - opY n) *ᵥ φ) = 0 := by
      rintro ⟨ρ, i, s⟩ hp hne
      simp only [sixBox, mem_product, mem_univ, mem_range, true_and, and_true] at hp
      have hi : i ≤ n := by omega
      obtain ⟨a1, a2⟩ := hlad φ hinv ρ i hi
      cases s
      · rw [a1, ← h5 ρ i hi]
        simp only [sixEqL, sixQ, cL _ i hi, cR _ i hi, cR ρ (i - 1) (by omega)]
      · rw [a2, ← h6 ρ i hi fun hc => hne (by rw [hc.1, hc.2.1])]
        simp only [sixEqR, sixQ, cL _ i hi, cR _ i hi]
        rcases Nat.lt_or_eq_of_le hi with hi' | rfl
        · rw [cL ρ (i + 1) hi']
        · rw [hd.link_end]; simp
    have htop : star (e (true, n, true)) ⬝ᵥ ((opX n - opY n) *ᵥ φ) =
        sixX n * uR true n * (star (uL false n) * 1) := by
      rw [(hlad φ hinv true n le_rfl).2, ← h7 ho]
      simp only [sixEqR, sixQ, cL _ n le_rfl, cR _ n le_rfl]
      rw [hd.link_end]; simp
    rw [e1, ← sq_le_sq₀ (norm_nonneg _) hx.le, h.parseval hinv', sum_eq_single (true, n, true) (fun p hp hne => by
      rw [hc p hp hne]; simp) (fun h' => absurd (IsSixBasis.mem_box ⟨le_rfl, by simp⟩) h'), htop, mul_one, norm_mul,
      norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hx.le]
    have k1 := hd.R_le hn1 true (le_refl n)
    have k2 := hd.L_le hn1 false (le_refl n)
    gcongr
    calc sixX n * ‖uR true n‖ * ‖uL false n‖ ≤ sixX n * 1 * 1 := by gcongr
      _ = sixX n := by ring
  -- the norm of the quasimode
  have hnorm : A ≤ ‖WithLp.toLp 2 φ‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), h.parseval hinv]
    have k1 : ‖L true 0‖ ^ 2 + ‖R true 0‖ ^ 2 ≤ ∑ p ∈ sixBox n, ‖star (e p) ⬝ᵥ φ‖ ^ 2 := by
      have hne : ((true, 0, false) : SixSite) ≠ (true, 0, true) := by simp
      rw [← cL true 0 (by omega), ← cR true 0 (by omega), ← sum_pair (f := fun p => ‖star (e p) ⬝ᵥ φ‖ ^ 2) hne]
      refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => by positivity
      rcases mem_insert.1 hp with rfl | hp
      · exact IsSixBasis.mem_box ⟨by simp, by simp⟩
      · rw [mem_singleton.1 hp]; exact IsSixBasis.mem_box ⟨by simp, by simp⟩
    refine le_trans ?_ k1
    have k2 := hd.unit hn1 true (i := 0) (by omega)
    have k3 : A ≤ ‖uL true 0‖ * ‖L true 0‖ + ‖uR true 0‖ * ‖R true 0‖ := by
      rw [hA, sixQ]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_star, norm_star]
    calc A ^ 2 ≤ (‖uL true 0‖ * ‖L true 0‖ + ‖uR true 0‖ * ‖R true 0‖) ^ 2 := by gcongr
      _ ≤ (‖uL true 0‖ ^ 2 + ‖uR true 0‖ ^ 2) * (‖L true 0‖ ^ 2 + ‖R true 0‖ ^ 2) := by
        nlinarith [sq_nonneg (‖uL true 0‖ * ‖R true 0‖ - ‖uR true 0‖ * ‖L true 0‖)]
      _ = _ := by rw [k2, one_mul]
  -- the restriction to the invariant space
  have hsym : (toEuclideanLin (opX n - opY n)).IsSymmetric := by
    refine isSymmetric_toEuclideanLin_iff.2 ?_
    have a1 : (opX n)ᴴ = opX n := tripleProduct_isHermitian _ (by decide) (by decide) (by decide)
    have a2 : (opY n)ᴴ = opY n := tripleProduct_isHermitian _ (by decide) (by decide) (by decide)
    rw [Matrix.IsHermitian, conjTranspose_sub, a1, a2]
  have hmap : ∀ ψ ∈ invariantSpace (sixSp n), toEuclideanLin (opX n - opY n) ψ ∈ invariantSpace (sixSp n) :=
    fun ψ hψ => six_mem.2 fun k => (scalarXY (n := n)).mulVec (six_mem.1 hψ) k
  have hAT : ∀ ψ, toEuclideanLin (sixA n) ψ = (-8 * Complex.I) • toEuclideanLin (opX n - opY n) ψ := fun ψ => by
    rw [sixA_eq, map_smul, LinearMap.smul_apply]
  have hbot : invariantSpace (sixSp n) ⊓ LinearMap.ker (toEuclideanLin (sixA n)) = ⊥ := by
    refine Submodule.finrank_eq_zero.1 ?_
    rw [six_kernel_core hn1, ite_eq_right (Nat.not_even_iff_odd.2 ho)]
  have hφ0 : (⟨WithLp.toLp 2 φ, six_mem.2 hinv⟩ : invariantSpace (sixSp n)) ≠ 0 := by
    intro h0
    have : WithLp.toLp 2 φ = 0 := congrArg Subtype.val h0
    rw [this, norm_zero] at hnorm
    linarith
  obtain ⟨l, x, hx0, hl, hl0, hle⟩ := exists_small_eigenvalue (T := (toEuclideanLin (opX n - opY n)).restrict hmap)
    (hsym.restrict_invariant hmap) (fun x hx => by
      have k1 : toEuclideanLin (opX n - opY n) x.1 = 0 := congrArg Subtype.val hx
      have k2 : x.1 ∈ invariantSpace (sixSp n) ⊓ LinearMap.ker (toEuclideanLin (sixA n)) :=
        ⟨x.2, LinearMap.mem_ker.2 (by rw [hAT, k1, smul_zero])⟩
      rw [hbot] at k2
      exact Subtype.ext ((Submodule.mem_bot ℂ).1 k2)) hφ0 (δ := sixX n / A) (by positivity) (by
      change ‖toEuclideanLin (opX n - opY n) (WithLp.toLp 2 φ)‖ ≤ sixX n / A * ‖WithLp.toLp 2 φ‖
      refine hres.trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ g1]
      gcongr)
  have hl' : toEuclideanLin (opX n - opY n) x.1 = (l : ℂ) • x.1 := congrArg Subtype.val hl
  refine ⟨-8 * Complex.I * l, ⟨x.1, x.2, fun h0 => hx0 (Subtype.ext h0), ?_⟩, ?_, ?_⟩
  · rw [hAT, hl', smul_smul]
  · simp [hl0]
  · have e1 : ‖(-8 * Complex.I * l : ℂ)‖ = 8 * |l| := by simp
    rw [e1]
    have key := six_closed_form hn g1 g2
    calc 8 * |l| ≤ 8 * (sixX n / A) := by gcongr
      _ = 8 * sixX n / A := by ring
      _ ≤ _ := by rw [div_le_iff₀ g1]; exact key

end VolumeGap

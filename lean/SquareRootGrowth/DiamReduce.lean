/-
"Square-root growth for four outer spins of bounded diameter", Section 1: the reductions of the three claims to
estimates for arrays, and the free first row: an array in the kernel of `Z` that vanishes on its first row is zero.
-/
import SquareRootGrowth.DiamGrid

namespace SquareRootGrowth.Diam

open Matrix Finset VolumeGap UniformGap

variable {c : Spins}

lemma xk_pos {t : ℝ} (h1 : c.n < t) (h2 : t < c.b) (h3 : 1 / 2 < t) : 0 < xk c t := by
  have h0 : 0 ≤ c.n := by unfold Spins.n; positivity
  unfold xk linkSq
  refine Real.sqrt_pos.2 (div_pos (mul_pos ?_ ?_) ?_) <;> nlinarith

/-- **The free first row.** -/
lemma czZ_free (hc : Fit c) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) {R : ℕ}
    (h : ∀ p ∈ cls c, p.1 + p.2 + 1 ≤ R → czZ c w p.1 p.2 = 0)
    (h0 : ∀ i l : ℕ, (2 : ℝ) * ((i : ℝ) + l - 1) = 2 * c.n → w i l = 0) :
    ∀ s i l, i + l = s → s ≤ R + 1 → w i l = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro i l hs hR
  by_cases hp : (i, l) ∈ nds c
  swap
  · exact hw i l hp
  have hp' := (mem_nds hc).1 hp
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
  have hk := hc.k_even
  by_cases hf : (2 : ℤ) * (i + l + 1) = |(c.a₄ : ℤ) - c.a₅|
  · refine h0 _ _ ?_
    have : (2 : ℝ) * (i + l + 1) = |(c.a₄ : ℝ) - c.a₅| := by exact_mod_cast hf
    unfold Spins.n; push_cast; linarith
  have hlt : |(c.a₄ : ℤ) - c.a₅| < 2 * (i + l + 1) := by
    refine lt_of_le_of_ne ?_ (Ne.symm hf)
    rw [abs_le]; push_cast at hp'; constructor <;> omega
  have hlt' := abs_lt.1 hlt
  have h1 := h (i, l) ((mem_cls hc).2 (by push_cast at hp'; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega)) (by
    dsimp only; omega)
  simp only [czZ] at h1
  rw [ih (i + l) (by omega) i l rfl (by omega), ih (i + (l + 1)) (by omega) i (l + 1) rfl (by omega),
    ih (i + 1 + l) (by omega) (i + 1) l rfl (by omega)] at h1
  simp only [mul_zero, add_zero, sub_zero, mul_eq_zero] at h1
  refine h1.resolve_left (xk_pos ?_ ?_ ?_).ne'
  · have : |(c.a₄ : ℝ) - c.a₅| < 2 * (i + l + 1) := by exact_mod_cast hlt
    unfold Spins.n; linarith
  · have : (2 : ℝ) * (i + 1) + 2 * (l + 1) - 2 ≤ c.a₄ + c.a₅ := by exact_mod_cast hp'.2.2.2.2.2.2.2.2
    unfold Spins.b; linarith
  · have h1 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h2 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    linarith

lemma cls_zero_of_force {w : ℕ → ℕ → ℝ} (h : forceD c w = 0) : ∀ p ∈ cls c, czZ c w p.1 p.2 = 0 := fun p hp => by
  have := (sum_eq_zero_iff_of_nonneg fun p _ => mul_nonneg (Do_pos c.S p.1 p.2).le (sq_nonneg _)).1 h p hp
  simpa [(Do_pos c.S p.1 p.2).ne'] using this

/-- The inner product of `D⁻¹ v` and `D⁻¹ w`. -/
noncomputable def innD (c : Spins) (v w : ℕ → ℕ → ℝ) : ℝ := ∑ p ∈ nds c, v p.1 p.2 * w p.1 p.2 / Ds c.S p.1 p.2

lemma massD_eq (w : ℕ → ℕ → ℝ) : massD c w = innD c w w := sum_congr rfl fun p _ => by rw [sq]

lemma vct_inn (hc : Fit c) {v w : ℕ → ℕ → ℝ} (hv : OnNds c v) (hw : OnNds c w) :
    vct c v ⬝ᵥ vct c w = innD c v w := by
  have key : ∀ v : ℕ → ℕ → ℝ, ∀ w, OnNds c v → OnNds c w → massD c (fun i l => v i l + w i l) =
      massD c v + 2 * innD c v w + massD c w := fun v w _ _ => by
    unfold massD innD
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => by ring
  have h1 := vct_mass hc hv
  have h2 := vct_mass hc hw
  have h3 := vct_mass hc (w := fun i l => v i l + w i l) fun i l h => by simp only [hv i l h, hw i l h, add_zero]
  have e : vct c (fun i l => v i l + w i l) = vct c v + vct c w := by
    have := vct_sum (c := c) (fun _ : Fin 2 => (1 : ℝ)) ![v, w]
    simpa [Fin.sum_univ_two] using this.symm
  rw [e, add_dotProduct, dotProduct_add, dotProduct_add, key v w hv hw, dotProduct_comm (vct c w) (vct c v)] at h3
  linarith

/-- **Reduction for the gap**, orthogonally to the kernel. -/
theorem gap_of_arr (hc : Fit c) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ w, OnNds c w → (∀ v, OnNds c v → forceD c v = 0 → innD c w v = 0) →
      g ^ 2 * massD c w ≤ 4 * forceD c w) : GapAtLeast (mtx c) g := by
  intro μ hμ h0
  refine (abs_of_nonneg hg).symm.le.trans (sq_le_sq.1 (le_sq_of_class gridMatrix_isHermitian (col := dcol c)
    dcol_link (fun x hx hker => ?_) hμ h0))
  obtain ⟨w, hw, rfl, -⟩ := vct_surj hc x hx
  rw [sum_sq_eq_dotProduct, sum_sq_eq_dotProduct, vct_mass hc hw]
  refine (h w hw fun v hv hf => ?_).trans (vct_force hc hw).symm.le
  rw [← vct_inn hc hw hv]
  have h1 := vct_force hc hv
  rw [hf, mul_zero, dotProduct_self_eq_zero] at h1
  exact hker _ h1

/-- **Reduction for the count.** `P` is a set of linear conditions. -/
theorem count_of_arr (hc : Fit c) {C : ℝ} {N : ℕ} (P : Fin N → ℕ × ℕ → ℝ)
    (h : ∀ w, OnNds c w → (∀ j, ∑ p ∈ nds c, P j p * w p.1 p.2 = 0) → 0 < massD c w →
      C ^ 2 * massD c w < 4 * forceD c w) : levelCount (mtx c) C ≤ N := by
  classical
  let L : (gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → ℝ) →ₗ[ℝ] (Fin N → ℝ) := LinearMap.pi fun j =>
    ∑ p ∈ (nds c).attach, (P j p * ((-1) ^ (p.1.1 + p.1.2) * √(Ds c.S p.1.1 p.1.2))) •
      LinearMap.proj (⟨nst c.S p, (mem_filter.1 (nds_src p.2)).1⟩ : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅)
  refine levelCount_le (dcol_link (c := c)) L fun x hx hx0 hL => ?_
  obtain ⟨w, hw, rfl, hwx⟩ := vct_surj hc x hx
  rw [vct_mass hc hw, vct_force hc hw]
  refine h w hw (fun j => ?_) ?_
  · have h1 := congrFun hL j
    simp only [L, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      Pi.zero_apply, smul_eq_mul] at h1
    rw [← h1, ← sum_attach]
    refine sum_congr rfl fun p _ => ?_
    rw [hwx p p.2 ⟨nst c.S p, (mem_filter.1 (nds_src p.2)).1⟩ rfl]; ring
  · rw [← vct_mass hc hw]; exact dotProduct_self_pos hx0

/-- **Reduction for the levels.** `q` bounds the length of the free first row. -/
theorem levels_of_arr (hc : Fit c) {n q : ℕ} (hq : 2 * q = |(c.a₄ : ℤ) - c.a₅|) {C : ℝ} (hC : 0 ≤ C)
    (W : Fin (n + q) → ℕ → ℕ → ℝ) (hW : ∀ m, OnNds c (W m))
    (h : ∀ r : Fin (n + q) → ℝ, r ≠ 0 → 0 < massD c (fun i l => ∑ m, r m * W m i l) ∧
      4 * forceD c (fun i l => ∑ m, r m * W m i l) ≤ C ^ 2 * massD c (fun i l => ∑ m, r m * W m i l)) :
    n ≤ levelCount (mtx c) C := by
  classical
  let L : (gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ → ℝ) →ₗ[ℝ] (Fin q → ℝ) := LinearMap.pi fun j =>
    if hj : nst c.S (j + 1, q - j) ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ then
      LinearMap.proj (⟨nst c.S (j + 1, q - j), hj⟩ : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) else 0
  refine le_levelCount_ker gridMatrix_isHermitian (dcol_link (c := c)) L (fun x hx h0 hL => ?_) hC
    (fun m => vct c (W m)) (fun m => vct_src (W m)) fun r hr => ?_
  · obtain ⟨w, hw, rfl, hwx⟩ := vct_surj hc x hx
    have h1 := vct_force hc hw
    have h2 : mtx c *ᵥ vct c w = 0 := h0
    rw [h2, zero_dotProduct] at h1
    have h3 := cls_zero_of_force (show forceD c w = 0 by linarith)
    have h4 : ∀ i l, w i l = 0 := fun i l => by
      refine czZ_free hc hw (R := i + l) (fun p hp _ => h3 p hp) (fun i l hil => ?_) _ i l rfl (by omega)
      by_cases hp : (i, l) ∈ nds c
      swap
      · exact hw i l hp
      have hp' := (mem_nds hc).1 hp
      have hiq : i + l = q + 1 := by
        have : (2 : ℝ) * q = |(c.a₄ : ℝ) - c.a₅| := by exact_mod_cast hq
        unfold Spins.n at hil
        have h5 : ((i + l : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h5
      have hs : nst c.S (i, l) ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ := (mem_filter.1 (nds_src hp)).1
      rw [hwx _ hp ⟨nst c.S (i, l), hs⟩ rfl]
      have h6 := congrFun hL ⟨i - 1, by omega⟩
      have e : ((i - 1 : ℕ) + 1, q - (i - 1)) = (i, l) := by ext <;> dsimp only <;> omega
      simp only [L, LinearMap.pi_apply, Pi.zero_apply] at h6
      rw [dite_eq_left (by rw [e]; exact hs)] at h6
      simp only [LinearMap.proj_apply] at h6
      have e2 : (⟨nst c.S (i, l), hs⟩ : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) =
          ⟨nst c.S ((i - 1 : ℕ) + 1, q - (i - 1)), by rw [e]; exact hs⟩ := Subtype.ext (by dsimp only; rw [e])
      rw [e2, h6, mul_zero]
    funext q
    simp only [vct, lft, Pi.zero_apply]
    rw [sum_eq_zero, zero_div]
    intro p _
    rw [h4]; simp
  · have hw : OnNds c fun i l => ∑ m, r m * W m i l := fun i l hp =>
      sum_eq_zero fun m _ => by rw [hW m i l hp, mul_zero]
    obtain ⟨h1, h2⟩ := h r hr
    rw [vct_sum]
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [← vct_mass hc hw, h0, zero_dotProduct] at h1; exact lt_irrefl _ h1
    · rw [vct_mass hc hw]
      exact (vct_force hc hw).le.trans h2

end SquareRootGrowth.Diam

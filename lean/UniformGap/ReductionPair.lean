/-
"A Uniform Volume Gap at Equal Weights", Section 3.2: from an eigenvalue of the grid matrix to a unit singular
pair, and the consequence of Lemma 2.2 for a multiplier with a positive weight on a full colour.
-/
import UniformGap.ReductionChain
import UniformGap.Multiplier

namespace UniformGap

open VolumeGap Finset Matrix Module.End

variable {c : Spins}

/-- An eigenvalue `μ ≠ 0` of `4T` gives a unit singular pair with the singular value `|μ|`. -/
lemma red_singular {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅)) μ) (h0 : μ ≠ 0) :
    ∃ v e : ℤ × ℤ → ℝ, (∀ p ∉ c.src, v p = 0) ∧ (∀ p ∉ c.tgt, e p = 0) ∧
      ∑ p ∈ c.src, v p ^ 2 = 1 ∧ ∑ p ∈ c.tgt, e p ^ 2 = 1 ∧
      (∀ q ∈ c.tgt, √(c.Dsq q) * c.Z (fun p => √(c.Dsq p) * v p) q = |μ| * e q) ∧
      ∀ p ∈ c.src, √(c.Dsq p) * c.Z (fun q => √(c.Dsq q) * e q) p = |μ| * v p := by
  classical
  obtain ⟨w, hw0, hw⟩ := hasEigenvalue_iff_mulVec.1 hμ
  set W : ℤ × ℤ → ℝ := fun q => if h : q ∈ c.sites then w ⟨q, h⟩ else 0 with hW
  have hWs : ∀ p ∉ c.sites, W p = 0 := fun p hp => by simp [hW, hp]
  have hWe : ∀ p : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, W p = w p := fun p => by
    have : (p : ℤ × ℤ) ∈ c.sites := p.2
    simp [hW, this]
  have heig : ∀ p ∈ c.sites, √(c.Dsq p) * c.Z (fun q => √(c.Dsq q) * W q) p = μ * W p := by
    intro p hp
    have hp' : p ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ := hp
    have h1 := congrFun hw ⟨p, hp'⟩
    rw [Pi.smul_apply, smul_eq_mul, ← hWe] at h1
    rw [← h1]
    unfold Spins.Z
    rw [← red_kernel_sum (A := c.sites) fun q hq => by rw [hWs q hq, mul_zero], mul_sum]
    change ∑ q ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, _ = _
    rw [← Finset.sum_coe_sort]
    refine sum_congr rfl fun q _ => ?_
    change _ = gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅ ⟨p, hp'⟩ q * w q
    rw [gridMatrix_eq_DZD, hWe]
    simp only [abs_one, one_mul]
    ring
  have hst : ∀ p ∈ c.src, p ∉ c.tgt := fun p hp hq => by
    have h1 := (mem_filter.1 hp).2
    rw [(mem_filter.1 hq).2] at h1
    exact absurd h1 (by simp)
  have hcase : ∀ p ∈ c.sites, p ∈ c.src ∨ p ∈ c.tgt := fun p hp => by
    cases h : gridColour c.S p
    · exact Or.inl (mem_filter.2 ⟨hp, h⟩)
    · exact Or.inr (mem_filter.2 ⟨hp, h⟩)
  -- neighbours have the other colour
  have hZ : ∀ (C C' : Finset (ℤ × ℤ)), (C = c.src ∧ C' = c.tgt ∨ C = c.tgt ∧ C' = c.src) →
      ∀ q ∈ C', c.Z (fun p => √(c.Dsq p) * if p ∈ C then W p else 0) q =
        c.Z (fun p => √(c.Dsq p) * W p) q := by
    intro C C' hC q hq
    have key : ∀ r : ℤ × ℤ, ((r.1 = q.1 + 2 ∨ r.1 = q.1 - 2) ∧ r.2 = q.2 ∨
        r.1 = q.1 ∧ (r.2 = q.2 + 2 ∨ r.2 = q.2 - 2)) → (if r ∈ C then W r else 0) = W r := by
      intro r hr
      by_cases hrs : r ∈ c.sites
      · refine ite_eq_left ?_
        rcases hC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine (hcase r hrs).resolve_right fun h => ?_
          have h1 := (mem_filter.1 h).2
          have h2 := (mem_filter.1 hq).2
          simp only [gridColour, decide_eq_true_eq] at h1 h2
          omega
        · refine (hcase r hrs).resolve_left fun h => ?_
          have h1 := (mem_filter.1 h).2
          have h2 := (mem_filter.1 hq).2
          have h3 := (mem_gridSite.1 hrs).2.2.2.2.2
          simp only [gridColour, decide_eq_false_iff_not] at h1 h2
          omega
      · rw [hWs r hrs]; simp
    unfold Spins.Z linkOp
    dsimp only
    rw [key (_, _) (by dsimp only; omega), key (_, _) (by dsimp only; omega),
      key (_, _) (by dsimp only; omega), key (_, _) (by dsimp only; omega)]
  obtain ⟨ε, hε, hε2⟩ : ∃ ε : ℝ, |μ| * ε = μ ∧ ε ^ 2 = 1 := by
    rcases abs_choice μ with h | h
    · exact ⟨1, by rw [h, mul_one], by norm_num⟩
    · exact ⟨-1, by rw [h]; ring, by norm_num⟩
  have hε' : μ * ε = |μ| := by
    calc μ * ε = |μ| * ε * ε := by rw [hε]
      _ = |μ| * ε ^ 2 := by ring
      _ = |μ| := by rw [hε2, mul_one]
  set v₀ : ℤ × ℤ → ℝ := fun p => if p ∈ c.src then W p else 0 with hv₀
  set e₀ : ℤ × ℤ → ℝ := fun p => ε * if p ∈ c.tgt then W p else 0 with he₀
  have Zsmul : ∀ (t : ℝ) (f : ℤ × ℤ → ℝ) (p : ℤ × ℤ), c.Z (fun q => √(c.Dsq q) * (t * f q)) p =
      t * c.Z (fun q => √(c.Dsq q) * f q) p := fun t f p => by unfold Spins.Z linkOp; ring
  have h1 : ∀ q ∈ c.tgt, √(c.Dsq q) * c.Z (fun p => √(c.Dsq p) * v₀ p) q = |μ| * e₀ q := by
    intro q hq
    rw [hZ c.src c.tgt (Or.inl ⟨rfl, rfl⟩) q hq, heig q (mem_filter.1 hq).1]
    simp only [he₀, hq, ite_true]
    rw [← mul_assoc, hε]
  have h2 : ∀ p ∈ c.src, √(c.Dsq p) * c.Z (fun q => √(c.Dsq q) * e₀ q) p = |μ| * v₀ p := by
    intro p hp
    rw [Zsmul, hZ c.tgt c.src (Or.inr ⟨rfl, rfl⟩) p hp, mul_left_comm, heig p (mem_filter.1 hp).1]
    simp only [hv₀, hp, ite_true]
    rw [← hε']; ring
  have hv0 : ∀ p ∉ c.src, v₀ p = 0 := fun p hp => by simp [hv₀, hp]
  have he0 : ∀ p ∉ c.tgt, e₀ p = 0 := fun p hp => by simp [he₀, hp]
  have hss : c.src ⊆ c.sites := filter_subset _ _
  have hts : c.tgt ⊆ c.sites := filter_subset _ _
  have hμ0 : 0 < |μ| := abs_pos.2 h0
  -- equal norms
  have hn : ∑ p ∈ c.src, v₀ p ^ 2 = ∑ p ∈ c.tgt, e₀ p ^ 2 := by
    refine mul_left_cancel₀ hμ0.ne' ?_
    have e1 : |μ| * ∑ p ∈ c.src, v₀ p ^ 2 =
        ∑ p ∈ c.sites, √(c.Dsq p) * v₀ p * c.Z (fun q => √(c.Dsq q) * e₀ q) p := by
      rw [← sum_subset hss fun p _ hp => by rw [hv0 p hp]; ring, mul_sum]
      exact sum_congr rfl fun p hp => by linear_combination -(v₀ p) * h2 p hp
    have e2 : |μ| * ∑ p ∈ c.tgt, e₀ p ^ 2 =
        ∑ p ∈ c.sites, √(c.Dsq p) * e₀ p * c.Z (fun q => √(c.Dsq q) * v₀ q) p := by
      rw [← sum_subset hts fun p _ hp => by rw [he0 p hp]; ring, mul_sum]
      exact sum_congr rfl fun p hp => by linear_combination -(e₀ p) * h1 p hp
    rw [e1, e2]
    exact red_Z_symm (f := fun p => √(c.Dsq p) * v₀ p) (g := fun p => √(c.Dsq p) * e₀ p)
      (fun p hp => by simp only [hv0 p fun h => hp (hss h), mul_zero])
      (fun p hp => by simp only [he0 p fun h => hp (hts h), mul_zero])
  have hpos : 0 < ∑ p ∈ c.src, v₀ p ^ 2 := by
    refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun hz => hw0 ?_
    have z1 := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hz.symm
    have z2 := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (hn.symm.trans hz.symm)
    funext p
    rw [← hWe p, Pi.zero_apply]
    rcases hcase p p.2 with hp | hp
    · have := z1 p hp
      simpa [hv₀, hp] using this
    · have := z2 p hp
      have hε0 : ε ≠ 0 := fun h => by rw [h] at hε2; norm_num at hε2
      simpa [he₀, hp, hε0] using this
  set s := √(∑ p ∈ c.src, v₀ p ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hpos
  have hs2 : s ^ 2 = ∑ p ∈ c.src, v₀ p ^ 2 := Real.sq_sqrt hpos.le
  refine ⟨fun p => s⁻¹ * v₀ p, fun p => s⁻¹ * e₀ p, fun p hp => by simp [hv0 p hp],
    fun p hp => by simp [he0 p hp], ?_, ?_, fun q hq => ?_, fun p hp => ?_⟩
  · simp_rw [mul_pow]
    rw [← mul_sum, ← hs2, inv_pow, inv_mul_cancel₀ (by positivity)]
  · simp_rw [mul_pow]
    rw [← mul_sum, ← hn, ← hs2, inv_pow, inv_mul_cancel₀ (by positivity)]
  · rw [Zsmul, mul_left_comm, h1 q hq]; ring
  · rw [Zsmul, mul_left_comm, h2 p hp]; ring

/-- The final arithmetic of (13). -/
lemma red_final {G lam : ℝ} (hG : 1 ≤ G) (hlam : 0 < lam)
    (h : G / 312 ≤ 8 * G * lam + 2 * Real.pi * lam ^ 2) : 1 / 10 ^ 5 ≤ lam := by
  by_contra hcon
  push Not at hcon
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have h1 : lam ^ 2 ≤ 1 / 10 ^ 5 * lam := by nlinarith
  have h2 : 2 * Real.pi * lam ^ 2 ≤ 7 * (1 / 10 ^ 5 * lam) :=
    mul_le_mul (by linarith) h1 (sq_nonneg _) (by norm_num)
  nlinarith

lemma red_HN (c : Spins) : 1 ≤ c.H * (c.a + c.b) := by
  have h1 : 1 ≤ c.H := by unfold Spins.H Spins.J; linarith [(Nat.cast_nonneg c.S : (0 : ℝ) ≤ c.S)]
  have h2 : 1 ≤ c.a + c.b := by
    have := (Nat.cast_nonneg c.a₂ : (0 : ℝ) ≤ c.a₂)
    have := (Nat.cast_nonneg c.a₃ : (0 : ℝ) ≤ c.a₃)
    have := (Nat.cast_nonneg c.a₄ : (0 : ℝ) ≤ c.a₄)
    have := (Nat.cast_nonneg c.a₅ : (0 : ℝ) ≤ c.a₅)
    unfold Spins.a Spins.b; linarith
  nlinarith

/-- **Equation (13)** on the sources. -/
lemma red_src {μ : ℝ} (hμ : HasEigenvalue (toLin' (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅)) μ)
    (h0 : μ ≠ 0) (hS : 1 ≤ c.S) (h2 : Even (c.a₂ + c.a₃)) {α β : ℝ → ℝ} (hs : c.SrcSigns α β)
    (hL : ∀ q ∈ c.tgt, |α (eu q) - 1 * c.fU (eu q)| + |β (ed q)| ≤ 4 * c.H)
    (hW : ∀ p ∈ c.src, c.H * (c.a + c.b) / 312 ≤ c.W α β p * c.Dsq p) : 1 / 10 ^ 5 ≤ |μ| := by
  obtain ⟨v, e, hv, he, hv1, he1, hve, hev⟩ := red_singular hμ h0
  have hN := red_HN c
  have hN0 : 0 ≤ c.a + c.b := by unfold Spins.a Spins.b; positivity
  have key := comm_src c hS h2 hs hL hN0 (fun φ hφ => red_Z_norm hφ) (abs_pos.2 h0) hv he hv hv1 he1
    hve hev fun q _ => by unfold Spins.Z linkOp; ring
  rw [hv1, Real.sqrt_one, mul_one, abs_one, mul_one] at key
  refine red_final hN (abs_pos.2 h0) (le_trans ?_ (key.trans (le_of_eq (by ring))))
  calc _ = ∑ p ∈ c.src, c.H * (c.a + c.b) / 312 * v p ^ 2 := by rw [← mul_sum, hv1, mul_one]
    _ ≤ _ := sum_le_sum fun p hp => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hW p hp) (sq_nonneg _)

/-- **Equation (13)** on `𝒫`, half-odd `J`. -/
lemma red_tgt {μ : ℝ} (hμ : HasEigenvalue (toLin' (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅)) μ)
    (h0 : μ ≠ 0) (hS : Odd c.S) (h2 : Even (c.a₂ + c.a₃)) {α β : ℝ → ℝ} (hs : c.TgtSigns α β)
    (hL : ∀ q ∈ c.src, |α (eu q) - (-1) * c.fU (eu q)| + |β (ed q)| ≤ 4 * c.H)
    (hW : ∀ p ∈ c.tgt, c.H * (c.a + c.b) / 312 ≤ c.W α β p * c.Dsq p) : 1 / 10 ^ 5 ≤ |μ| := by
  obtain ⟨v, e, hv, he, hv1, he1, hve, hev⟩ := red_singular hμ h0
  have hN := red_HN c
  have hN0 : 0 ≤ c.a + c.b := by unfold Spins.a Spins.b; positivity
  have key := comm_tgt c hS h2 hs hL hN0 (fun φ hφ => red_Z_norm hφ) (abs_pos.2 h0) he hv he he1 hv1
    hev hve fun q _ => by unfold Spins.Z linkOp; ring
  rw [he1, Real.sqrt_one, mul_one, abs_neg, abs_one, mul_one] at key
  refine red_final hN (abs_pos.2 h0) (le_trans ?_ (key.trans (le_of_eq (by ring))))
  calc _ = ∑ p ∈ c.tgt, c.H * (c.a + c.b) / 312 * e p ^ 2 := by rw [← mul_sum, he1, mul_one]
    _ ≤ _ := sum_le_sum fun p hp => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hW p hp) (sq_nonneg _)

end UniformGap

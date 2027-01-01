/-
The lower bound of `form_limit`, part 2: the products of the scalar modes with the sines `sin (R t / 2)`, `R > 0` of the parity of `dn`, are
complete on `(0, 1) × (0, π)`. The scalar mode depends on `R`, by the two lists of free ends.
-/
import FreeEnd.LowerBasis

namespace FreeEnd.Lower.Sum

open MeasureTheory Set FreeEnd FreeEnd.Upper FreeEnd.Lower.Basis Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-- The wave number of a record: `j` plus the offset. -/
noncomputable def kk (m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) : ℝ := q.2 + offset m dn lam q.1

/-- The moment with `sin (R t / 2)`. -/
noncomputable def mom (R : ℕ) (f : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..Real.pi, f t * Real.sin (R / 2 * t)

/-- The coefficient of a record. -/
noncomputable def coef (m dn : ℕ) (lam : ℤ) (u : ℝ × ℝ → ℝ) (q : ℕ × ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, mom q.1 (fun t => u (x, t)) * md (leftFree m dn q.1) (kk m dn lam q) x

open Classical in
/-- The inverse of the squared norm of the mode. -/
noncomputable def wt (m dn : ℕ) (lam : ℤ) (q : ℕ × ℕ) : ℝ := 2 / Real.pi * if kk m dn lam q = 0 then 1 else 2

theorem wt_nonneg (q : ℕ × ℕ) : 0 ≤ wt m dn lam q := by
  have := Real.pi_pos
  unfold wt; split_ifs <;> positivity

theorem offset_eq (R : ℕ) : offset m dn lam R = del (leftFree m dn R) (rightFree lam R) / 2 := by
  unfold offset del
  by_cases h1 : leftFree m dn R <;> by_cases h2 : rightFree lam R <;> simp [h1, h2]

/-- Completeness in `x`. -/
theorem hasSum_x (R : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    HasSum (fun j : ℕ => wt m dn lam (R, j) * (∫ x in (0 : ℝ)..1, f x * md (leftFree m dn R) (kk m dn lam (R, j)) x) ^ 2)
      (2 / Real.pi * ∫ x in (0 : ℝ)..1, f x ^ 2) := by
  classical
  convert (parseval (leftFree m dn R) (rightFree lam R) hf).mul_left (2 / Real.pi) using 2 with j
  have h : kk m dn lam (R, j) = j + del (leftFree m dn R) (rightFree lam R) / 2 := by rw [kk, offset_eq]
  have h2 : (kk m dn lam (R, j) = 0) = (2 * j + del (leftFree m dn R) (rightFree lam R) = 0) := by
    rw [h, eq_iff_iff]
    constructor
    · intro h3
      have : ((2 * j + del (leftFree m dn R) (rightFree lam R) : ℕ) : ℝ) = 0 := by push_cast; linarith
      exact_mod_cast this
    · intro h3
      have : ((2 * j + del (leftFree m dn R) (rightFree lam R) : ℕ) : ℝ) = 0 := by exact_mod_cast h3
      push_cast at this; linarith
  rw [wt, h]
  simp only [← h, h2]
  ring

/-- The frequencies of the parity of `dn`. -/
def freq (dn i : ℕ) : ℕ := 2 * i + if dn % 2 = 1 then 1 else 2

theorem freq_rec (dn i j : ℕ) : IsRecord dn (freq dn i, j) := by
  unfold IsRecord freq; split_ifs <;> constructor <;> simp only <;> omega

theorem freq_inj (dn : ℕ) : Function.Injective (freq dn) := fun i j h => by unfold freq at h; omega

/-- Completeness in `t`. -/
theorem hasSum_t (dn : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    HasSum (fun i : ℕ => 2 / Real.pi * mom (freq dn i) f ^ 2) (∫ t in (0 : ℝ)..Real.pi, f t ^ 2) := by
  have hpi := Real.pi_pos
  have h := (parseval False (dn % 2 = 1) (f := fun x => f (Real.pi * x)) (by fun_prop)).mul_left Real.pi
  have e1 : Real.pi * ∫ x in (0 : ℝ)..1, f (Real.pi * x) ^ 2 = ∫ t in (0 : ℝ)..Real.pi, f t ^ 2 := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := fun t => f t ^ 2) Real.pi
    simpa using this
  rw [e1] at h
  convert h using 2 with i
  have hd : (del False (dn % 2 = 1) : ℕ) = if dn % 2 = 1 then 1 else 2 := by unfold del; simp
  have hR : ((freq dn i : ℕ) : ℝ) / 2 = i + del False (dn % 2 = 1) / 2 := by rw [hd, freq]; push_cast; ring
  have h0 : ¬(2 * i + del False (dn % 2 = 1) = 0) := by
    have h1 : 0 < del False (dn % 2 = 1) := by unfold del; by_cases h : dn % 2 = 1 <;> simp [h]
    omega
  have e2 : mom (freq dn i) f = Real.pi * ∫ x in (0 : ℝ)..1, f (Real.pi * x) * md False (i + del False (dn % 2 = 1) / 2) x := by
    have := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := fun t => f t * Real.sin (freq dn i / 2 * t)) Real.pi
    rw [mul_zero, mul_one] at this
    rw [mom, ← this]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [md, ite_false, ← hR]
    congr 2; ring
  rw [e2]
  simp only [h0, ite_false]
  field_simp

theorem continuous_mom (R : ℕ) {u : ℝ × ℝ → ℝ} (hu : Continuous u) : Continuous fun x => mom R fun t => u (x, t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

/-- If all finite sums of squared coefficients are at most `θ`, so is the squared norm. -/
theorem norm_le {u : ℝ × ℝ → ℝ} (hu : Continuous u) {θ : ℝ}
    (h : ∀ Q : Finset (ℕ × ℕ), (∀ q ∈ Q, IsRecord dn q) → ∑ q ∈ Q, wt m dn lam q * coef m dn lam u q ^ 2 ≤ θ) :
    ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..Real.pi, u (x, t) ^ 2 ≤ θ := by
  have hpi := Real.pi_pos
  have hs : ∀ x, Continuous fun t => u (x, t) := fun x => by fun_prop
  have hq : ∀ i, Continuous fun x => 2 / Real.pi * mom (freq dn i) (fun t => u (x, t)) ^ 2 := fun i =>
    continuous_const.mul ((continuous_mom (freq dn i) hu).pow 2)
  -- finitely many frequencies
  have h1 : ∀ S : Finset ℕ, ∫ x in (0 : ℝ)..1, ∑ i ∈ S, 2 / Real.pi * mom (freq dn i) (fun t => u (x, t)) ^ 2 ≤ θ := fun S => by
    rw [intervalIntegral.integral_finsetSum fun i _ => (hq i).intervalIntegrable _ _]
    simp_rw [intervalIntegral.integral_const_mul]
    have h2 : Tendsto (fun N => ∑ i ∈ S, ∑ j ∈ Finset.range N, wt m dn lam (freq dn i, j) * coef m dn lam u (freq dn i, j) ^ 2) atTop
        (𝓝 (∑ i ∈ S, 2 / Real.pi * ∫ x in (0 : ℝ)..1, mom (freq dn i) (fun t => u (x, t)) ^ 2)) :=
      tendsto_finsetSum _ fun i _ => (hasSum_x (m := m) (dn := dn) (lam := lam) (freq dn i) (continuous_mom (freq dn i) hu)).tendsto_sum_nat
    refine le_of_tendsto' h2 fun N => ?_
    have h3 := h ((S ×ˢ Finset.range N).map ⟨fun p => (freq dn p.1, p.2), fun p p' hp => by
      simp only [Prod.mk.injEq] at hp; exact Prod.ext (freq_inj dn hp.1) hp.2⟩) fun q hq => by
        obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hq
        exact freq_rec dn p.1 p.2
    rw [Finset.sum_map, Finset.sum_product] at h3
    exact h3
  have h4 : Tendsto (fun N => ∫ x in (0 : ℝ)..1, ∑ i ∈ Finset.range N, 2 / Real.pi * mom (freq dn i) (fun t => u (x, t)) ^ 2) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..Real.pi, u (x, t) ^ 2)) := by
    have hc : Continuous fun x => ∫ t in (0 : ℝ)..Real.pi, u (x, t) ^ 2 :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => ∫ t in (0 : ℝ)..Real.pi, u (x, t) ^ 2)
      (.of_forall fun N => ?_) (.of_forall fun N => .of_forall fun x _ => ?_) (hc.intervalIntegrable _ _) (.of_forall fun x _ => ?_)
    · exact (continuous_finsetSum _ fun i _ => hq i).aestronglyMeasurable
    · have h5 := hasSum_t dn (hs x)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => by positivity)]
      exact sum_le_hasSum _ (fun i _ => by positivity) h5
    · exact (hasSum_t dn (hs x)).tendsto_sum_nat
  exact le_of_tendsto' h4 fun N => h1 _

/-- **The count.** If the weighted sums of the squared values are at most `y²`, and the coefficients of the records with values below `ℓ`
vanish, then `ℓ ‖u‖ ≤ y`. -/
theorem level_le {u : ℝ × ℝ → ℝ} (hu : Continuous u) {y l : ℝ} (hl : 0 < l)
    (h : ∀ Q : Finset (ℕ × ℕ), (∀ q ∈ Q, IsRecord dn q) → ∑ q ∈ Q, recordValue m dn lam q ^ 2 * (wt m dn lam q * coef m dn lam u q ^ 2) ≤ y ^ 2)
    (h0 : ∀ q, IsRecord dn q → recordValue m dn lam q < l → coef m dn lam u q = 0) :
    l ^ 2 * ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..Real.pi, u (x, t) ^ 2 ≤ y ^ 2 := by
  have h1 := norm_le (m := m) (dn := dn) (lam := lam) hu (θ := y ^ 2 / l ^ 2) fun Q hQ => by
    rw [le_div_iff₀ (by positivity), Finset.sum_mul]
    refine (Finset.sum_le_sum fun q hq => ?_).trans (h Q hQ)
    have hw := mul_nonneg (wt_nonneg (m := m) (dn := dn) (lam := lam) q) (sq_nonneg (coef m dn lam u q))
    rcases lt_or_ge (recordValue m dn lam q) l with h2 | h2
    · rw [h0 q (hQ q hq) h2]; simp
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le h2 2) hw
  rwa [le_div_iff₀ (by positivity), mul_comm] at h1

end FreeEnd.Lower.Sum

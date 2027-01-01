/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: two complete systems of exact pairs, one for each end, whose traces on the line in the middle are close
to turned waves with different angles, leave no singular pair of the cut operator.
-/
import LevelCrossing.ThirdSpread

namespace LevelCrossing.ThirdEnd

open HalfStrip Set Filter Topology MeasureTheory PhaseRule.LinearTest ThirdPot ThirdBasis ThirdEvo ThirdStep ThirdMode

variable {L σ : ℝ} {F G : H}

/-- The operator with the rows `e j` from `L²(0, π)` to the square summable sequences has the norm `δ` at most. -/
def Syn (e : ℕ → ℝ → ℝ) (δ : ℝ) : Prop := ∀ g : ℝ → ℝ, MemLp g 2 nu → ∀ n, ∑ j ∈ Finset.range n, (∫ t, e j t * g t ∂nu) ^ 2 ≤ δ ^ 2 * ∫ t, g t ^ 2 ∂nu

/-- The angle of the wave with the frequency `fr j` on the line `s`. -/
noncomputable def angle (σ : ℝ) (θ : ℕ → ℝ) (j : ℕ) (s : ℝ) : ℝ := σ / (2 * fr j) * s + θ j

/-- A complete system of exact pairs for one end, with the angles `θ`, whose traces are close to turned waves for `s` in `I`. -/
def Traces (U : ℝ × ℝ → ℝ) (σ : ℝ) (E : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → Prop) (I : Set ℝ) (θ : ℕ → ℝ) : Prop :=
  ∃ φ ψ φs ψs φt ψt : ℕ → ℝ × ℝ → ℝ, (∀ j, Mode U σ (φ j) (ψ j) (φs j) (ψs j) (φt j) (ψt j)) ∧ (∀ j, E (φ j) (ψ j)) ∧
    ∀ s ∈ I, Syn (fun j t => φt j (s, t) - fr j * (Real.cos (angle σ θ j s) * Real.cos (fr j * t))) (1 / 10) ∧
      Syn (fun j t => ψt j (s, t) - fr j * (Real.sin (angle σ θ j s) * Real.sin (fr j * t))) (1 / 10)

/-- The rows on one line. -/
def Rows (σ : ℝ) (θ : ℕ → ℝ) (F G : ℝ × ℝ → ℝ) (s : ℝ) : Prop := ∀ n, ∑ j ∈ Finset.range n,
  (fr j * (Real.cos (angle σ θ j s) * ThirdEvo.co true G j s + Real.sin (angle σ θ j s) * ThirdEvo.co false F j s)) ^ 2 ≤ 1 / 50 * mass F G s

theorem rows_of {U : ℝ × ℝ → ℝ} {E : (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ) → Prop} {I S : Set ℝ} {θ : ℕ → ℝ} (hI : I ⊆ S) (hI0 : I ⊆ Ioi 0) (T : Traces U σ E I θ)
    (hrow : ∀ φ ψ φs ψs φt ψt : ℝ × ℝ → ℝ, Mode U σ φ ψ φs ψs φt ψt → E φ ψ →
      ∀ᵐ s, s ∈ S → ∫ t in Ioo 0 Real.pi, (φt (s, t) * G (s, t) + ψt (s, t) * F (s, t)) = 0) : ∀ᵐ s, s ∈ I → Rows σ θ F G s := by
  obtain ⟨φ, ψ, φs, ψs, φt, ψt, hM, hE, hS⟩ := T
  have h1 := ae_all_iff.2 fun j => hrow _ _ _ _ _ _ (hM j) (hE j)
  filter_upwards [h1, section_memLp F, section_memLp G] with s h1 mF mG hs n
  have hs0 : 0 < s := hI0 hs
  replace mF := mF hs0
  replace mG := mG hs0
  obtain ⟨S1, S2⟩ := hS s hs
  have b1 := S1 _ mG n
  have b2 := S2 _ mF n
  have cont : ∀ g : ℝ × ℝ → ℝ, ContinuousOn g Dm → MemLp (fun t => g (s, t)) 2 nu := fun g hg => by
    have h2 : ContinuousOn (fun t => g (s, t)) (Icc 0 Real.pi) := hg.comp (by fun_prop) fun t ht => mem_Dm_of_pos hs0 ht
    obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn h2
    exact MemLp.of_bound ((h2.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) N
      ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hN t (Ioo_subset_Icc_self ht))
  have key : ∀ j, fr j * (Real.cos (angle σ θ j s) * ThirdEvo.co true G j s + Real.sin (angle σ θ j s) * ThirdEvo.co false F j s) =
      -((∫ t, (φt j (s, t) - fr j * (Real.cos (angle σ θ j s) * Real.cos (fr j * t))) * G (s, t) ∂nu) +
        ∫ t, (ψt j (s, t) - fr j * (Real.sin (angle σ θ j s) * Real.sin (fr j * t))) * F (s, t) ∂nu) := fun j => by
    have i1 : Integrable (fun t => φt j (s, t) * G (s, t)) nu := (cont _ (hM j).cFt).integrable_mul mG
    have i2 : Integrable (fun t => ψt j (s, t) * F (s, t)) nu := (cont _ (hM j).cGt).integrable_mul mF
    have i3 : Integrable (fun t => G (s, t) * ang true j t) nu := mG.integrable_mul (memLp_ang true j)
    have i4 : Integrable (fun t => F (s, t) * ang false j t) nu := mF.integrable_mul (memLp_ang false j)
    have h2 := h1 j (hI hs)
    rw [integral_add i1 i2] at h2
    have e1 : ∫ t, (φt j (s, t) - fr j * (Real.cos (angle σ θ j s) * Real.cos (fr j * t))) * G (s, t) ∂nu =
        (∫ t, φt j (s, t) * G (s, t) ∂nu) - fr j * Real.cos (angle σ θ j s) * ThirdEvo.co true G j s := by
      unfold ThirdEvo.co
      rw [← integral_const_mul, ← integral_sub i1 (i3.const_mul _)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [ang_true]; ring
    have e2 : ∫ t, (ψt j (s, t) - fr j * (Real.sin (angle σ θ j s) * Real.sin (fr j * t))) * F (s, t) ∂nu =
        (∫ t, ψt j (s, t) * F (s, t) ∂nu) - fr j * Real.sin (angle σ θ j s) * ThirdEvo.co false F j s := by
      unfold ThirdEvo.co
      rw [← integral_const_mul, ← integral_sub i2 (i4.const_mul _)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [ang_false]; ring
    rw [e1, e2]
    have h3 : (∫ t, φt j (s, t) * G (s, t) ∂nu) + ∫ t, ψt j (s, t) * F (s, t) ∂nu = 0 := h2
    linear_combination h3
  simp only [key]
  have h3 : ∀ x y : ℝ, (-(x + y)) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := fun x y => by nlinarith [sq_nonneg (x - y)]
  refine (Finset.sum_le_sum fun j _ => h3 _ _).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold mass
  linarith

/-- One frequency, two lines. -/
theorem pointwise {r A B z f z' f' m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ r * |Real.sin (A - B)|) :
    m ^ 2 * (f ^ 2 + z ^ 2) ≤ 2 * (r * (Real.cos A * z + Real.sin A * f)) ^ 2 + 21 / 10 * (r * (Real.cos B * z' + Real.sin B * f')) ^ 2 +
      42 * ((r * (f' - f)) ^ 2 + (r * (z' - z)) ^ 2) := by
  have h1 : m ^ 2 ≤ r ^ 2 * Real.sin (A - B) ^ 2 := by
    have := pow_le_pow_left₀ hm0 hm 2
    rwa [mul_pow, sq_abs] at this
  set u := Real.cos A * z + Real.sin A * f with hu
  set w := Real.cos B * z + Real.sin B * f with hw
  set w' := Real.cos B * z' + Real.sin B * f' with hw'
  have sA := Real.sin_sq_add_cos_sq A
  have sB := Real.sin_sq_add_cos_sq B
  have h2 : Real.sin (A - B) ^ 2 * (f ^ 2 + z ^ 2) ≤ 2 * u ^ 2 + 2 * w ^ 2 := by
    have e1 : Real.sin (A - B) * z = Real.sin A * w - Real.sin B * u := by rw [Real.sin_sub, hu, hw]; ring
    have e2 : Real.sin (A - B) * f = Real.cos B * u - Real.cos A * w := by rw [Real.sin_sub, hu, hw]; ring
    have e3 : Real.sin (A - B) ^ 2 * (f ^ 2 + z ^ 2) = (Real.cos B * u - Real.cos A * w) ^ 2 + (Real.sin A * w - Real.sin B * u) ^ 2 := by
      rw [← e1, ← e2]; ring
    rw [e3]
    have e4 : (Real.cos B * u - Real.cos A * w) ^ 2 + (Real.sin A * w - Real.sin B * u) ^ 2 + ((Real.cos B * u + Real.cos A * w) ^ 2 + (Real.sin A * w + Real.sin B * u) ^ 2) =
        2 * (Real.sin B ^ 2 + Real.cos B ^ 2) * u ^ 2 + 2 * (Real.sin A ^ 2 + Real.cos A ^ 2) * w ^ 2 := by ring
    rw [sA, sB] at e4
    nlinarith [sq_nonneg (Real.cos B * u + Real.cos A * w), sq_nonneg (Real.sin A * w + Real.sin B * u)]
  have h3 : w ^ 2 ≤ 21 / 20 * w' ^ 2 + 21 * ((f' - f) ^ 2 + (z' - z) ^ 2) := by
    set d := Real.cos B * (z' - z) + Real.sin B * (f' - f) with hd
    have e1 : w = w' - d := by rw [hw, hw', hd]; ring
    have e2 : d ^ 2 ≤ (f' - f) ^ 2 + (z' - z) ^ 2 := by
      have : (f' - f) ^ 2 + (z' - z) ^ 2 = d ^ 2 + (Real.sin B * (z' - z) - Real.cos B * (f' - f)) ^ 2 := by
        rw [hd]; linear_combination -((f' - f) ^ 2 + (z' - z) ^ 2) * sB
      rw [this]; exact le_add_of_nonneg_right (sq_nonneg _)
    rw [e1]; nlinarith [sq_nonneg (w' + 20 * d)]
  have h4 := mul_le_mul_of_nonneg_right h1 (add_nonneg (sq_nonneg f) (sq_nonneg z))
  have h5 : r ^ 2 * (Real.sin (A - B) ^ 2 * (f ^ 2 + z ^ 2)) ≤ r ^ 2 * (2 * u ^ 2 + 2 * (21 / 20 * w' ^ 2 + 21 * ((f' - f) ^ 2 + (z' - z) ^ 2))) :=
    mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (sq_nonneg r)
  calc _ ≤ _ := h4
    _ = r ^ 2 * (Real.sin (A - B) ^ 2 * (f ^ 2 + z ^ 2)) := by ring
    _ ≤ _ := h5
    _ = _ := by ring

/-- The two angles stay apart near the line in the middle. -/
theorem apart {θ θ' : ℕ → ℝ} (h : ∀ j, 1 / 4 ≤ fr j * |Real.sin (θ j - θ' j)|) (hσ : 0 ≤ σ) {x y : ℝ} (hxy : σ * |x - y| ≤ 1 / 50) (j : ℕ) :
    6 / 25 ≤ fr j * |Real.sin (angle σ θ j x - angle σ θ' j y)| := by
  have hr : 0 < fr j := by linarith [fr_ge j]
  have e : angle σ θ j x - angle σ θ' j y = (θ j - θ' j) + σ / (2 * fr j) * (x - y) := by unfold angle; ring
  have h1 : |Real.sin (θ j - θ' j)| ≤ |Real.sin (angle σ θ j x - angle σ θ' j y)| + σ / (2 * fr j) * |x - y| := by
    have h2 := Real.abs_sin_sub_sin_le (θ j - θ' j) (angle σ θ j x - angle σ θ' j y)
    have h3 : |θ j - θ' j - (angle σ θ j x - angle σ θ' j y)| = σ / (2 * fr j) * |x - y| := by
      rw [e, sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ / (2 * fr j))]
    have h4 := abs_sub_abs_le_abs_sub (Real.sin (θ j - θ' j)) (Real.sin (angle σ θ j x - angle σ θ' j y))
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hr.le
  have h3 : fr j * (σ / (2 * fr j) * |x - y|) = σ * |x - y| / 2 := by field_simp
  have := h j
  rw [mul_add, h3] at h2
  linarith

end LevelCrossing.ThirdEnd

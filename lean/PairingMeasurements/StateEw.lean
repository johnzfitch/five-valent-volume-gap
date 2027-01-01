/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the exact wave of a sector is a power of the label, `(1 + i)^{-1/2 - 2it}`, times a constant, in the middle (`ew_near`).
-/
import PairingMeasurements.StateShift
import PairingMeasurements.SpecFlat

namespace PairingMeasurements.State

open Finset Radial Wave SectorRow
open Box (sg)

set_option maxHeartbeats 400000 in
theorem ew_near (al be Δ Y : ℝ) (hbe : |be| ≤ al) (hY : 0 ≤ Y) : ∃ (c C : ℝ) (n₀ : ℕ), 0 < c ∧ 0 ≤ C ∧ ∀ D : Dat, Par al be Δ D → n₀ ≤ D.n → ∀ t, |t| ≤ Y → ∃ κ : ℂ, c ≤ ‖κ‖ ∧ ‖κ‖ ≤ C ∧
    ∀ i < D.n, ‖ew D t i - κ * (((√(1 + (i : ℝ)))⁻¹ : ℝ) * Complex.exp (Complex.I * ((-(2 * t * Real.log (1 + i)) : ℝ) : ℂ)))‖ ≤
      C * (√(1 + (i : ℝ)))⁻¹ * (1 / (1 + (i : ℝ)) + 1 / √(D.n : ℝ) + (1 + (i : ℝ)) ^ 2 / (D.n : ℝ) ^ 2) := by
  obtain ⟨c₁, C₁, K₁, n₀, hc₁, hC₁, hK₁, h1⟩ := Spec.flat_point al be Δ hbe
  have hga : (1 / 2 : ℝ) ≤ (al - be + 1) / 2 := by linarith [(abs_le.1 hbe).2]
  have hgb : (1 / 2 : ℝ) ≤ (3 * al + be + 3) / 2 := by linarith [(abs_le.1 hbe).1, (abs_nonneg be).trans hbe]
  obtain ⟨ca, ha, -⟩ := exists_phase hga
  obtain ⟨cb, hb, -⟩ := exists_phase hgb
  obtain ⟨Ka, hKa, ha1, -⟩ := ha Y hY
  obtain ⟨Kb, hKb, hb1, -⟩ := hb Y hY
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (4 * Y ^ 2) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = K₁ / √c₁ * E + √C₁ * (E * (4 * Y ^ 2)) + √C₁ * E * ((Ka + Kb) * Y) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨√c₁ * Real.exp (-(4 * Y ^ 2)), √C₁ * E + Q, max n₀ 1, by positivity, by positivity, fun D hD hn t ht => ?_⟩
  obtain ⟨W, hW1, hW2, hW⟩ := h1 D hD (wgt_weight D) ((le_max_left _ _).trans hn)
  have hW0 : 0 < W := hc₁.trans_le hW1
  have hn1 : (1 : ℝ) ≤ D.n := by exact_mod_cast (le_max_right _ _).trans hn
  have hl0 : ∀ i, |lr D t i| ≤ 4 * Y ^ 2 := fun i => by
    have h2 := lr_ratio Y D ht (Nat.zero_le i)
    rw [lr_zero, sub_zero, Nat.cast_zero, zero_add, div_one] at h2
    exact h2
  have hm : ∀ i, Real.exp (lr D t i) ≤ E := fun i => by rw [hE]; exact Real.exp_le_exp.2 (abs_le.1 (hl0 i)).2
  have hsW : √c₁ ≤ √W := Real.sqrt_le_sqrt hW1
  have hsW' : √W ≤ √C₁ := Real.sqrt_le_sqrt hW2
  have hsc : 0 < √c₁ := Real.sqrt_pos.2 hc₁
  have hsW0 : 0 < √W := hsc.trans_le hsW
  have hph : ∀ x : ℝ, ‖Complex.exp (Complex.I * x)‖ = 1 := fun x => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hκ : ‖((√W * Real.exp (lr D t D.n) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(ca t + cb t) : ℝ) : ℂ))‖ = √W * Real.exp (lr D t D.n) := by
    rw [norm_mul, hph, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨((√W * Real.exp (lr D t D.n) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(ca t + cb t) : ℝ) : ℂ)), ?_, ?_, fun i hi => ?_⟩
  · rw [hκ]
    exact mul_le_mul hsW (Real.exp_le_exp.2 (abs_le.1 (hl0 _)).1) (Real.exp_pos _).le hsW0.le
  · rw [hκ]
    exact (mul_le_mul hsW' (hm _) (Real.exp_pos _).le (Real.sqrt_nonneg _)).trans (le_add_of_nonneg_right hQ0)
  have hu : (0 : ℝ) < 1 + i := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(1 + (i : ℝ)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 hu
  have hr2 : r ^ 2 = 1 + i := by rw [hr]; exact Real.sq_sqrt hu.le
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (1 + (i : ℝ)) + 1 / √(D.n : ℝ) + (1 + (i : ℝ)) ^ 2 / (D.n : ℝ) ^ 2 := ⟨_, rfl⟩
  have hε1 : 1 / (1 + (i : ℝ)) ≤ ε := by
    have : 0 ≤ 1 / √(D.n : ℝ) + (1 + (i : ℝ)) ^ 2 / (D.n : ℝ) ^ 2 := by positivity
    rw [hε]; linarith
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε1
  have hw := w0_pos D (wgt_weight D) hi
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = w0 D i * r := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have b1 : |A - √W| ≤ K₁ / √c₁ * ε := by
    have h3 := hW i hi
    rw [← hε, ← hr2] at h3
    have h4 : A ^ 2 - W = (A - √W) * (A + √W) := by nlinarith [Real.sq_sqrt hW0.le]
    rw [show w0 D i ^ 2 * r ^ 2 - W = A ^ 2 - W by rw [hA]; ring, h4, abs_mul, abs_of_pos (by linarith : 0 < A + √W)] at h3
    rw [div_mul_eq_mul_div, le_div_iff₀ hsc]
    exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans h3
  have b2 : |Real.exp (lr D t i) - Real.exp (lr D t D.n)| ≤ E * (4 * Y ^ 2) * ε := by
    have h3 := lr_ratio Y D ht hi.le
    have h4 : |lr D t i - lr D t D.n| ≤ 4 * Y ^ 2 * ε := by
      rw [abs_sub_comm]
      refine h3.trans ?_
      rw [div_eq_mul_one_div, add_comm (i : ℝ)]
      exact mul_le_mul_of_nonneg_left hε1 (by positivity)
    have h9 : |Real.exp (lr D t i) - Real.exp (lr D t D.n)| ≤ E * |lr D t i - lr D t D.n| := by
      rw [hE]; exact PairingMeasurements.Frame.exp_lip (abs_le.1 (hl0 i)).2 (abs_le.1 (hl0 D.n)).2
    refine h9.trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 hE0.le
  have b3 : ‖Complex.exp (Complex.I * ((-ph D t i : ℝ) : ℂ)) - Complex.exp (Complex.I * ((-(ca t + cb t) - 2 * t * Real.log (1 + i) : ℝ) : ℂ))‖ ≤ (Ka + Kb) * Y * ε := by
    refine (exp_I_sub _ _).trans ?_
    have h3 := ha1 t ht i
    have h4 := hb1 t ht i
    have g1 : ga D = (al - be + 1) / 2 := by rw [ga_eq, hD.al, hD.be]
    have g2 : gb D = (3 * al + be + 3) / 2 := by unfold gb sg; rw [hD.al, hD.be]; ring
    rw [ph_arcs, g1, g2, show -(arcs ((al - be + 1) / 2) t i + arcs ((3 * al + be + 3) / 2) t i) - (-(ca t + cb t) - 2 * t * Real.log (1 + i)) =
      -((arcs ((al - be + 1) / 2) t i - t * Real.log (1 + i) - ca t) + (arcs ((3 * al + be + 3) / 2) t i - t * Real.log (1 + i) - cb t)) by ring, abs_neg]
    refine (abs_add_le _ _).trans ((add_le_add h3 h4).trans ?_)
    rw [← add_div, ← add_mul, div_eq_mul_one_div, add_comm (i : ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hε1 (by positivity) (by positivity)
  rw [← hr, ← hε]
  have e1 : ew D t i = ((r⁻¹ : ℝ) : ℂ) * (((A * Real.exp (lr D t i) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-ph D t i : ℝ) : ℂ))) := by
    unfold ew
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    · rw [hA]; field_simp
    · push_cast; ring
  have e2 : ((√W * Real.exp (lr D t D.n) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(ca t + cb t) : ℝ) : ℂ)) * (((r⁻¹ : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(2 * t * Real.log (1 + i)) : ℝ) : ℂ))) =
      ((r⁻¹ : ℝ) : ℂ) * (((√W * Real.exp (lr D t D.n) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(ca t + cb t) - 2 * t * Real.log (1 + i) : ℝ) : ℂ))) := by
    rw [show Complex.I * ((-(ca t + cb t) - 2 * t * Real.log (1 + i) : ℝ) : ℂ) = Complex.I * ((-(ca t + cb t) : ℝ) : ℂ) + Complex.I * ((-(2 * t * Real.log (1 + i)) : ℝ) : ℂ) by push_cast; ring, Complex.exp_add]
    ring
  rw [e1, e2, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hr0).le]
  have key : ‖((A * Real.exp (lr D t i) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-ph D t i : ℝ) : ℂ)) - ((√W * Real.exp (lr D t D.n) : ℝ) : ℂ) * Complex.exp (Complex.I * ((-(ca t + cb t) - 2 * t * Real.log (1 + i) : ℝ) : ℂ))‖ ≤ Q * ε := by
    have hz1 := hph (-ph D t i)
    generalize Complex.exp (Complex.I * ((-ph D t i : ℝ) : ℂ)) = z1 at *
    generalize Complex.exp (Complex.I * ((-(ca t + cb t) - 2 * t * Real.log (1 + i) : ℝ) : ℂ)) = z2 at *
    have hm1 := hm i
    have hm2 := hm D.n
    have p1 := Real.exp_pos (lr D t i)
    have p2 := Real.exp_pos (lr D t D.n)
    generalize Real.exp (lr D t i) = m1 at *
    generalize Real.exp (lr D t D.n) = m2 at *
    rw [show ((A * m1 : ℝ) : ℂ) * z1 - ((√W * m2 : ℝ) : ℂ) * z2 = (((A - √W) * m1 : ℝ) : ℂ) * z1 + ((√W * (m1 - m2) : ℝ) : ℂ) * z1 + ((√W * m2 : ℝ) : ℂ) * (z1 - z2) by push_cast; ring]
    refine norm_add₃_le.trans ?_
    rw [norm_mul, norm_mul, norm_mul, hz1, mul_one, mul_one, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos p1,
      abs_of_pos hsW0, abs_of_pos (by positivity : 0 < √W * m2)]
    have q1 : |A - √W| * m1 ≤ K₁ / √c₁ * ε * E := mul_le_mul b1 hm1 p1.le (by positivity)
    have q2 : √W * |m1 - m2| ≤ √C₁ * (E * (4 * Y ^ 2) * ε) := mul_le_mul hsW' b2 (abs_nonneg _) (Real.sqrt_nonneg _)
    have q3 : √W * m2 * ‖z1 - z2‖ ≤ √C₁ * E * ((Ka + Kb) * Y * ε) := mul_le_mul (mul_le_mul hsW' hm2 p2.le (Real.sqrt_nonneg _)) b3 (norm_nonneg _) (by positivity)
    rw [hQ]; linarith
  calc r⁻¹ * _ ≤ r⁻¹ * (Q * ε) := mul_le_mul_of_nonneg_left key (inv_pos.2 hr0).le
    _ ≤ (√C₁ * E + Q) * r⁻¹ * ε := by
      have : 0 ≤ √C₁ * E * r⁻¹ * ε := by positivity
      linarith

end PairingMeasurements.State

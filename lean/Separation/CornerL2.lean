/-
The forward half of "Completeness of Separation", the corners: for an integer index `m ≥ 1` a square integrable form has a null singular column.
-/
import Separation.CornerNull
import Separation.NonInt
import Separation.RepGlob

namespace Separation.CornerZ

open Complex Filter Topology Set Metric MeasureTheory PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Herm Separation.Rep ComplexConjugate Matrix

variable {m δ L : ℝ} {q Y Z h : ℂ → ℂ} {F : Fin 2 → ℂ → ℂ} {P Q : Fin 2 → ℂ} {C : Matrix (Fin 2) (Fin 2) ℂ}

/-- A quadratic form in a large variable. -/
lemma form_low {A B D G z : ℂ} {M : ℝ} (hM : M = ‖B‖ + ‖D‖ + ‖G‖) (h1 : 1 ≤ ‖z‖) (h2 : 2 * M ≤ ‖z‖ * ‖A‖) : ‖z‖ ^ 2 * ‖A‖ / 2 ≤ ‖conj z * z * A + conj z * B + z * D + G‖ := by
  have e1 : ‖conj z * z * A‖ = ‖z‖ ^ 2 * ‖A‖ := by rw [norm_mul, norm_mul, RCLike.norm_conj]; ring
  have e2 : ‖conj z * B + z * D + G‖ ≤ ‖z‖ * M := by
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, hM]
    nlinarith [norm_nonneg G]
  have e3 := norm_sub_norm_le (conj z * z * A) (-(conj z * B + z * D + G))
  rw [norm_neg, sub_neg_eq_add, e1, show conj z * z * A + (conj z * B + z * D + G) = conj z * z * A + conj z * B + z * D + G by ring] at e3
  nlinarith [norm_nonneg z]

/-- The lower bound near the corner. -/
theorem corner_low (T : Pair m q Y h Z δ L) (hm : 1 ≤ m) (hF : ∀ a, ∀ w ∈ Om, F a w = P a * Z w + Q a * Y w) (hP : bf C P P ≠ 0) :
    ∃ r₀ > 0, ∃ κ > 0, ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ < r₀ → κ / ‖w‖ ≤ ‖fm C F w‖ := by
  obtain ⟨A, hA, hE⟩ := EE_size T.reg T.sol T.wr T.lin
  have hm0 : 0 < m := by linarith
  have hP0 : 0 < ‖bf C P P‖ := norm_pos_iff.2 hP
  set M := ‖bf C P Q‖ + ‖bf C Q P‖ + ‖bf C Q Q‖ with hM
  have hM0 : 0 ≤ M := by positivity
  set t := 1 / (4 * m) * min 1 (‖bf C P P‖ / (2 * M + 1)) with ht
  have ht0 : 0 < t := by positivity
  -- how small the point must be
  obtain ⟨r₀, h0, h1⟩ : ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r < r₀ → r < δ / 2 ∧ r < t ∧ 2 * A * r ^ (1 / 2 : ℝ) < 1 / (4 * m) := by
    have e1 : Tendsto (fun r : ℝ => 2 * A * r ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := (pow_lim (a := 1 / 2) (by norm_num)).const_mul (2 * A)
      rwa [mul_zero] at this
    obtain ⟨r₁, hr1, hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((Ioo_mem_nhdsGT (half_pos T.reg.pos)) |> fun a => inter_mem a (e1.eventually_lt_const (by positivity : (0 : ℝ) < 1 / (4 * m))))
    exact ⟨min r₁ t, lt_min hr1 ht0, fun r a b => ⟨(hh ⟨a, b.trans_le (min_le_left _ _)⟩).1.2, b.trans_le (min_le_right _ _), (hh ⟨a, b.trans_le (min_le_left _ _)⟩).2⟩⟩
  refine ⟨r₀, h0, 1 / 4 * (1 / (4 * m)) ^ 2 * ‖bf C P P‖ / 2, by positivity, fun w b1 b2 b3 => ?_⟩
  have hr := norm_pos_iff.2 b2
  obtain ⟨c1, c2, c3⟩ := h1 _ hr b3
  have hδ1 := T.reg.le
  have hw : w ∈ Om := half_mem b1 b2 (by linarith)
  have hwδ : ‖w‖ < δ := by linarith [T.reg.pos]
  have hYne := T.reg.ne hw hwδ
  have hYl := T.reg.lower hw hwδ
  set r := ‖w‖ with hrd
  -- the quotient
  set z := Z w / Y w with hz
  have hZ : Z w = Y w * z := by rw [hz]; field_simp
  have hzl : 1 / (4 * m) * r ^ (-(2 * m)) ≤ ‖z‖ := by
    have k1 := hE w b1 b2 (by linarith)
    have k2 : ‖SS m w‖ = 1 / (2 * m) * r ^ (-(2 * m)) := by
      unfold SS
      rw [ite_eq_right hm0.ne', norm_div, norm_neg, show (-2 * m : ℂ) = ((-(2 * m) : ℝ) : ℂ) by push_cast; ring, norm_cpow_real, show (2 * m : ℂ) = ((2 * m : ℝ) : ℂ) by push_cast; ring,
        norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    have k3 : z = EE m Y Z w + SS m w := by unfold EE; ring
    have k4 := norm_sub_norm_le (SS m w) (-EE m Y Z w)
    rw [norm_neg, sub_neg_eq_add, add_comm (SS m w), ← k3, k2] at k4
    have k5 : r ^ (1 / 2 - 2 * m) = r ^ (1 / 2 : ℝ) * r ^ (-(2 * m)) := by rw [← Real.rpow_add hr]; congr 1
    have k6 : 1 ≤ r ^ (1 / 2 : ℝ) * r ^ (-(2 * m)) := by
      rw [← Real.rpow_add hr]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr (by linarith) (by linarith)
    have k7 : A * (1 + r ^ (1 / 2 - 2 * m)) ≤ 1 / (4 * m) * r ^ (-(2 * m)) := by
      rw [k5]
      calc _ ≤ A * (2 * (r ^ (1 / 2 : ℝ) * r ^ (-(2 * m)))) := mul_le_mul_of_nonneg_left (by linarith) hA
        _ = 2 * A * r ^ (1 / 2 : ℝ) * r ^ (-(2 * m)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right c3.le (by positivity)
    have k8 : 1 / (2 * m) = 1 / (4 * m) + 1 / (4 * m) := by field_simp; norm_num
    rw [k8] at k4
    linarith
  have hr1 : r ≤ 1 := by linarith
  have hzr : 1 / (4 * m) / r ≤ ‖z‖ := by
    refine le_trans ?_ hzl
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have g1 : 1 ≤ ‖z‖ := by
    refine le_trans ?_ hzr
    rw [le_div_iff₀ hr, one_mul]
    exact c2.le.trans (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
  have g2 : 2 * M ≤ ‖z‖ * ‖bf C P P‖ := by
    have k1 : r ≤ 1 / (4 * m) * (‖bf C P P‖ / (2 * M + 1)) := c2.le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    have k2 : (2 * M + 1) * r ≤ 1 / (4 * m) * ‖bf C P P‖ := by
      calc _ ≤ (2 * M + 1) * (1 / (4 * m) * (‖bf C P P‖ / (2 * M + 1))) := mul_le_mul_of_nonneg_left k1 (by positivity)
        _ = _ := by field_simp
    have k3 : 1 / (4 * m) / r * ‖bf C P P‖ ≤ ‖z‖ * ‖bf C P P‖ := mul_le_mul_of_nonneg_right hzr hP0.le
    have k4 : 2 * M + 1 ≤ 1 / (4 * m) / r * ‖bf C P P‖ := by rw [div_mul_eq_mul_div, le_div_iff₀ hr]; exact k2
    linarith
  have e : fm C F w = conj (Y w) * Y w * (conj z * z * bf C P P + conj z * bf C P Q + z * bf C Q P + bf C Q Q) := by
    unfold fm
    rw [show (fun a => F a w) = fun a => P a * Z w + Q a * Y w from funext fun a => hF a w hw, hZ]
    simp only [bf_eq, map_add, map_mul]; ring
  rw [e, norm_mul, norm_mul, RCLike.norm_conj]
  have hfl := form_low (A := bf C P P) hM g1 g2
  have e1 : r ^ (1 / 2 + m) * r ^ (-(2 * m)) * (r ^ (1 / 2 + m) * r ^ (-(2 * m))) = r ^ (1 - 2 * m) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  have e2 : r⁻¹ ≤ r ^ (1 - 2 * m) := by rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
  have e3 : 1 / 2 * r ^ (1 / 2 + m) * (1 / (4 * m) * r ^ (-(2 * m))) ≤ ‖Y w‖ * ‖z‖ := by gcongr
  have e4 := mul_self_le_mul_self (by positivity) e3
  calc 1 / 4 * (1 / (4 * m)) ^ 2 * ‖bf C P P‖ / 2 / r = 1 / 4 * (1 / (4 * m)) ^ 2 * (‖bf C P P‖ / 2) * r⁻¹ := by ring
    _ ≤ 1 / 4 * (1 / (4 * m)) ^ 2 * (‖bf C P P‖ / 2) * r ^ (1 - 2 * m) := by gcongr
    _ = 1 / 2 * r ^ (1 / 2 + m) * (1 / (4 * m) * r ^ (-(2 * m))) * (1 / 2 * r ^ (1 / 2 + m) * (1 / (4 * m) * r ^ (-(2 * m)))) * (‖bf C P P‖ / 2) := by rw [← e1]; ring
    _ ≤ ‖Y w‖ * ‖z‖ * (‖Y w‖ * ‖z‖) * (‖bf C P P‖ / 2) := mul_le_mul_of_nonneg_right e4 (by positivity)
    _ = ‖Y w‖ * ‖Y w‖ * (‖z‖ ^ 2 * ‖bf C P P‖ / 2) := by ring
    _ ≤ _ := by gcongr

/-- **Nullity from square integrability.** -/
theorem null_of_L2 (T : Pair m q Y h Z δ L) (hm : 1 ≤ m) (hF : ∀ a, ∀ w ∈ Om, F a w = P a * Z w + Q a * Y w) {ε a : ℝ} (hε : |ε| = 1) (ha : 0 < a)
    (hi : IntegrableOn (fun p : ℝ × ℝ => ‖fm C F (p.1 + (ε * p.2 : ℝ) * I)‖ ^ 2) (Ioo 0 a ×ˢ Ioo 0 a)) : bf C P P = 0 := by
  by_contra hP
  obtain ⟨r₀, h0, κ, hκ, hb⟩ := corner_low T hm hF hP
  have hb0 : 0 < min a (r₀ / 2) := lt_min ha (by positivity)
  refine NonInt.corner hb0 (κ := (κ / 2) ^ 2) (by positivity) (hi.mono_set (prod_mono (Ioo_subset_Ioo_right (min_le_left _ _)) (Ioo_subset_Ioo_right (min_le_left _ _)))) fun s t h1 h2 h3 => ?_
  have hs : 0 < s := h1.trans h2
  set w : ℂ := (s : ℂ) + (ε * t : ℝ) * I with hw
  have hre : w.re = s := by simp [hw]
  have hwn : ‖w‖ ≤ 2 * s := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hs.le, Real.norm_eq_abs, abs_mul, hε, one_mul, abs_of_pos h1]; linarith
  have hw0 : w ≠ 0 := fun h => by rw [h] at hre; simp at hre; linarith
  have h4 := hb w (by rw [hre]; exact hs.le) hw0 (by linarith [min_le_right a (r₀ / 2)])
  have h5 : κ / 2 / s ≤ ‖fm C F w‖ := by
    refine le_trans ?_ h4
    rw [div_div]
    exact div_le_div_of_nonneg_left hκ.le (norm_pos_iff.2 hw0) hwn
  calc (κ / 2) ^ 2 / s ^ 2 = (κ / 2 / s) ^ 2 := by rw [div_pow (κ / 2) s]
    _ ≤ _ := by gcongr

end Separation.CornerZ

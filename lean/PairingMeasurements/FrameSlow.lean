/-
The ground states vary slowly: one step changes the logarithm by `O(1 / (1 + j))`.
-/
import PairingMeasurements.FrameKernel

namespace PairingMeasurements.Frame

open Finset Radial SectorRow Box Wave

variable {D : Dat} {al be Δ : ℝ}

lemma log_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → b ≤ a → |Real.log a - Real.log b| ≤ |a - b| / min a b := fun a b ha hb h => by
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h1
    rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hb h)), abs_of_nonneg (sub_nonneg.2 h), min_eq_right h, sub_div, div_self hb.ne']
    exact h1
  rcases le_total b a with h | h
  · exact key a b ha hb h
  · rw [abs_sub_comm, abs_sub_comm a, min_comm]; exact key b a hb ha h

/-- The ground state with the parameter `s`. -/
noncomputable def om0 (D : Dat) (s : ℝ) (i : ℕ) : ℝ := √(wgt D i) * D.z i s

lemma om0_pos (h : D.Weight (wgt D)) {s : ℝ} (h1 : s < D.al + 1) (h2 : D.be < s) {i : ℕ} (hi : i < D.n) : 0 < om0 D s i :=
  mul_pos (Real.sqrt_pos.2 (h.pos i hi)) (PairingMeasurements.Positive.z_pos h1 h2 i)

lemma om0_step (al be Δ s : ℝ) (hbe : |be| ≤ al) (h1 : s < al + 1) (h2 : be < s) : ∃ K : ℝ, 0 ≤ K ∧ ∀ D, Par al be Δ D → D.Weight (wgt D) → ∀ j : ℕ, j + 1 < D.n → D.ell (j + 1) ≤ D.A / 2 →
    |Real.log (om0 D s (j + 1)) - Real.log (om0 D s j)| ≤ K / (1 + j) := by
  obtain ⟨K, hK, hw⟩ := wt_step hbe
  have hb := abs_le.1 hbe
  let δ := min 1 (al + 1 - |s|)
  have hs : |s| < al + 1 := abs_lt.2 ⟨by linarith, h1⟩
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  refine ⟨(K + |2 * al + 2 * be + 1| + 2 * |Δ|) / 2 + 2 * |s| / δ, by positivity, fun D hD hW j hj hA => ?_⟩
  have hj' : j < D.n := by omega
  have hj0 := j.cast_nonneg (α := ℝ)
  have hx : (0 : ℝ) < 1 + j := by linarith
  have zj := PairingMeasurements.Positive.z_pos (D := D) (by rw [hD.al]; exact h1) (by rw [hD.be]; exact h2) j
  have zj1 := PairingMeasurements.Positive.z_pos (D := D) (by rw [hD.al]; exact h1) (by rw [hD.be]; exact h2) (j + 1)
  have wj := hW.pos j hj'
  have wj1 := hW.pos (j + 1) hj
  have y1 := yt_bounds D hj'
  have y2 := yt_bounds D hj
  -- the factor of `z`
  have z1 := z_succ D hj' s
  rw [hD.al] at z1
  have ha : δ * (1 + j) ≤ al + 1 + j + -s := by
    have a1 : δ ≤ 1 := min_le_left _ _
    have a2 : δ ≤ al + 1 - |s| := min_le_right _ _
    have := le_abs_self s
    nlinarith
  have hb' : δ * (1 + j) ≤ al + 1 + j + s := by
    have a1 : δ ≤ 1 := min_le_left _ _
    have a2 : δ ≤ al + 1 - |s| := min_le_right _ _
    have := neg_abs_le s
    nlinarith
  have pa : 0 < al + 1 + j + -s := lt_of_lt_of_le (by positivity) ha
  have pb : 0 < al + 1 + j + s := lt_of_lt_of_le (by positivity) hb'
  have z2 : |Real.log (D.z (j + 1) s) - Real.log (D.z j s)| ≤ 2 * |s| / δ / (1 + j) := by
    have e := congrArg Real.log z1
    rw [Real.log_mul zj1.ne' pb.ne', Real.log_mul zj.ne' pa.ne'] at e
    have e2 : Real.log (D.z (j + 1) s) - Real.log (D.z j s) = Real.log (al + 1 + j + -s) - Real.log (al + 1 + j + s) := by linarith
    rw [e2]
    refine (log_ratio pa pb).trans ?_
    rw [show al + 1 + j + -s - (al + 1 + j + s) = -(2 * s) by ring, abs_neg, abs_mul, abs_two, div_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_min ha hb')
  -- the factor of `y`
  have y3 : |Real.log (yt D.al D.A D.C (j + 1)) - Real.log (yt D.al D.A D.C j)| ≤ 2 * |Δ| / (1 + j) := by
    have e1 : yt D.al D.A D.C (j + 1) = yt D.al D.A D.C j * (((D.A - (D.al + 1 + j)) * (D.C + (D.al + 1 + j))) / ((D.A + (D.al + 1 + j)) * (D.C - (D.al + 1 + j)))) := prod_range_succ _ _
    set l := D.al + 1 + j with hl
    have hl1 : 1 + (j : ℝ) ≤ l := by have := D.al_nonneg; linarith
    have hl0 : 0 < l := by linarith
    have hl2 : l ≤ D.A / 2 := by
      have : D.ell (j + 1) = l := by unfold Dat.ell; rw [hl]; push_cast; ring
      rwa [this] at hA
    have hCA : D.C = D.A + Δ := by have := hD.CA; linarith
    have hΔ := hD.nonneg
    have q1 : 0 < (D.A - l) * (D.C + l) := mul_pos (by linarith) (by linarith)
    have q2 : 0 < (D.A + l) * (D.C - l) := mul_pos (by linarith) (by linarith)
    rw [e1, Real.log_mul y1.1.ne' (div_pos q1 q2).ne', add_sub_cancel_left, Real.log_div q1.ne' q2.ne']
    refine (log_ratio q1 q2).trans ?_
    rw [show (D.A - l) * (D.C + l) - (D.A + l) * (D.C - l) = -(2 * l * Δ) by rw [hCA]; ring, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hΔ]
    have q3 : l * (1 + j) ≤ min ((D.A - l) * (D.C + l)) ((D.A + l) * (D.C - l)) := by
      refine le_min ?_ ?_
      · exact (mul_le_mul (by linarith : l ≤ D.A - l) (by linarith : 1 + (j : ℝ) ≤ D.C + l) hx.le (by linarith))
      · exact (mul_le_mul (by linarith : l ≤ D.A + l) (by linarith : 1 + (j : ℝ) ≤ D.C - l) hx.le (by linarith))
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) q3).trans (le_of_eq ?_)
    field_simp
  have w3 : |Real.log (wt al be (j + 1)) - Real.log (wt al be j)| ≤ (K + |2 * al + 2 * be + 1|) / (1 + j) := by
    have a1 := hw j
    have a2 := abs_add_le (Real.log (wt al be (j + 1)) - Real.log (wt al be j) - (2 * al + 2 * be + 1) / (j + 1)) ((2 * al + 2 * be + 1) / (j + 1))
    rw [sub_add_cancel, abs_div, abs_of_pos (show (0 : ℝ) < j + 1 by linarith)] at a2
    have a3 : K / ((j : ℝ) + 1) ^ 2 ≤ K / (j + 1) := div_le_div_of_nonneg_left hK (by linarith) (by nlinarith)
    rw [add_div, add_comm 1 (j : ℝ)]; linarith
  have e : Real.log (om0 D s (j + 1)) - Real.log (om0 D s j) = 1 / 2 * (Real.log (wt al be (j + 1)) - Real.log (wt al be j)) + 1 / 2 * (Real.log (yt D.al D.A D.C (j + 1)) - Real.log (yt D.al D.A D.C j)) +
      (Real.log (D.z (j + 1) s) - Real.log (D.z j s)) := by
    unfold om0
    rw [Real.log_mul (Real.sqrt_pos.2 wj1).ne' zj1.ne', Real.log_mul (Real.sqrt_pos.2 wj).ne' zj.ne', Real.log_sqrt wj1.le, Real.log_sqrt wj.le, wgt_eq D hj, wgt_eq D hj', hD.be,
      Real.log_mul (by rw [hD.al]; exact (wt_pos hbe _).ne') y2.1.ne', Real.log_mul (by rw [hD.al]; exact (wt_pos hbe _).ne') y1.1.ne', hD.al]
    ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
  have : ((K + |2 * al + 2 * be + 1| + 2 * |Δ|) / 2 + 2 * |s| / δ) / (1 + (j : ℝ)) = 1 / 2 * ((K + |2 * al + 2 * be + 1|) / (1 + j)) + 1 / 2 * (2 * |Δ| / (1 + j)) + 2 * |s| / δ / (1 + j) := by ring
  rw [this]
  linarith

/-- Two labels. -/
lemma slow {X : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) {i j : ℕ} (hji : j ≤ i) (h : ∀ l, j ≤ l → l < i → |X (l + 1) - X l| ≤ K / (1 + l)) : |X i - X j| ≤ K * ((i : ℝ) - j) / (1 + j) := by
  induction i, hji using Nat.le_induction with
  | base => simp
  | succ i hji ih =>
    have a1 := ih fun l h1 h2 => h l h1 (by omega)
    have a2 := h i hji (by omega)
    have hj : (0 : ℝ) < 1 + j := by positivity
    have hij : (j : ℝ) ≤ i := by exact_mod_cast hji
    have a3 : K / (1 + (i : ℝ)) ≤ K / (1 + j) := div_le_div_of_nonneg_left hK hj (by linarith)
    have a4 := abs_add_le (X (i + 1) - X i) (X i - X j)
    rw [sub_add_sub_cancel] at a4
    push_cast
    rw [show K * ((i : ℝ) + 1 - j) / (1 + j) = K / (1 + j) + K * ((i : ℝ) - j) / (1 + j) by ring]
    linarith

lemma exp_lip {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) : |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have key : ∀ a b : ℝ, a ≤ M → b ≤ a → |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := fun a b ha h => by
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    calc _ = Real.exp a * (1 - Real.exp (b - a)) := by ring
      _ ≤ Real.exp a * (a - b) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha) (sub_nonneg.2 h)
  rcases le_total b a with h | h
  · exact key a b ha h
  · rw [abs_sub_comm, abs_sub_comm a]; exact key b a hb h

end PairingMeasurements.Frame

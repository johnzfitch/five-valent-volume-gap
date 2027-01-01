/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the systems of the two ends, joined on the line in the middle.
-/
import LevelCrossing.ThirdEnd

namespace LevelCrossing.ThirdJoin

open HalfStrip Set Filter Topology MeasureTheory ThirdPot ThirdBasis ThirdStep ThirdMode ThirdEnd

variable {L σ : ℝ} {F G : H}

theorem half_mass {z f z' f' : ℕ → ℝ} {s t W c : ℝ} (gs : Good L σ F G z f s) (hW : 0 ≤ c * W) {θ θ' : ℕ → ℝ}
    (hsep : ∀ j, 6 / 25 ≤ fr j * |Real.sin (angle σ θ j s - angle σ θ' j t)|) (r1 : Rows σ θ F G s) (r2 : Rows σ θ' F G t)
    (hd : ∀ n, ∑ j ∈ Finset.range n, ((fr j * (ThirdEvo.co false F j t - ThirdEvo.co false F j s)) ^ 2 +
      (fr j * (ThirdEvo.co true G j t - ThirdEvo.co true G j s)) ^ 2) ≤ c * W) :
    (6 / 25) ^ 2 * (Real.pi / 2) * mass F G s ≤ 1 / 25 * mass F G s + 21 / 500 * mass F G t + 42 * (c * W) := by
  have h1 := gs.sum.mul_left ((6 / 25 : ℝ) ^ 2)
  rw [← mul_assoc] at h1
  refine le_of_tendsto' h1.tendsto_sum_nat fun n => ?_
  refine (Finset.sum_le_sum fun j _ => pointwise (z' := ThirdEvo.co true G j t) (f' := ThirdEvo.co false F j t) (by norm_num) (hsep j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have := r1 n
  have := r2 n
  have := hd n
  linarith

/-- **The junction.** -/
theorem no_pair (hL : 11.3525 ≤ L) (hσ : 0 ≤ σ) {η : ℝ} (hη : 0 < η) (hηJ : η ≤ jun L / 2) {θ θ' : ℕ → ℝ} (T1 : Traces potL σ LeftEnd (Ioo (jun L - η) (jun L)) θ)
    (T2 : Traces (potR L) σ RightEnd (Ioo (jun L) (jun L + η)) θ') (hθ : ∀ j, 1 / 4 ≤ fr j * |Real.sin (θ j - θ' j)|) : ¬CutPair L σ F G := by
  intro h
  set J := jun L with hJ
  have hJ0 : 0 < J := by rw [hJ]; unfold jun; linarith
  obtain ⟨z, f, hg⟩ := exists_good hL h
  have R1 := rows_of (F := F) (G := G) (S := Ioo 0 J) (fun s hs => ⟨by linarith [hs.1], hs.2⟩) (fun s hs => by show 0 < s; linarith [hs.1]) T1
    fun _ _ _ _ _ _ M E => ThirdRow.left_row hL h M E
  have R2 := rows_of (F := F) (G := G) (S := Ioi J) (fun s hs => hs.1) (fun s hs => hJ0.trans hs.1) T2
    fun _ _ _ _ _ _ M E => ThirdRow.right_row hL h M E
  obtain ⟨K, hK, hstep⟩ := step (b := 2 * J) hL F G z f (by positivity : 0 < J / 2)
  set c := min η (min (1 / (100 * (σ + 1))) (1 / (80000 * (K + 1)))) with hc
  have hc0 : 0 < c := by positivity
  have c1 : c ≤ η := min_le_left _ _
  have c2 : σ * (2 * c) ≤ 1 / 50 := by
    have h1 : c ≤ 1 / (100 * (σ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have c3 : K * c ≤ 1 / 80000 := by
    have h1 : c ≤ 1 / (80000 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set W := ∫ u in Icc (J - c) (J + c), mass F G u with hW
  have hW0 : 0 ≤ W := integral_nonneg fun u => mass_nonneg F G u
  have iW : IntegrableOn (mass F G) (Icc (J - c) (J + c)) := (mass_int F G).mono_set fun s hs => by show 0 < s; linarith [hs.1]
  have two : ∀ x ∈ Ioo (J - c) J, ∀ y ∈ Ioo J (J + c), Good L σ F G z f x → Good L σ F G z f y → Rows σ θ F G x → Rows σ θ' F G y →
      mass F G x + mass F G y ≤ 10000 * (K * (2 * c)) * W := fun x hx y hy gx gy rx ry => by
    have hxy : x < y := hx.2.trans hy.1
    have hW1 : ∫ u in Icc x y, mass F G u ≤ W := setIntegral_mono_set iW (.of_forall fun u => mass_nonneg F G u) (Icc_subset_Icc hx.1.le hy.2.le).eventuallyLE
    have hd : ∀ n, ∑ j ∈ Finset.range n, ((fr j * (ThirdEvo.co false F j y - ThirdEvo.co false F j x)) ^ 2 +
        (fr j * (ThirdEvo.co true G j y - ThirdEvo.co true G j x)) ^ 2) ≤ K * (2 * c) * W := fun n => by
      refine (hstep x y (by linarith [hx.1]) hxy (by linarith [hy.2]) gx gy n).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hx.1, hy.2]) hK) hW1 (integral_nonneg fun u => mass_nonneg F G u) (by positivity)
    have hd' : ∀ n, ∑ j ∈ Finset.range n, ((fr j * (ThirdEvo.co false F j x - ThirdEvo.co false F j y)) ^ 2 +
        (fr j * (ThirdEvo.co true G j x - ThirdEvo.co true G j y)) ^ 2) ≤ K * (2 * c) * W := fun n => by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (hd n)
      ring
    have hs1 : σ * |x - y| ≤ 1 / 50 := by
      refine (mul_le_mul_of_nonneg_left ?_ hσ).trans c2
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 hxy)]; linarith [hx.1, hy.2]
    have hc' : 0 ≤ K * (2 * c) * W := by positivity
    have h1 := half_mass (z' := z) (f' := f) gx hc' (apart hθ hσ hs1) rx ry hd
    have h2 := half_mass (z' := z) (f' := f) gy hc' (θ := θ') (θ' := θ)
      (apart (fun j => by rw [← neg_sub (θ j) (θ' j), Real.sin_neg, abs_neg]; exact hθ j) hσ (by rw [abs_sub_comm]; exact hs1)) ry rx hd'
    have h3 := mass_nonneg F G x
    have h4 := mass_nonneg F G y
    have hpi := Real.pi_gt_d4
    have h5 : 0.0904 * (mass F G x + mass F G y) ≤ (6 / 25) ^ 2 * (Real.pi / 2) * (mass F G x + mass F G y) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith
  have nb : ∀ u v : ℝ, u < v → NeBot (ae (volume.restrict (Ioo u v))) := fun u v huv => by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]; linarith
  have a1 : ∀ᵐ s, s ∈ Ioo (J - c) J → Good L σ F G z f s ∧ Rows σ θ F G s := by
    filter_upwards [hg, R1] with s h1 h2 hs
    exact ⟨h1 (by show 0 < s; linarith [hs.1]), h2 ⟨by linarith [hs.1], hs.2⟩⟩
  have a2 : ∀ᵐ s, s ∈ Ioo J (J + c) → Good L σ F G z f s ∧ Rows σ θ' F G s := by
    filter_upwards [hg, R2] with s h1 h2 hs
    exact ⟨h1 (hJ0.trans hs.1), h2 ⟨hs.1, by linarith [hs.2]⟩⟩
  obtain ⟨x, hx, gx⟩ : ∃ x, x ∈ Ioo (J - c) J ∧ (Good L σ F G z f x ∧ Rows σ θ F G x) := by
    haveI := nb (J - c) J (by linarith)
    exact ((ae_restrict_mem measurableSet_Ioo).and ((ae_restrict_iff' measurableSet_Ioo).2 a1)).exists
  obtain ⟨y, hy, gy⟩ : ∃ y, y ∈ Ioo J (J + c) ∧ (Good L σ F G z f y ∧ Rows σ θ' F G y) := by
    haveI := nb J (J + c) (by linarith)
    exact ((ae_restrict_mem measurableSet_Ioo).and ((ae_restrict_iff' measurableSet_Ioo).2 a2)).exists
  have a3 : ∀ᵐ s, s ∈ Icc (J - c) (J + c) → mass F G s ≤ 10000 * (K * (2 * c)) * W := by
    have e : ∀ u : ℝ, ∀ᵐ s, s ≠ u := fun u => by simp [ae_iff]
    filter_upwards [a1, a2, e (J - c), e J, e (J + c)] with s h1 h2 n1 n2 n3 hs
    rcases lt_or_gt_of_ne n2 with h3 | h3
    · have hs' : s ∈ Ioo (J - c) J := ⟨lt_of_le_of_ne hs.1 (Ne.symm n1), h3⟩
      have := two s hs' y hy (h1 hs').1 gy.1 (h1 hs').2 gy.2
      linarith [mass_nonneg F G y]
    · have hs' : s ∈ Ioo J (J + c) := ⟨h3, lt_of_le_of_ne hs.2 n3⟩
      have := two x hx s hs' gx.1 (h2 hs').1 gx.2 (h2 hs').2
      linarith [mass_nonneg F G x]
  have a4 := ThirdSpread.small_zero (n := mass F G) (A := Icc (J - c) (J + c)) (B := Icc (J - c) (J + c)) measurableSet_Icc measurableSet_Icc subset_rfl (mass_nonneg F G) iW
    (.of_forall fun s hs => absurd hs.1 hs.2) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (c := 10000 * (K * (2 * c))) (by
      rw [Real.volume_real_Icc_of_le (by linarith)]
      have h2 : c ≤ 1 / 100 := by
        have h1 : c ≤ 1 / (100 * (σ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
        exact h1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
      have h3 : 0 ≤ K * c := by positivity
      nlinarith) a3
  exact ThirdSpread.spread_all hL h (by linarith : 0 < J - c) (by linarith) a4

end LevelCrossing.ThirdJoin

/-
"Two Reflections at Fixed Common Spin", the quasi-mode on the right: the two links between neighbouring diagonals on a function of `t`, far from the cap and
in the last rows.
-/
import TwoReflections.ModeCore

namespace TwoReflections.Mode

open Set Real

/-- One diagonal of the solution at the cap: two bounded derivatives, and zero at the cap unless `h = k`. -/
structure Good (a a' a'' : ℝ → ℂ) (K δ : ℝ) : Prop where
  cont : ContinuousOn a (Ici 0)
  deriv : ∀ t > 0, HasDerivAt a (a' t) t
  deriv2 : ∀ t > 0, HasDerivAt a' (a'' t) t
  bound : ∀ t ≥ 0, ‖a t‖ ≤ K
  bound1 : ∀ t > 0, ‖a' t‖ ≤ K
  bound2 : ∀ t > 0, ‖a'' t‖ ≤ K
  vanish : ∀ t ≥ 0, |δ| * ‖a t‖ ≤ K * tanh t

section

variable {D M N h k M₁ M₂ U V K : ℝ} {a a' a'' : ℝ → ℂ}

theorem rows_far (g : Good a a' a'' K (k - h)) (hD : 1 ≤ D) (hM : 1 ≤ M) (hDM : D ≤ M) (hN : 1 ≤ N) (hNM : N < M) (h1 : |M₁ - M| ≤ D)
    (h2 : |M₂ - M| ≤ D) (hk : M₁ - M₂ = k) (hk' : |k| ≤ D) (hh : |h| ≤ D) (hx : 40 * D ^ 2 ≤ M * tn (N / M) ^ 2)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hU2 : U ^ 2 = M₁ ^ 2 - (N + h / 2) ^ 2) (hV2 : V ^ 2 = M₂ ^ 2 - (N - h / 2) ^ 2) :
    ‖(N / M : ℝ) • (U • a (arc ((N - 1 / 2) / M)) - V • a (arc ((N + 1 / 2) / M))) -
        (a' (arc (N / M)) + ((k - h / cosh (arc (N / M))) / sinh (arc (N / M))) • a (arc (N / M)))‖ ≤ 91 * D ^ 3 * K / (N * tn (N / M) ^ 2) ∧
      ‖(N / M : ℝ) • (U • a (arc ((N + 1 / 2) / M)) - V • a (arc ((N - 1 / 2) / M))) +
        (a' (arc (N / M)) - ((k - h / cosh (arc (N / M))) / sinh (arc (N / M))) • a (arc (N / M)))‖ ≤ 91 * D ^ 3 * K / (N * tn (N / M) ^ 2) := by
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  set y := N / M with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := (div_lt_one hM0).2 hNM
  have hNy : N = y * M := by rw [hy]; field_simp
  have hT0 := tn_pos hy0 hy1
  have hT1 := tn_le_one y
  set T := tn y
  have ht := arc_pos hy0 hy1
  have hK : 0 ≤ K := (norm_nonneg _).trans (g.bound _ ht.le)
  have hT : M ^ 2 * T ^ 2 = M ^ 2 - N ^ 2 := by rw [tn_sq hy0 hy1.le, hNy]; ring
  have hq : (k - h / cosh (arc y)) / sinh (arc y) = (k - h * y) * y / T := by
    rw [cosh_arc hy0 hy1.le, sinh_arc hy0 hy1.le]
    change (k - h / (1 / y)) / (T / y) = _
    field_simp
  rw [hq]
  have hA := g.bound _ ht.le
  have hA' := g.bound1 _ ht
  have hz : |k - h| * ‖a (arc y)‖ ≤ K * T := (g.vanish _ ht.le).trans_eq (by rw [tanh_arc hy0 hy1.le])
  have htay : ∀ z ∈ Icc (y - 1 / (2 * M)) (y + 1 / (2 * M)),
      ‖a (arc z) - a (arc y) - ((y - z) / (y * T)) • a' (arc y)‖ ≤ 16 * K / (N ^ 2 * T ^ 3) := fun z hz => by
    refine (arc_taylor hK g.deriv g.deriv2 g.bound1 g.bound2 (h := 1 / (2 * M)) (by positivity) ?_ hy1 ?_ hz).trans_eq ?_
    · rw [hy, show 2 * (1 / (2 * M)) = 1 / M by field_simp]
      exact div_le_div_of_nonneg_right hN hM0.le
    · rw [show 8 * (1 / (2 * M)) = 4 / M by field_simp; norm_num, div_le_iff₀ hM0]
      change _ ≤ T ^ 2 * M
      nlinarith
    · change 64 * K / (y ^ 2 * T ^ 3) * _ = _
      rw [hNy]; field_simp; ring
  have hh0 : 0 < 1 / (2 * M) := by positivity
  have e1 : (N - 1 / 2) / M = y - 1 / (2 * M) := by rw [hy]; field_simp
  have e2 : (N + 1 / 2) / M = y + 1 / (2 * M) := by rw [hy]; field_simp
  have t1 := htay ((N - 1 / 2) / M) (by rw [e1]; exact ⟨le_rfl, by linarith⟩)
  have t2 := htay ((N + 1 / 2) / M) (by rw [e2]; exact ⟨by linarith, le_rfl⟩)
  have e3 : (y - (N - 1 / 2) / M) / (y * T) = 1 / (2 * N * T) := by rw [e1, hNy]; field_simp; ring
  have e4 : (y - (N + 1 / 2) / M) / (y * T) = -(1 / (2 * N * T)) := by rw [e2, hNy]; field_simp; ring
  rw [e3] at t1
  rw [e4] at t2
  have hsum : 27 * D ^ 3 * K / (M * T ^ 2) + 4 * N * T * (16 * K / (N ^ 2 * T ^ 3)) ≤ 91 * D ^ 3 * K / (N * T ^ 2) := by
    have c1 : 4 * N * T * (16 * K / (N ^ 2 * T ^ 3)) = 64 * K / (N * T ^ 2) := by field_simp; ring
    have c2 : 27 * D ^ 3 * K / (M * T ^ 2) ≤ 27 * D ^ 3 * K / (N * T ^ 2) := by gcongr
    have c3 : 64 * K / (N * T ^ 2) ≤ 64 * D ^ 3 * K / (N * T ^ 2) := by
      gcongr
      nlinarith [one_le_pow₀ hD (n := 3)]
    rw [c1]
    refine (add_le_add c2 c3).trans_eq (by ring)
  constructor
  · have := links_far hD hM hDM hN0 hNM.le h1 h2 hk hk' hh hT0 hT1 hT hx hU hV hU2 hV2 hA hA' hz t1 t2
    refine le_trans (le_of_eq ?_) (this.trans hsum)
    congr 1
    module
  · have := links_far hD hM hDM hN0 hNM.le h1 h2 hk hk' hh hT0 hT1 hT hx hU hV hU2 hV2 hA (A' := -a' (arc y)) (by rwa [norm_neg]) hz t2 t1
    refine le_trans (le_of_eq ?_) (this.trans hsum)
    congr 1
    module

/-- The function is Lipschitz up to the cap. -/
lemma Good.lipschitz {δ : ℝ} (g : Good a a' a'' K δ) {t : ℝ} (ht : 0 ≤ t) : ‖a t - a 0‖ ≤ K * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have h1 : ∀ᶠ s in nhdsWithin 0 (Ioi (0 : ℝ)), ‖a t - a s‖ ≤ K * |t - s| := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x hx => (g.deriv x hx).hasDerivWithinAt) g.bound1 hs ht
  have h2 : Filter.Tendsto a (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds (a 0)) := (g.cont 0 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h3 : Filter.Tendsto (fun s : ℝ => K * |t - s|) (nhdsWithin 0 (Ioi (0 : ℝ))) (nhds (K * |t - 0|)) :=
    ((by fun_prop : Continuous fun s : ℝ => K * |t - s|).tendsto 0).mono_left nhdsWithin_le_nhds
  have h4 := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub h2).norm) h3 h1
  rwa [sub_zero, abs_of_pos ht] at h4

/-- In the last rows `t` and `tanh t` are of the order `M^{-1/2}`. -/
lemma arc_small {y s : ℝ} (hy : 1 / 4 ≤ y) (hs : 0 ≤ s) (h : 1 - y ^ 2 ≤ s ^ 2) : arc y ≤ 4 * s ∧ tanh (arc y) ≤ s := by
  have hy0 : 0 < y := by linarith
  rcases le_total y 1 with h1 | h1
  · have h2 : tn y ≤ s := by rw [tn]; exact (sqrt_le_sqrt h).trans_eq (sqrt_sq hs)
    refine ⟨(arc_le hy0 h1).trans ?_, by rwa [tanh_arc hy0 h1]⟩
    rw [div_le_iff₀ hy0]
    nlinarith
  · rw [arc_of_ge hy0 h1]
    simp [hs]

/-- The factors in the last rows. -/
lemma side_near (hD : 1 ≤ D) (hM : 160 * D ^ 2 ≤ M) (hN : 0 < N) (hx : M ^ 2 - N ^ 2 ≤ 40 * D ^ 2 * M) (h1 : |M₁ - M| ≤ D) (hh : |h| ≤ D)
    (hU : 0 ≤ U) (hU2 : U ^ 2 = M₁ ^ 2 - (N + h / 2) ^ 2) : U ≤ 7 * D * √M := by
  have hD21 : 1 ≤ D ^ 2 := by nlinarith
  have hD2 : D ≤ D ^ 2 := by nlinarith
  have hM0 : 0 < M := by linarith
  have hDM : D ≤ M := by linarith
  have hsq : √M ^ 2 = M := sq_sqrt hM0.le
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hU2, mul_pow, hsq]
  have h0 : 0 ≤ D ^ 2 * M := by positivity
  rcases le_total N M with h3 | h3
  · have := (abs_le.1 (sq_near hD (by linarith) hDM hN.le h3 h1 hh)).2
    linarith
  · obtain ⟨r1, r2⟩ := abs_le.1 h1
    obtain ⟨r3, r4⟩ := abs_le.1 hh
    have h4 : M₁ ^ 2 ≤ (M + D) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h5 : (M - D / 2) ^ 2 ≤ (N + h / 2) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h6 : D * M ≤ D ^ 2 * M := mul_le_mul_of_nonneg_right hD2 hM0.le
    have h7 : D ^ 2 * 1 ≤ D ^ 2 * M := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [sq_nonneg D, show (M + D) ^ 2 - (M - D / 2) ^ 2 = 3 * (D * M) + 3 / 4 * D ^ 2 by ring]

lemma row_large (hD : 1 ≤ D) (hM : 160 * D ^ 2 ≤ M) (hN : 0 < N) (hx : M ^ 2 - N ^ 2 ≤ 40 * D ^ 2 * M) : M / 2 ≤ N := by
  have hM0 : 0 < M := by nlinarith
  by_contra! h3
  have h4 : N ^ 2 ≤ (M / 2) ^ 2 := pow_le_pow_left₀ hN.le h3.le 2
  have h5 : 160 * D ^ 2 * M ≤ M * M := mul_le_mul_of_nonneg_right hM hM0.le
  nlinarith

/-- The points `t` of the last rows. -/
lemma arc_near (hD : 1 ≤ D) (hM : 160 * D ^ 2 ≤ M) (hN : 0 < N) (hNM : N ≤ M + D) (hx : M ^ 2 - N ^ 2 ≤ 40 * D ^ 2 * M) {z : ℝ}
    (hz : z = (N - 1 / 2) / M ∨ z = (N + 1 / 2) / M) : arc z ≤ 4 * (7 * D / √M) ∧ tanh (arc z) ≤ 7 * D / √M := by
  have hD21 : 1 ≤ D ^ 2 := by nlinarith
  have hD2 : D ≤ D ^ 2 := by nlinarith
  have hM0 : 0 < M := by linarith
  have hNM2 := row_large hD hM hN hx
  have hsq : √M ^ 2 = M := sq_sqrt hM0.le
  have h3 : (N - 1 / 2) / M ≤ z := by
    rcases hz with rfl | rfl
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (by linarith) hM0.le
  have h4 : 1 / 4 ≤ (N - 1 / 2) / M := by rw [le_div_iff₀ hM0]; linarith
  refine arc_small (h4.trans h3) (by positivity) ?_
  have h5 : ((N - 1 / 2) / M) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
  have h6 : 1 - ((N - 1 / 2) / M) ^ 2 ≤ (7 * D / √M) ^ 2 := by
    rw [div_pow, div_pow, hsq, one_sub_div (by positivity), div_le_div_iff₀ (by positivity) hM0]
    have h8 : 1 * M ≤ D ^ 2 * M := mul_le_mul_of_nonneg_right hD21 hM0.le
    have h7 : M ^ 2 - (N - 1 / 2) ^ 2 ≤ 49 * D ^ 2 * M := by linarith [show M ^ 2 - (N - 1 / 2) ^ 2 = M ^ 2 - N ^ 2 + N - 1 / 4 by ring]
    linarith [mul_le_mul_of_nonneg_right h7 hM0.le, show (7 * D) ^ 2 * M ^ 2 = 49 * D ^ 2 * M * M by ring]
  linarith

/-- The difference of the factors if the potential is not singular. -/
lemma side_diff (hD : 1 ≤ D) (hdiff : |M - N| ≤ 40 * D ^ 2) (h1 : |M₁ - M| ≤ D) (h2 : |M₂ - M| ≤ D) (hk : M₁ - M₂ = k) (hk' : |k| ≤ D)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hU2 : U ^ 2 = M₁ ^ 2 - (N + k / 2) ^ 2) (hV2 : V ^ 2 = M₂ ^ 2 - (N - k / 2) ^ 2) : |U - V| ≤ 10 * D ^ 2 := by
  have hD2 : D ≤ D ^ 2 := by nlinarith
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have d1 : (U - V) ^ 2 ≤ |U ^ 2 - V ^ 2| := by
    rw [← sq_abs, show U ^ 2 - V ^ 2 = (U - V) * (U + V) by ring, abs_mul, sq, abs_of_nonneg (add_nonneg hU hV)]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
  have d2 : U ^ 2 - V ^ 2 = k * ((M₁ - M) + (M₂ - M) + 2 * (M - N)) := by rw [hU2, hV2, ← hk]; ring
  have d3 : |(M₁ - M) + (M₂ - M) + 2 * (M - N)| ≤ 82 * D ^ 2 := by
    obtain ⟨p1, p2⟩ := abs_le.1 h1
    obtain ⟨p3, p4⟩ := abs_le.1 h2
    obtain ⟨r1, r2⟩ := abs_le.1 hdiff
    rw [abs_le]; constructor <;> linarith
  have d4 : |U ^ 2 - V ^ 2| ≤ D * (82 * D ^ 2) := by
    rw [d2, abs_mul]; exact mul_le_mul hk' d3 (abs_nonneg _) (by linarith)
  have d5 : D * D ^ 2 ≤ D ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_right hD2 (by positivity)
  have d6 : (10 * D ^ 2) ^ 2 = 100 * (D ^ 2 * D ^ 2) := by ring
  have d7 : 0 ≤ D ^ 2 * D ^ 2 := by positivity
  linarith

theorem rows_near (g : Good a a' a'' K (k - h)) (hD : 1 ≤ D) (hM : 160 * D ^ 2 ≤ M) (hN : 0 < N) (hNM : N ≤ M + D) (h1 : |M₁ - M| ≤ D)
    (h2 : |M₂ - M| ≤ D) (hk : M₁ - M₂ = k) (hk' : |k| ≤ D) (hh : |h| ≤ D) (hint : k = h ∨ 1 / 2 ≤ |k - h|) (hx : M ^ 2 - N ^ 2 ≤ 40 * D ^ 2 * M)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hU2 : U ^ 2 = M₁ ^ 2 - (N + h / 2) ^ 2) (hV2 : V ^ 2 = M₂ ^ 2 - (N - h / 2) ^ 2) {z₁ z₂ : ℝ}
    (hz₁ : z₁ = (N - 1 / 2) / M ∨ z₁ = (N + 1 / 2) / M) (hz₂ : z₂ = (N - 1 / 2) / M ∨ z₂ = (N + 1 / 2) / M) :
    ‖(N / M : ℝ) • (U • a (arc z₁) - V • a (arc z₂))‖ ≤ 800 * D ^ 2 * K := by
  have hD2 : D ≤ D ^ 2 := by nlinarith
  have hM0 : 0 < M := by nlinarith
  have hK : 0 ≤ K := (norm_nonneg _).trans (g.bound 0 le_rfl)
  have hNM2 := row_large hD hM hN hx
  have hdiff : |M - N| ≤ 40 * D ^ 2 := by
    rw [abs_le]
    refine ⟨by linarith, ?_⟩
    by_contra! h3
    have h4 : 0 < M - N := by linarith [sq_nonneg D]
    have h5 : 40 * D ^ 2 * M < (M - N) * M := mul_lt_mul_of_pos_right h3 hM0
    nlinarith
  have hU' := side_near hD hM hN hx h1 hh hU hU2
  have hV' := side_near (h := -h) hD hM hN hx h2 (by rwa [abs_neg]) hV (by rw [hV2]; ring)
  obtain ⟨a1, a2⟩ := arc_near hD hM hN hNM hx hz₁
  obtain ⟨b1, b2⟩ := arc_near hD hM hN hNM hx hz₂
  have hsM : 0 < √M := sqrt_pos.2 hM0
  have hss : √M * (7 * D / √M) = 7 * D := by field_simp
  have hs0 : 0 ≤ 7 * D / √M := by positivity
  have hDK : D * D * K = D ^ 2 * K := by ring
  have hDK' : D ^ 2 * K ≥ 0 := by positivity
  generalize 7 * D / √M = s at *
  have main : ‖U • a (arc z₁) - V • a (arc z₂)‖ ≤ 490 * D ^ 2 * K := by
    rcases hint with h3 | h3
    · have c1 : ‖a (arc z₁) - a (arc z₂)‖ ≤ 8 * K * s := by
        have d1 := (g.lipschitz (arc_nonneg z₁)).trans (mul_le_mul_of_nonneg_left a1 hK)
        have d2 := (g.lipschitz (arc_nonneg z₂)).trans (mul_le_mul_of_nonneg_left b1 hK)
        rw [show a (arc z₁) - a (arc z₂) = (a (arc z₁) - a 0) - (a (arc z₂) - a 0) by ring]
        exact (norm_sub_le _ _).trans (by linarith)
      have c2 : |U - V| ≤ 10 * D ^ 2 := side_diff hD hdiff h1 h2 hk hk' hU hV (by rw [h3]; exact hU2) (by rw [h3]; exact hV2)
      rw [show U • a (arc z₁) - V • a (arc z₂) = U • (a (arc z₁) - a (arc z₂)) + (U - V) • a (arc z₂) by module]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hU, Real.norm_eq_abs]
      calc _ ≤ 7 * D * √M * (8 * K * s) + 10 * D ^ 2 * K :=
            add_le_add (mul_le_mul hU' c1 (norm_nonneg _) (by positivity)) (mul_le_mul c2 (g.bound _ (arc_nonneg _)) (norm_nonneg _) (by positivity))
        _ = 56 * D * K * (√M * s) + 10 * D ^ 2 * K := by ring
        _ ≤ _ := by rw [hss]; linarith
    · have c1 : ∀ z, tanh (arc z) ≤ s → ‖a (arc z)‖ ≤ 2 * K * s := fun z hz => by
        have d1 := (g.vanish _ (arc_nonneg z)).trans (mul_le_mul_of_nonneg_left hz hK)
        linarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg (a (arc z)))]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hU, Real.norm_of_nonneg hV]
      calc _ ≤ 7 * D * √M * (2 * K * s) + 7 * D * √M * (2 * K * s) :=
            add_le_add (mul_le_mul hU' (c1 _ a2) (norm_nonneg _) (by positivity)) (mul_le_mul hV' (c1 _ b2) (norm_nonneg _) (by positivity))
        _ = 28 * D * K * (√M * s) := by ring
        _ ≤ _ := by rw [hss]; linarith
  have hr : N / M ≤ 800 / 490 := by rw [div_le_iff₀ hM0]; linarith
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ 800 / 490 * (490 * D ^ 2 * K) := mul_le_mul hr main (norm_nonneg _) (by norm_num)
    _ = _ := by ring

end

end TwoReflections.Mode

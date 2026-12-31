/-
"A Uniform Volume Gap at Equal Weights", Section 8.2: Lemma 8.2 on both sides of the stopping point, in the form `OutW` in which
the later estimates use it, and the bounds of the coefficients.
-/
import UniformGap.OuterPos
import UniformGap.OuterNegLoss

namespace UniformGap

/-- What the later estimates use of the lower weight `Wt` and of the coefficient bound `bi`: equations (out-size), (out-above),
(out-below), (out-every), and the exact weight below the stopping point. -/
structure OutW (σ h M t v x T L f g b X Y D X₂ R bi Wt : ℝ) : Prop where
  w1 : M / 8192 + X₂ / 64 ≤ Wt
  wR : v * R / 32 ≤ Wt
  b0 : 0 ≤ bi
  b3 : bi ≤ 3 * x
  alt : (T ≤ t ∧ L + 1 / 2 ≤ t ∧ bi ≤ 4 * v ∧ v * (X + Y) / 3 ≤ Wt ∧ (g ^ 2 - f ^ 2) / 2 ≤ Wt) ∨
    ∃ u, t ≤ L - 1 / 2 ∧ 0 < u ∧ u < 1 ∧ u * L = t ∧ bi ≤ 2 * v + 2 + 2 * (L - t) ∧
      (2 * (1 - u) / 3 + u * v) * X₂ ≤ 2 * Wt ∧ (σ = 1 → (2 * (1 - u) * h / 4 + u * v) * R ≤ 2 * Wt) ∧
      (σ = -1 → 2 * (1 - u) * b ^ 2 / 20 ≤ 2 * Wt) ∧
      (σ = 1 → T ≤ t → u ^ 2 * (g ^ 2 - f ^ 2) / 2048 ≤ 2 * Wt) ∧
      ∃ Fs Fb, 2 * Wt = (1 + Fs) * D + (Fb + 2 * v) * X + (2 * v - Fb) * Y ∧ 0 ≤ 1 + Fs ∧ 1 + Fs ≤ 2 ∧
        0 ≤ Fb ∧ Fb ≤ 2 * (L - t)

/-- The cubic lies between `0` and `min(r, 2L - r)`. -/
lemma cubF_bounds {κ L r : ℝ} (hκ : 0 < κ) (hL : κ * L = 1 / 2) (h0 : 0 ≤ r) (h1 : r ≤ 2 * L) :
    0 ≤ cubF κ r ∧ cubF κ r ≤ r ∧ cubF κ r ≤ 2 * L - r := by
  have h2 : κ * r ≤ 1 := by
    have : κ * r ≤ κ * (2 * L) := by gcongr
    linarith
  have h3 : 0 ≤ κ * r := by positivity
  have h4 : 0 ≤ r * (1 - κ * r) := mul_nonneg h0 (by linarith)
  have h5 : cubF κ r ≤ r * (1 - κ * r) := by unfold cubF; nlinarith
  have h6 : r * (1 - κ * r) = κ * r * (2 * L - r) := by linear_combination -2 * r * hL
  refine ⟨mul_nonneg (by linarith) h4, h5.trans (by nlinarith), h5.trans ?_⟩
  rw [h6]; exact mul_le_of_le_one_left (by linarith) h2

namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R T S L f g κ u : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
variable (K : OutStop h Q σ P t T S L f g)
include H K

/-- **Lemma 8.2 beyond the stopping point.** -/
theorem weight_above (ht : L + 1 / 2 ≤ t) {Wt : ℝ} (hW : 2 * Wt = D + 2 * v * X + 2 * v * Y) :
    OutW σ h M t v x T L f g b X Y D X₂ R (2 * v + 1) Wt := by
  have hT : T ≤ t := by
    rcases le_or_gt T (P / 100) with h | h
    · linarith [(K.small h).1, K.T0]
    · linarith [(K.big h).1]
  have h1 := H.f_le_g K hT; have h2 := H.f0 K; have h3 := H.g_le_b K; have h4 := H.fz_le_f K
  have h5 := H.D_ge; have hv := H.v1; have hX := H.X0; have hY := H.Y1; have hz := H.z32; have hM := H.M8
  have h6 : g ^ 2 - f ^ 2 ≤ b ^ 2 - fz ^ 2 :=
    sub_le_sub (pow_le_pow_left₀ (by linarith) (by linarith) 2) (pow_le_pow_left₀ H.fz0 (by linarith) 2)
  have h7 : 0 ≤ g ^ 2 - f ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ h2 h1 2)
  have h8 : X / z ≤ 2 / 3 * X := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h9 : 1 / 2 * X ≤ v * X := by gcongr
  have h10 : 0 ≤ v * Y := by positivity
  have h11 : v * R ≤ v * Y := mul_le_mul_of_nonneg_left H.R_le_Y (by linarith)
  have h12 := H.X_eq; have h13 := H.del0
  refine ⟨by linarith, by linarith, by linarith, by linarith [H.hx, H.t1], Or.inl ⟨hT, ht, by linarith, by linarith, by linarith⟩⟩

set_option maxHeartbeats 400000 in
/-- **Lemma 8.2 below the stopping point.** -/
theorem weight_below (B : OutBelow L t κ u) {Wt : ℝ}
    (hW : 2 * Wt = (1 + (cubF κ (2 * t + 1) - cubF κ (2 * t - 1)) / 2) * D +
      ((cubF κ (2 * t + 1) + cubF κ (2 * t - 1)) / 2 + 2 * v) * X +
      (2 * v - (cubF κ (2 * t + 1) + cubF κ (2 * t - 1)) / 2) * Y) :
    OutW σ h M t v x T L f g b X Y D X₂ R (2 * v + 2 + 2 * min t (L - t)) Wt := by
  have ht := H.t1; have hv := H.v1; have htL := B.tL; have hκ := B.κ0 H.t1; have hu0 := B.u0 H.t1
  have hu1 := B.u1 H.t1; have hM := H.M8; have hX := H.X₂0; have hR := H.R0; have hh := H.h1
  obtain ⟨W₂, h0⟩ : ∃ W₂, W₂ = 2 * (1 - u) * D + (2 * t - κ * (4 * t ^ 2 + 1) + 2 * v) * X +
      (2 * v - (2 * t - κ * (4 * t ^ 2 + 1))) * Y := ⟨_, rfl⟩
  have h1 := H.quad B.hu h0
  have h2 := hW.trans (cubic B.hu rfl rfl h0)
  obtain ⟨a1, a2, a3⟩ := cubF_bounds hκ B.κL (by linarith : 0 ≤ 2 * t + 1) (by linarith)
  obtain ⟨b1, b2, b3⟩ := cubF_bounds hκ B.κL (by linarith : 0 ≤ 2 * t - 1) (by linarith)
  have hslope : (cubF κ (2 * t + 1) - cubF κ (2 * t - 1)) / 2 =
      1 - 2 * u - (2 * u - 3 * u ^ 2 - κ ^ 2) / 2048 := by unfold cubF; rw [B.hu]; ring
  have hκu : κ ≤ u := by rw [B.hu]; linarith [mul_le_mul_of_nonneg_left ht hκ.le]
  have s1 : 0 ≤ 1 + (cubF κ (2 * t + 1) - cubF κ (2 * t - 1)) / 2 := by
    rw [hslope]; nlinarith [sq_nonneg κ]
  have s2 : 1 + (cubF κ (2 * t + 1) - cubF κ (2 * t - 1)) / 2 ≤ 2 := by
    rw [hslope]
    have : κ ^ 2 ≤ u := by nlinarith
    nlinarith
  have hmin1 := min_le_left t (L - t); have hmin2 := min_le_right t (L - t)
  have hmin0 : 0 ≤ min t (L - t) := le_min (by linarith) (by linarith)
  have hu1' : 0 ≤ 1 - u := by linarith
  have p0 : 1 ≤ 2 * (1 - u) + u ^ 2 := by linarith [sq_nonneg (1 - u)]
  have p1 : M ≤ 2 * (1 - u) * M + u ^ 2 * M := by
    linarith [mul_nonneg (by linarith : 0 ≤ M) (sub_nonneg.2 p0)]
  have p1' : 0 ≤ 2 * (1 - u) * M := by positivity
  have p1'' : 0 ≤ u ^ 2 * M := by positivity
  have p2 : 1 / 2 ≤ 2 * (1 - u) / 3 + u * v := by
    linarith [mul_le_mul_of_nonneg_left hv hu0.le]
  have p3 : 1 / 2 * X₂ ≤ (2 * (1 - u) / 3 + u * v) * X₂ := by gcongr
  have p4 : 0 ≤ 2 * (1 - u) * (h * R) := by positivity
  have p5 : 0 ≤ u * v * R := by positivity
  have p6 : 0 ≤ 2 * (1 - u) * b ^ 2 / 20 := by positivity
  have hb0 : 0 ≤ 2 * v + 2 + 2 * min t (L - t) := by linarith
  have hb3 : 2 * v + 2 + 2 * min t (L - t) ≤ 3 * x := by linarith [H.hx, H.x2]
  have hbL : 2 * v + 2 + 2 * min t (L - t) ≤ 2 * v + 2 + 2 * (L - t) := by linarith
  have hF : ∃ Fs Fb, 2 * Wt = (1 + Fs) * D + (Fb + 2 * v) * X + (2 * v - Fb) * Y ∧ 0 ≤ 1 + Fs ∧ 1 + Fs ≤ 2 ∧
        0 ≤ Fb ∧ Fb ≤ 2 * (L - t) := ⟨_, _, hW, s1, s2, by linarith, by linarith⟩
  rcases H.hσ with hs | hs
  · have h3 := H.below_pos K B hs h2 h1
    have p7 : 0 ≤ (if T ≤ t then u ^ 2 * (g ^ 2 - f ^ 2) / 2048 else 0) := by
      split_ifs with h
      · have : 0 ≤ g ^ 2 - f ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ (H.f0 K) (H.f_le_g K h) 2)
        positivity
      · exact le_rfl
    have p8 : v * R / 32 ≤ (2 * (1 - u) * (h * R) / 4 + u * v * R) / 2 := by
      have := H.v_lt_h'
      have e : (2 * (1 - u) * (h * R) / 4 + u * v * R) / 2 - v * R / 32 =
        ((1 - u) * (h - v) / 4 + (1 - u) * v * (7 / 32) + u * v * (15 / 32)) * R := by ring
      have : 0 ≤ ((1 - u) * (h - v) / 4 + (1 - u) * v * (7 / 32) + u * v * (15 / 32)) * R := by
        have : 0 ≤ 1 - u := by linarith
        have : 0 ≤ h - v := by linarith
        positivity
      linarith
    refine ⟨by linarith, by linarith, hb0, hb3, Or.inr ⟨u, htL, hu0, hu1, B.uL, hbL, by linarith,
      fun _ => by linarith, fun h => ?_, fun _ h => ?_, hF⟩⟩
    · rw [hs] at h; norm_num at h
    · rw [ite_eq_left h] at h3
      linarith
  · have h3 := H.below_neg K B hs h2 h1
    have hR0 : R = 0 := by
      rcases H.hR with ⟨h, -⟩ | ⟨-, h⟩
      · rw [hs] at h; norm_num at h
      · exact h
    refine ⟨by linarith, ?_, hb0, hb3, Or.inr ⟨u, htL, hu0, hu1, B.uL, hbL, by linarith,
      fun h => ?_, fun _ => by linarith, fun h => ?_, hF⟩⟩
    · rw [hR0]; linarith
    · rw [hs] at h; norm_num at h
    · rw [hs] at h; norm_num at h
end OutSite

end UniformGap

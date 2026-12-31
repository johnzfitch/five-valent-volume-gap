/-
"A Uniform Volume Gap at Equal Weights", Section 5: the three ranges of the source weight above the cut,
assembled from the real-variable inequalities, and the lower bound of `ρ`.
-/
import UniformGap.UpperSite
import UniformGap.UpperLine
import UniformGap.UpperBend

namespace UniformGap

open VolumeGap Finset UpperReal

variable {c : Spins}

/-- `ρ ≥ S' √p_*`. -/
theorem rho_ge (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.src) (hz : c.P ≤ ez p) :
    (ez p + ew p) * √(min (ex p) (min (ew p) c.h)) ≤ c.rho p := by
  obtain ⟨t, v, e, f, h⟩ := above_facts hc hp hz
  have hJ := (pairing_basic hc).2.2.2.2.2.1
  have hx : ex p = ez p + 1 / 2 := by unfold ex ez; ring
  have hh : c.h = c.H - 1 / 2 := by unfold Spins.h Spins.H; ring
  have hH : c.H = c.J + 1 := rfl
  have h0 : 0 ≤ min (ex p) (min (ew p) c.h) :=
    le_min (by linarith [h.z_ge]) (le_min (by linarith [h.w_ge]) (by linarith))
  have h1 : min (ex p) (min (ew p) c.h) ≤ ex p := min_le_left _ _
  have h2 : min (ex p) (min (ew p) c.h) ≤ ew p := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : min (ex p) (min (ew p) c.h) ≤ c.h := (min_le_right _ _).trans (min_le_right _ _)
  generalize min (ex p) (min (ew p) c.h) = q at *
  have hs : 0 ≤ ez p + ew p := by linarith [h.z_ge, h.w_ge]
  have key := rho_sq (s := ez p + ew p) (H := c.H) (d := ez p - ew p) (p := q) h.s_ge
    (abs_le.2 ⟨by linarith [h.neg_d_le], h.d_le⟩) h0 (by linarith)
    (by rcases abs_cases (ez p - ew p) with ⟨g, -⟩ | ⟨g, -⟩ <;> rw [g] <;> linarith)
  unfold Spins.rho
  rw [← Real.sqrt_sq hs, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  refine key.trans (le_of_eq ?_)
  rw [hx, hh]; ring

/-- The first range, `D₀ < 0`: `W₊ ≥ (M - 1)/4`. -/
theorem range_clip (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.src) (hz : c.P ≤ ez p)
    (hD : c.D₀ < 0) : (c.M - 1) / 4 ≤ c.WP p := by
  obtain ⟨t, v, e, f, h⟩ := above_facts hc hp hz
  have hs := (src_facts hp).1
  obtain ⟨hB, -, -, -, -, hJ, -⟩ := pairing_basic hc
  obtain ⟨-, -, -, -, -, -, -, -, hM1, hM2⟩ := scales hc
  have hH : c.H = c.J + 1 := rfl
  have hD' : c.D₀ = c.H + c.Q - c.P := rfl
  have hQ1 := (Q_spec hc).1
  have hnb : ¬ c.P + 2 * c.H < c.Q := by intro g; linarith
  have hw2 : 2 ≤ ew p := by
    rcases ew_cases hc hs (by linarith [h.d_le]) with g | g
    · linarith [h.d_le]
    · exact g
  have hv1 : v ≤ 1 := by
    by_contra g; push Not at g
    nlinarith [h.hQ, h.d_le]
  have hf : f * (ew p ^ 2 - 1) = ew p * (1 - v ^ 2) * v ^ 2 := by
    rcases h.hf with g | g
    · linarith [g.1]
    · exact g.2
  have hvt : v ≤ t := by
    by_contra g; push Not at g
    have a1 := h.hP; have a2 := h.hQ
    have a3 : ez p - t * ez p ≤ ew p - v * ew p := by linarith [h.d_le]
    have a4 : v * ew p ≤ t * ez p := by linarith
    have h1 := h.z_ge
    have h3 := h.v0
    rcases eq_or_lt_of_le hv1 with r | r
    · subst r
      nlinarith
    · have b1 := mul_le_mul_of_nonneg_left a3 h3
      have b2 := mul_le_mul_of_nonneg_right a4 (show 0 ≤ 1 - v by linarith)
      nlinarith [mul_pos (sub_pos.2 g) (show 0 < ez p by linarith)]
  have key := clip_case (M := c.M) (z := ez p) (w := ew p) (t := t) (v := v) (ez := e) (ew := f)
    (D := -c.D₀) (β := c.H - (ez p - ew p)) (by linarith) (by linarith [h.z_ge]) hw2 h.v0 h.t0 h.t1
    (by linarith) (by linarith [h.d_le]) hvt (by linarith [h.hP, h.hQ])
    (corr_nonneg (by linarith [h.z_ge]) h.t0 h.t1 h.he) (corr_nonneg (by linarith) h.v0 hv1 hf)
    (corr_le hw2 hf) rfl rfl rfl h.hVz h.hVw
  have hline (s : ℝ) : c.bentLine s = 1 / 2 * s + c.H - 3 / 2 * c.P + 1 / 2 * c.Q := by
    rw [bentLine_of_not hnb]; unfold Spins.line; rw [tau_neg hD]; ring
  have hP := h.hP; have hQ := h.hQ
  have w := two_WP hc hs (ap := max 0 (ez p - t * ez p + (c.H - (ez p - ew p) - -c.D₀) / 2 + 1 / 2))
    (am := max 0 (ez p - t * ez p + (c.H - (ez p - ew p) - -c.D₀) / 2 - 1 / 2))
    (by rw [hline]; congr 1; linarith) (by rw [hline]; congr 1; linarith) rfl
  rw [shift_eq_zero fun g => hnb g.2.1] at w
  unfold margin at key
  rw [← hP, ← hQ] at key
  rw [← hP] at w
  linarith

set_option maxHeartbeats 800000 in
/-- The second range, `D₀ ≥ 0` before the bend: `2W₊ ≥ (M - 1/3)/16`, and `2W₊ ≥ (M + 2y²)/16` for
`y = w - Q < 0`. -/
theorem range_init (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.src) (hz : c.P ≤ ez p)
    (hD : 0 ≤ c.D₀) (hb : ¬ c.P + 2 * c.H < c.Q ∨ ez p + ew p ≤ c.bend - 1) :
    1 / 16 * (c.M - 1 / 3) ≤ 2 * c.WP p ∧
      (ew p < c.Q → 1 / 16 * (c.M + 2 * (ew p - c.Q) ^ 2) ≤ 2 * c.WP p) := by
  obtain ⟨t, v, e, f, h⟩ := above_facts hc hp hz
  have hs := (src_facts hp).1
  obtain ⟨hB, -, -, -, -, hJ, -⟩ := pairing_basic hc
  have hH : c.H = c.J + 1 := rfl
  have hD' : c.D₀ = c.H + c.Q - c.P := rfl
  have hP1 := (P_spec hc).1
  have hQ1 := (Q_spec hc).1
  have hP := h.hP; have hQ := h.hQ
  have hz0 := h.z_ge; have hw0 := h.w_ge
  have hd := h.d_le; have hd' := h.neg_d_le
  have he0 := corr_nonneg (by linarith) h.t0 h.t1 h.he
  have hline (s : ℝ) (g : s ≤ ez p + ew p + 1) :
      c.bentLine s = 15 / 16 * s + c.H - 31 / 16 * c.P + 1 / 16 * c.Q := by
    have : c.bentLine s = c.line s := by
      rcases hb with hb | hb
      · exact bentLine_of_not hb
      · exact bentLine_of_le (by linarith)
    rw [this]; unfold Spins.line; rw [tau_nonneg hD]; ring
  have w := two_WP hc hs rfl rfl rfl
  rw [hline _ le_rfl, hline _ (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    at w
  have hsh : 0 ≤ c.shift * -c.X p := by
    apply mul_nonneg (shift_nonneg hc)
    rw [h.hVz]
    have : t ^ 4 ≤ 1 := pow_le_one₀ h.t0 h.t1
    exact add_nonneg (mul_nonneg (by linarith) (by linarith)) he0
  have neg (g : ew p < c.Q) : 1 / 16 * (c.M + 2 * (ew p - c.Q) ^ 2) ≤ 2 * c.WP p := by
    have hv1 : 1 < v := by
      by_contra r; push Not at r
      nlinarith
    have hf : f ≤ 0 := by
      rcases h.hf with r | r
      · exact r.2.2
      · exact corr_nonpos (by linarith [r.1]) hv1.le r.2
    have hl : 0 ≤ ez p - t * ez p := by linarith
    have t2 : t ^ 2 ≤ 1 := pow_le_one₀ h.t0 h.t1
    have t3 : t ^ 3 ≤ 1 := pow_le_one₀ h.t0 h.t1
    have t0 := h.t0
    have e1 : ez p * (1 - t ^ 4) = (ez p - t * ez p) * (1 + t + t ^ 2 + t ^ 3) := by ring
    have e2 : ew p * (1 - v ^ 4) = (ew p - v * ew p) * (1 + v + v ^ 2 + v ^ 3) := by ring
    have he8 : e ≤ 8 / 11 * (ez p - t * ez p) := by
      have a1 : e * (ez p ^ 2 - 1) = (ez p - t * ez p) * ((1 + t) * t ^ 2) := by rw [h.he]; ring
      have a2 : (1 + t) * t ^ 2 ≤ 2 := by nlinarith
      have a3 := mul_le_mul_of_nonneg_left a2 hl
      have a4 : e * (11 / 4) ≤ e * (ez p ^ 2 - 1) :=
        mul_le_mul_of_nonneg_left (by linarith [h.z_sq]) he0
      linarith
    have b1 : ez p - c.P ≤ -c.X p := by
      rw [h.hVz, e1, hP]
      nlinarith [mul_nonneg hl (show 0 ≤ t + t ^ 2 + t ^ 3 by positivity)]
    have b2 : -c.X p ≤ 52 / 11 * (ez p - c.P) := by
      rw [h.hVz, e1, hP]
      nlinarith [mul_le_mul_of_nonneg_left (show 1 + t + t ^ 2 + t ^ 3 ≤ 4 by linarith [h.t1]) hl]
    have b3 : -c.Y p ≤ 4 * (ew p - c.Q) := by
      rw [h.hVw, e2, hQ]
      have v2 : 1 ≤ v ^ 2 := one_le_pow₀ hv1.le
      have v3 : 1 ≤ v ^ 3 := one_le_pow₀ hv1.le
      have := mul_le_mul_of_nonpos_left (show (4 : ℝ) ≤ 1 + v + v ^ 2 + v ^ 3 by linarith)
        (show ew p - v * ew p ≤ 0 by linarith)
      linarith
    have b4 : 2 * (ez p ^ 2 - c.P ^ 2) - c.P * -c.X p ≤ 8 * (ez p - c.P) ^ 2 := by
      rw [h.hVz, hP]
      have a1 : 2 * (ez p ^ 2 - (t * ez p) ^ 2) - t * ez p * (ez p * (1 - t ^ 4) + e) =
          (ez p - t * ez p) ^ 2 * (2 + 3 * t + 2 * t ^ 2 + t ^ 3) - t * ez p * e := by ring
      rw [a1]
      have a2 := mul_le_mul_of_nonneg_left
        (show 2 + 3 * t + 2 * t ^ 2 + t ^ 3 ≤ 8 by linarith [h.t1]) (sq_nonneg (ez p - t * ez p))
      have a3 : 0 ≤ t * ez p * e := by positivity
      linarith
    have key := init_neg (M := c.M) (z := ez p) (w := ew p) (P := c.P) (Q := c.Q)
      (β := c.H - (ez p - ew p)) (by linarith) (by linarith) (by linarith) (by linarith) b1 b2 b3 b4
    unfold margin at key
    nlinarith
  refine ⟨?_, neg⟩
  rcases lt_or_ge (ew p) c.Q with g | g
  · linarith [neg g, sq_nonneg (ew p - c.Q)]
  · have hv1 : v ≤ 1 := by
      by_contra r; push Not at r
      nlinarith
    have hf : f ≤ 0 ∨ 2 ≤ ew p ∧ f * (ew p ^ 2 - 1) = ew p * (1 - v ^ 2) * v ^ 2 := by
      rcases h.hf with r | r
      · exact Or.inl r.2.2
      · rcases ew_cases hc hs g with q | q
        · linarith [r.1]
        · exact Or.inr ⟨q, r.2⟩
    have hcc : v * ew p ≤ t * ez p + 2 * c.H ∨ ez p + ew p ≤ 2 * (t * ez p + v * ew p) := by
      rw [← hP, ← hQ]
      rcases hb with hb | hb
      · left; linarith
      · right
        have := (bend_near c).2
        unfold Spins.Sig at this
        linarith
    have key := init_pos (M := c.M) (z := ez p) (w := ew p) (t := t) (v := v) (ez := e) (ew := f)
      (β := c.H - (ez p - ew p)) (H := c.H) (by linarith) hw0 h.t0 h.t1 h.v0 hv1 (by linarith) rfl
      hd' (by linarith) he0 hf hcc h.hVz h.hVw
    unfold margin at key
    rw [← hP, ← hQ] at key
    nlinarith

set_option maxHeartbeats 800000 in
/-- The third range, after the bend: `W₊ ≥ B/256`. -/
theorem range_last (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.src) (hz : c.P ≤ ez p)
    (hb : c.P + 2 * c.H < c.Q) (hs' : c.bend + 1 ≤ ez p + ew p) : c.B / 256 ≤ c.WP p := by
  obtain ⟨t, v, e, f, h⟩ := above_facts hc hp hz
  have hs := (src_facts hp).1
  obtain ⟨hB, hm1, hn1, ha5, -, hJ, haB, hm8, hn8, -⟩ := pairing_basic hc
  have hH : c.H = c.J + 1 := rfl
  have hD' : c.D₀ = c.H + c.Q - c.P := rfl
  have hSg : c.Sig = c.P + c.Q := rfl
  have hP1 := (P_spec hc).1
  have hQ1 := (Q_spec hc).1
  have hP := h.hP; have hQ := h.hQ
  have hz0 := h.z_ge; have hw0 := h.w_ge
  have hd := h.d_le; have hd' := h.neg_d_le
  have he0 := corr_nonneg (by linarith) h.t0 h.t1 h.he
  obtain ⟨n1, n2⟩ := bend_near c
  have hl : 3 / 4 * c.Q ≤ ez p - c.P := by linarith
  have hw2 : 2 ≤ ew p := by linarith
  have ht2 : t ≤ 1 / 2 := by
    by_contra r; push Not at r
    nlinarith
  have htv : t ≤ v := by
    by_contra r; push Not at r
    have a1 : ew p * (v - t) = c.Q - c.P + t * (ez p - ew p) := by rw [hP, hQ]; ring
    have a2 : 0 < c.Q - c.P + t * (ez p - ew p) := by
      linarith [mul_nonneg h.t0 (show 0 ≤ ez p - ew p + (c.H - 1) by linarith),
        mul_nonneg (sub_nonneg.2 h.t1) (show 0 ≤ c.H - 1 by linarith)]
    linarith [mul_pos (sub_pos.2 r) (show 0 < ew p by linarith)]
  have hf6 : f ≤ 1 / 6 := by
    have hf : f * (ew p ^ 2 - 1) = ew p * (1 - v ^ 2) * v ^ 2 := by
      rcases h.hf with g | g
      · linarith [g.1]
      · exact g.2
    have := corr_le hw2 hf
    by_contra r; push Not at r
    nlinarith
  obtain ⟨C₁, hC⟩ : ∃ C₁, C₁ = c.Sig / 16 + (c.bendR - 1 / 16) * c.bend := ⟨_, rfl⟩
  have t4 : t ^ 4 ≤ 1 := pow_le_one₀ h.t0 h.t1
  have t4' : 0 ≤ t ^ 4 := pow_nonneg h.t0 4
  obtain ⟨c1, c2, c2', c3⟩ := bend_coeff (s := ez p + ew p) (l := ez p - c.P) (z := ez p)
    (w := ew p) (x := ew p + c.H - c.P) (τ := 1 - t ^ 4) (bendR_cases' c) hC n1 n2 (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [hP] at c1 c2 c2' c3
  have key := final_line (M := c.M) (Δ := c.Del) (H := c.H) (by linarith) h.t0 ht2 htv
    (by linarith) (abs_le.2 ⟨by linarith, hd⟩) he0 hf6 (by rw [← hP, ← hQ]; rfl) c1 c2 c2' c3
    h.hVz h.hVw
  rw [← hP, ← hQ, bendR_mul_Del] at key
  have hline (s : ℝ) (g : c.bend ≤ s) :
      c.bentLine s = (1 - c.bendR) * s + c.H - 2 * c.P + C₁ := by
    rw [bentLine_of_ge hb g]; unfold Spins.line; rw [tau_nonneg (by linarith), hC, hSg]; ring
  have hR : c.bendR ≤ 1 / 16 := by
    rcases bendR_cases' c with r | r | r <;> rw [r] <;> norm_num
  have hpos (s : ℝ) (g : c.bend ≤ s) : 0 ≤ c.bentLine s := by
    rw [bentLine_of_ge hb g]
    have a1 : 0 ≤ c.line c.bend := by
      unfold Spins.line; rw [tau_nonneg (by linarith)]; linarith
    exact add_nonneg a1 (mul_nonneg (by linarith) (by linarith))
  have w := two_WP hc hs rfl rfl rfl
  rw [max_eq_right (hpos _ (by linarith)), max_eq_right (hpos _ (by linarith)),
    hline _ (by linarith), hline _ (by linarith)] at w
  have hVz : ez p - c.P ≤ -c.X p := by
    have e1 : ez p * (1 - t ^ 4) = (ez p - t * ez p) * (1 + t + t ^ 2 + t ^ 3) := by ring
    have ht0 := h.t0
    rw [h.hVz, e1, hP]
    nlinarith [mul_nonneg (show 0 ≤ ez p - t * ez p by linarith)
      (show 0 ≤ t + t ^ 2 + t ^ 3 by positivity)]
  have base : |c.Del| / 16 + c.Q * c.H + 2 * (c.shift * -c.X p) ≤ 2 * c.WP p := by
    have : c.Q * c.H ≤ 11 / 8 * (ez p - c.P) * c.H :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    unfold margin at key
    linarith
  have hsh : 0 ≤ c.shift * -c.X p := mul_nonneg (shift_nonneg hc) (by linarith)
  have hBB : c.B ≤ c.a := by linarith
  by_cases hab : c.a = c.b
  · by_cases hq : c.h * c.Q ≤ c.B / 128
    · have g : c.shift * (3 / 4 * c.Q) ≤ c.shift * -c.X p :=
        mul_le_mul_of_nonneg_left (by linarith) (shift_nonneg hc)
      rw [shift_eq ⟨hab, hb, hq⟩, show c.B / c.Q * (3 / 4 * c.Q) = 3 / 4 * c.B by field_simp] at g
      rw [shift_eq ⟨hab, hb, hq⟩] at base
      have : 0 ≤ |c.Del| := abs_nonneg _
      have : 0 ≤ c.Q * c.H := mul_nonneg (by linarith) (by linarith)
      linarith
    · push Not at hq
      have : c.h * c.Q ≤ c.Q * c.H := by
        have : c.h = c.H - 1 / 2 := by unfold Spins.h Spins.H; ring
        rw [this]; nlinarith
      have : 0 ≤ |c.Del| := abs_nonneg _
      linarith
  · have hab' : 1 / 2 ≤ |c.a - c.b| := by
      have e1 : c.a - c.b = (((c.a₂ : ℤ) + c.a₃ - c.a₄ - c.a₅ : ℤ) : ℝ) / 2 := by
        unfold Spins.a Spins.b; push_cast; ring
      have h1 : ((c.a₂ : ℤ) + c.a₃ - c.a₄ - c.a₅ : ℤ) ≠ 0 := by
        intro r; apply hab
        rw [r] at e1; norm_num at e1; linarith
      have h2 : (1 : ℝ) ≤ |(((c.a₂ : ℤ) + c.a₃ - c.a₄ - c.a₅ : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs h1
      rw [e1, abs_div, abs_two]; linarith
    have := delta_large (Δ := c.Del) (Q := c.Q) rfl hab' hBB (by linarith [n_le_b c]) (by linarith)
      (by linarith) (by linarith) hm8.le hn8.le (by linarith) (by linarith)
    linarith

/-- The two bounds of Proposition 5.1 before the factor `√p_*`. -/
theorem upper_core (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.src) (hz : c.P ≤ ez p) :
    c.B / 256 ≤ c.WP p ∧ c.B * c.K / 192 ≤ (ez p + ew p) * c.WP p := by
  obtain ⟨t, v, e, f, h⟩ := above_facts hc hp hz
  obtain ⟨hB, hm1, hn1, ha5, -, hJ, -⟩ := pairing_basic hc
  obtain ⟨-, hP2, -, -, -, -, -, -, hM1, hM2⟩ := scales hc
  have hH : c.H = c.J + 1 := rfl
  have hK : c.K = c.H + c.P + c.Q := rfl
  have hSg : c.Sig = c.P + c.Q := rfl
  have hD' : c.D₀ = c.H + c.Q - c.P := rfl
  have hP1 := (P_spec hc).1
  have hQ1 := (Q_spec hc).1
  have hz0 := h.z_ge; have hw0 := h.w_ge
  have hs := h.s_ge
  -- away from the last segment
  have away (g : c.B / 32 ≤ c.WP p)
      (g' : 2 * (ez p + ew p) < c.Q → c.Q ^ 2 / 64 ≤ c.WP p) :
      c.B / 256 ≤ c.WP p ∧ c.B * c.K / 192 ≤ (ez p + ew p) * c.WP p := by
    refine ⟨by linarith, ?_⟩
    rcases lt_or_ge (2 * (ez p + ew p)) c.Q with r | r
    · have a1 := mul_le_mul_of_nonneg_left (g' r) (show 0 ≤ ez p + ew p by linarith)
      have a2 : c.B ≤ c.Q * (ez p + ew p) := by
        have b1 : c.P * c.P ≤ c.Q * (ez p + ew p) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have b2 : c.P * (2 * c.P) ≤ (ez p + ew p) * c.Q :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        have b3 : c.B ≤ c.a * c.m := by
          have : c.B = c.a - c.m := rfl
          nlinarith
        nlinarith
      have a3 := mul_le_mul_of_nonneg_right a2 (show 0 ≤ c.Q by linarith)
      have a4 : c.B * c.K ≤ c.B * (2 * c.Q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    · have a1 := mul_le_mul_of_nonneg_left g (show 0 ≤ ez p + ew p by linarith)
      have a4 : c.B * c.K ≤ c.B * (4 * (ez p + ew p)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have a5 : 0 ≤ c.B * (ez p + ew p) := mul_nonneg (by linarith) (by linarith)
      nlinarith
  rcases lt_or_ge c.D₀ 0 with hD | hD
  · have := range_clip hc hp hz hD
    exact away (by linarith) (fun r => by linarith)
  · by_cases hb : ¬ c.P + 2 * c.H < c.Q ∨ ez p + ew p ≤ c.bend - 1
    · obtain ⟨g1, g2⟩ := range_init hc hp hz hD hb
      refine away (by linarith) (fun r => ?_)
      have g3 := g2 (by linarith)
      have : (c.Q / 2) ^ 2 ≤ (ew p - c.Q) ^ 2 := by nlinarith
      nlinarith
    · push Not at hb
      have hs' : c.bend + 1 ≤ ez p + ew p := by
        rcases src_bend hp with r | r
        · linarith [hb.2]
        · exact r
      have g := range_last hc hp hz hb.1 hs'
      refine ⟨g, ?_⟩
      have n1 := (bend_near c).1
      have a1 := mul_le_mul_of_nonneg_left g (show 0 ≤ ez p + ew p by linarith)
      have a2 : c.B * c.K ≤ c.B * (3 / 4 * (ez p + ew p)) :=
        mul_le_mul_of_nonneg_left (by linarith [hb.1]) (by linarith)
      nlinarith

end UniformGap

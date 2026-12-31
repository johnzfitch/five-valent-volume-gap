/-
Section 5: the local inequality (5.3) from the second interval check.
-/
import SharpSlope.ExtLocal

namespace SharpSlope

/-- The fields of `laterScalars` in terms of `w' = nw`. -/
theorem scalars_fields {n x z w' l q d d' : ℝ} (h : n * (x ^ 2 * z ^ 4) = w')
    (hl : l = √((1 - w') / (1 - n)))
    (hq : q = (1 - n) ^ (-(7 : ℝ) / 4) * (1 - w') ^ (-(3 : ℝ) / 4))
    (hd : d = (1 - w' / 2) / (2 + n * x)) (hd' : d' = (1 - w' / 2) / (2 - n * x)) :
    (laterScalars n x z).d = d ∧ (laterScalars n x z).J₀ = l * d / (1 - n * x * d) ∧
    (laterScalars n x z).F = (l - 1) / n + x * (l * d / (1 - n * x * d)) ∧
    (laterScalars n x z).W = z / (3 / 20 * √(1 + n * x)) * ((q - 1) / n * (1 + n * x)) ∧
    (laterScalars n x z).G = l / ((1 - n * x * d) * √(1 + n * x)) *
      (1 / (1 + √(1 + n * x)) - (d' - d) / (1 - n * x * d')) ∧
    (laterScalars n x z).Q = (q - 1) / n := by
  subst h hl hq hd hd'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem wX_pred {k u : ℝ} (hk : 0 < k) (hu : 0 < u) :
    wX k u = wX k (u + 1) / √(1 + 1 / k * (k / u)) := by
  have e : 1 + 1 / k * (k / u) = (u + 1) / u := by field_simp
  have hu1 : 0 < u + 1 := by linarith
  have h2 : (u + 1) / k = u / k * ((u + 1) / u) := by field_simp
  have h3 : 0 < √((u + 1) / u) := Real.sqrt_pos.2 (by positivity)
  unfold wX
  rw [e, h2, Real.sqrt_mul (by positivity)]
  field_simp

theorem wY_pred {k s u : ℝ} (hk : 0 < k) (hs : 0 < s) (hu : 0 < u) :
    wY k s u = wX k (u + 1) * (wz k s u / (3 / 20 * √(1 + 1 / k * (k / u)))) *
      (1 - 1 / k * (k / u)) / (k / u) := by
  have h := wY_eq hk hs hu
  have e : wY k s u = wY k s (u + 1) * ((u - 1) / (u + 1)) := by
    have hu1 : 0 < u + 1 := by linarith
    have := (q4 hk).1
    have := (q4 hs).1
    unfold wY; field_simp; ring
  rw [e, h]
  generalize wX k (u + 1) * (wz k s u / (3 / 20 * √(1 + 1 / k * (k / u)))) = P
  have hu1 : 0 < u + 1 := by linarith
  field_simp

theorem wβ_eq {k s u : ℝ} (hk : 0 < k) (hu : 0 < u) :
    1 / k * (k / u) * ((1 - 1 / s / 2) / (2 + 1 / k * (k / u))) = wβ s (u + 1) := by
  unfold wβ
  have h1 : 2 * (u + 1) - 1 = 2 * u + 1 := by ring
  rw [h1, show 1 / k * (k / u) = 1 / u by field_simp, show 1 / (2 * s) = 1 / s / 2 by
    rw [mul_comm, div_div]]
  generalize 1 / s / 2 = p
  field_simp

theorem wβ_eq' {k s u : ℝ} (hk : 0 < k) (hu : 1 < u) :
    1 / k * (k / u) * ((1 - 1 / s / 2) / (2 - 1 / k * (k / u))) = wβ s u := by
  unfold wβ
  have hu0 : 0 < u := by linarith
  have h2 : 2 * u - 1 ≠ 0 := by linarith
  have h3 : 2 - 1 / u ≠ 0 := by
    have : 1 / u < 1 := by rw [div_lt_one hu0]; exact hu
    linarith
  rw [show 1 / k * (k / u) = 1 / u by field_simp, show 1 / (2 * s) = 1 / s / 2 by
    rw [mul_comm, div_div]]
  generalize 1 / s / 2 = p
  have : (2 : ℝ) - 1 / u = (2 * u - 1) / u := by field_simp
  rw [this]; field_simp

theorem wH_mono {k s t V V' : ℝ} (hY : 0 ≤ wY k s t) (hq : 1 ≤ wq k s) (hV : 0 ≤ V) (h : V ≤ V') :
    wH k s t V ≤ wH k s t V' := by
  unfold wH
  have h1 : wY k s t * V ≤ wY k s t * V' := mul_le_mul_of_nonneg_left h hY
  have h2 : 1 + (wq k s - 1) / 2 * (1 + V) ≤ 1 + (wq k s - 1) / 2 * (1 + V') := by nlinarith
  have h3 : 0 ≤ 1 + (wq k s - 1) / 2 * (1 + V) := by
    have := mul_nonneg (sub_nonneg.2 hq) (by linarith : 0 ≤ 1 + V)
    linarith
  have := mul_le_mul h1 h2 h3 (mul_nonneg hY (hV.trans h))
  linarith

/-- The range of the parameters of the step `k`, `s = B + k`, `u = t - 1 = k + i - 1`. -/
theorem range_phys {k s u : ℝ} (hk : 2 ≤ k) (hku : k ≤ u) (h3 : 3 * k < 2 * s) :
    Range (1 / k) (k / u) (wz k s u) := by
  have hk0 : 0 < k := by linarith
  have hu : 0 < u := by linarith
  have hs : 0 < s := by linarith
  refine ⟨by positivity, ?_, by positivity, (div_le_one hu).2 hku, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) hk
  · unfold wz
    have := (q4 hk0).1; have := (q4 hs).1; have := Real.sqrt_pos.2 hu
    positivity
  · rw [wzw hk0 hs hu, ← mul_div_assoc, div_lt_iff₀ hs]; linarith

/-- (5.4): the horizontal part. -/
theorem Ai_phys {k s u : ℝ} (hk : 2 ≤ k) (hku : k ≤ u) (h3 : 3 * k < 2 * s) :
    (laterScalars (1 / k) (k / u) (wz k s u)).Ai = wA k s (u + 1) := by
  have hk0 : 0 < k := by linarith
  have hu : 0 < u := by linarith
  have hs : 0 < s := by linarith
  change k / u * ((wz k s u ^ 4 * (1 + 1 / k * (k / u)) + 2 - 1 / k -
    (k / u) ^ 2 * wz k s u ^ 4 * (1 - 1 / k)) / (2 + 1 / k * (k / u))) = _
  rw [wzw hk0 hs hu, wz4 hk0 hs hu]
  unfold wA
  have h1 : 2 * (u + 1) - 1 = 2 * u + 1 := by ring
  rw [h1]
  field_simp; ring

theorem g_phys {k s u : ℝ} (hk : 2 ≤ k) (hku : k ≤ u) (h3 : 3 * k < 2 * s) :
    1 / k * (k / u) * (k / u) * (laterScalars (1 / k) (k / u) (wz k s u)).g =
      (wA k s (u + 1) - wA k s u) / 2 + 1 / (2 * s) := by
  have hk0 : 0 < k := by linarith
  have hu : 0 < u := by linarith
  have hs : 0 < s := by linarith
  change 1 / k * (k / u) * (k / u) * (((3 - (1 / k * (k / u)) ^ 2 / 2) * wz k s u ^ 4 - 2 + 1 / k +
    (k / u) ^ 2 * wz k s u ^ 4 * (1 - 1 / k)) / (4 - (1 / k * (k / u)) ^ 2)) = _
  rw [wzw hk0 hs hu, wz4 hk0 hs hu, show 1 / k * (k / u) = 1 / u by field_simp]
  obtain ⟨p, rfl⟩ : ∃ p, u = (p + 1) / 2 := ⟨2 * u - 1, by ring⟩
  have hp : 0 < p := by linarith
  have hp2 : 0 < p + 1 := by linarith
  have hp3 : 0 < p + 2 := by linarith
  unfold wA
  rw [show 2 * ((p + 1) / 2 + 1) - 1 = p + 2 by ring, show 2 * ((p + 1) / 2) - 1 = p by ring,
    show (4 : ℝ) - (1 / ((p + 1) / 2)) ^ 2 = 4 * (p * (p + 2)) / (p + 1) ^ 2 by field_simp; ring]
  field_simp; ring

theorem v0_phys {k s u : ℝ} (hk : 2 ≤ k) (hku : k ≤ u) (h3 : 3 * k < 2 * s) :
    k / u * (laterScalars (1 / k) (k / u) (wz k s u)).v₀ =
      (wA k s (u + 1) + √(1 - (s - k - 1 / 2) ^ 2 / s ^ 2)) / 2 := by
  have hk0 : 0 < k := by linarith
  have hu : 0 < u := by linarith
  have hs : 0 < s := by linarith
  have hA := Ai_phys hk hku h3
  change k / u * ((wz k s u ^ 4 * (1 + 1 / k * (k / u)) + 2 - 1 / k -
    (k / u) ^ 2 * wz k s u ^ 4 * (1 - 1 / k)) / (2 + 1 / k * (k / u))) = _ at hA
  change k / u * (1 / 2 * ((wz k s u ^ 4 * (1 + 1 / k * (k / u)) + 2 - 1 / k -
    (k / u) ^ 2 * wz k s u ^ 4 * (1 - 1 / k)) / (2 + 1 / k * (k / u)) + wz k s u ^ 2 *
      √(2 + 1 / k - (1 + 1 / k / 2) ^ 2 * ((k / u) ^ 2 * wz k s u ^ 4)))) = _
  have e : √(1 - (s - k - 1 / 2) ^ 2 / s ^ 2) = k / u * wz k s u ^ 2 *
      √(2 + 1 / k - (1 + 1 / k / 2) ^ 2 * ((k / u) ^ 2 * wz k s u ^ 4)) := by
    have h0 : 0 ≤ k / u * wz k s u ^ 2 := by positivity
    rw [← Real.sqrt_sq h0, ← Real.sqrt_mul (sq_nonneg _),
      show (k / u * wz k s u ^ 2) ^ 2 = (k / u) ^ 2 * wz k s u ^ 4 by ring, wzw hk0 hs hu]
    congr 1; field_simp; ring
  rw [e, ← hA]; ring

theorem wA_pos {k s u : ℝ} (hk : 2 ≤ k) (hku : k ≤ u + 1) (h3 : 3 * k < 2 * s) (hsk : k ≤ s) :
    0 < wA k s (u + 1) := by
  unfold wA
  have : 0 < s := by linarith
  refine div_pos ?_ (mul_pos this (by linarith))
  have h1 : 0 ≤ (u + 1) * (u + 1 - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (by linarith : 0 ≤ k) (sub_nonneg.2 hsk)]

theorem inv_le_barrier {k s : ℝ} (hk : 2 ≤ k) (hs : 2 * k + 43 ≤ 2 * s) :
    1 / s ≤ √(1 - (s - k - 1 / 2) ^ 2 / s ^ 2) := by
  have hs0 : 0 < s := by linarith
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ k - 2) (by linarith : 0 ≤ 2 * s - 2 * k - 43)]

set_option maxHeartbeats 800000 in
-- one long bookkeeping proof with the scalars of (5.6)
/-- **(5.3), the local inequality**, for `1 ≤ i ≤ r + 1`. -/
theorem local_step (h2 : LaterStepsCheck) {k : ℕ} (hk : 2 ≤ k) {s u Z Zp D E z z' : ℝ}
    (hku : (k : ℝ) ≤ u) (hs : 2 * (k : ℝ) + 43 ≤ 2 * s) (h3 : 3 * (k : ℝ) < 2 * s)
    (hA1 : wA k s (u + 1) < 1) (hZ1 : Z ≤ 1) (hZ : √(1 - (s - k - 1 / 2) ^ 2 / s ^ 2) ≤ Z)
    (hZp : Z - 1 / s ≤ Zp) (hD : D ^ 2 = (1 + wA k s (u + 1)) * (1 + Z) / 4)
    (hE : E ^ 2 = (1 - wA k s (u + 1)) * (1 - Z) / 4) :
    wa k s (u + 1) ((wA k s (u + 1) + Z) / 2) / ((wA k s (u + 1) + Z) / 2) * (D * z' - E * z) ^ 2 +
        wH k s (u + 1) ((wA k s (u + 1) + Z) / 2) * z ^ 2 ≤
      wb k s (u + 1) ((wA k s (u + 1) + Z) / 2) / ((wA k s (u + 1) + Z) / 2) *
        (D * z - E * z') ^ 2 + wH k s u ((wA k s u + Zp) / 2) * z' ^ 2 := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hu : 0 < u := by linarith
  have hu1 : 0 < u + 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hr := range_phys hk2 hku h3
  have hg := hr.good
  have hw := wzw hk0 hs0 hu
  have hnw : 1 / (k : ℝ) * ((k / u) ^ 2 * wz k s u ^ 4) = 1 / s := by rw [hw]; field_simp
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := scalars_fields (l := wl k s) (q := wq k s) hnw rfl rfl rfl rfl
  have hAi := Ai_phys hk2 hku h3
  have hgg := g_phys hk2 hku h3
  have hv0 := v0_phys hk2 hku h3
  have hβ := wβ_eq (s := s) hk0 hu
  have hβ' := wβ_eq' (k := k) (s := s) hk0 (by linarith : 1 < u)
  have hYt := wY_eq hk0 hs0 hu
  have hYu := wY_pred hk0 hs0 hu
  have hXu := wX_pred hk0 hu
  have hq1 : 1 ≤ wq k s := by
    have := hr.q_bound; rw [hnw] at this
    have := hr.n0
    unfold wq; linarith
  have hl1 : 1 ≤ wl k s := by
    have := hr.l_bounds.1; rw [hnw] at this; exact this
  have chk : wz k s u ≤ 5 / 2 → _ := fun hz =>
    h2 k (k / u) (wz k s u) hk hr.x0 hr.x1 hr.z0 hz hr.w1 (by
      rw [hw, ← mul_div_assoc, div_le_iff₀ hs0]; field_simp; linarith)
  have hX0 : 0 < wX k (u + 1) := by
    unfold wX; have := Real.sqrt_pos.2 (div_pos hu1 hk0); positivity
  have hYu0 : 0 ≤ wY k s u := by
    unfold wY
    have := (q4 hk0).1; have := (q4 hs0).1
    have : 0 ≤ u - 1 := by linarith
    positivity
  have hρ : 0 < √(1 + 1 / (k : ℝ) * (k / u)) := Real.sqrt_pos.2 (by positivity)
  have hρ2 : √(1 + 1 / (k : ℝ) * (k / u)) ^ 2 = 1 + 1 / k * (k / u) := Real.sq_sqrt (by positivity)
  have hβ1 : wβ s (u + 1) < 1 := by
    unfold wβ
    rw [div_lt_one (by linarith)]
    have : 0 < 1 / (2 * s) := by positivity
    linarith
  have hβ1' : wβ s u < 1 := by
    unfold wβ
    rw [div_lt_one (by linarith)]
    have : 0 < 1 / (2 * s) := by positivity
    linarith
  -- `A(t-1) > 0` and `Z ≥ 1/s`
  have hAp : 0 < wA k s u := by
    have := wA_pos (k := k) (s := s) (u := u - 1) hk2 (by linarith) h3 (by linarith)
    rwa [sub_add_cancel] at this
  have hZs : 1 / s ≤ Z := (inv_le_barrier hk2 hs).trans hZ
  set A := wA k s (u + 1) with hAdef
  set V := (A + Z) / 2 with hVdef
  set c := laterScalars (1 / k) (k / u) (wz k s u) with hc
  set n : ℝ := 1 / k with hn
  set x : ℝ := k / u with hx
  set v := V / x with hv
  have x0 : 0 < x := hr.x0
  have n0 : 0 < n := hr.n0
  have hxv : x * v = V := by rw [hv]; field_simp
  have hv0' : c.v₀ ≤ v := by
    rw [hv, le_div_iff₀ x0, mul_comm, hv0]; linarith
  have hV1 : x * v < 1 := by rw [hxv]; linarith
  have hnd : c.n * c.d < v := hg.v0.trans_le hv0'
  have hv00 : 0 < v := hg.nd.trans hnd
  have hV0 : 0 < V := by rw [← hxv]; positivity
  change n * c.d < v at hnd
  rw [e1] at hnd
  have hVm0 : 0 ≤ x * v - n * x * x * c.g := by
    rw [hgg, hxv, hVdef]
    have : 1 / (2 * s) = 1 / s / 2 := by rw [mul_comm, div_div]
    linarith
  have h57 : 0 < c.δ₀.eval v →
      0 ≤ c.N.eval v + (c.Ai - c.x * v) ^ 2 / (1 - c.x * v) * c.M.eval v := by
    intro hδ
    rcases le_total (wz k s u) (5 / 2) with hz | hz
    · obtain ⟨c1, c2⟩ := chk hz
      exact hg.last_low c1 c2 hv0' hV1 hδ
    · exact hg.last_high hv0' hV1 hδ (hr.R_high hz hv0' hV1 hVm0)
  have hnxd : 1 - n * x * ((1 - 1 / s / 2) / (2 + n * x)) ≠ 0 := by rw [hβ]; linarith
  have hnxd' : 1 - n * x * ((1 - 1 / s / 2) / (2 - n * x)) ≠ 0 := by rw [hβ']; linarith
  have sT := scaled_T (X := wX k (u + 1)) (v := v) (l := wl k s) (q := wq k s)
    (C₀ := wz k s u / (3 / 20 * √(1 + n * x))) (h := 1 + n * x) n0.ne' x0.ne' hnxd
  have sU := scaled_U (X := wX k (u + 1)) (v := v) (l := wl k s) (q := wq k s)
    (C₀ := wz k s u / (3 / 20 * √(1 + n * x))) (h := 1 + n * x) n0.ne' x0.ne' hnxd
    (sub_pos.2 hnd).ne' hv00.ne'
  have sδ := scaled_δ (X := wX k (u + 1)) (v := v) (l := wl k s) (q := wq k s)
    (C₀ := wz k s u / (3 / 20 * √(1 + n * x))) (g := c.g) n0.ne' x0.ne' hnxd hnxd' hρ hρ2
  rw [← e3, ← e4, ← hYt, hβ, hxv] at sT
  rw [← e2, ← e4, mul_comm (wq k s), ← hYt, hβ, hxv, ← e1] at sU
  have eR := c.R_eval v
  have eδ := c.δ₀_eval v
  change c.R.eval v = wz k s u / (3 / 20 * √(1 + n * x)) * (v * (c.Q * (v - n) - 2) -
    (1 - n * x) * c.g * (1 + n * c.Q / 2 * (1 + 2 * x * v - n * x * x * c.g))) - c.G at eR
  rw [← e5, ← e6, ← eR, e6, ← e4, ← eδ, ← hYt, ← hYu, ← hXu, hβ, hβ', hxv] at sδ
  set T := c.F + (1 + V) * c.W * v / 2 with hT
  set U := c.J₀ / (v - n * c.d) + c.W * v / 2 with hU
  have fT : wH k s (u + 1) V - wa k s (u + 1) V = n * wX k (u + 1) * T := sT
  have fU : wb k s (u + 1) V - wH k s (u + 1) V = (1 - V) * (n * wX k (u + 1) * U) := by
    rw [← sU]; unfold wb wH; ring
  have fδ : wH k s (u + 1) V - wH k s u (V - n * x * x * c.g) =
      n * wX k (u + 1) * (x * c.δ₀.eval v) := sδ
  have hmono : wH k s u (V - n * x * x * c.g) ≤ wH k s u ((wA k s u + Zp) / 2) := by
    refine wH_mono hYu0 hq1 (by rw [← hxv]; exact hVm0) ?_
    rw [hgg]
    have : 1 / (2 * s) = 1 / s / 2 := by rw [mul_comm, div_div]
    linarith
  have hθ : 0 < n * wX k (u + 1) := mul_pos n0 hX0
  set θ := n * wX k (u + 1)
  have hW0 := hg.W0
  have hF0 := hg.F0
  have hJ0 := hg.J0
  have hend : 0 < v - n * c.d := by rw [e1]; linarith
  have hT0 : 0 < T := by rw [hT]; positivity
  have hU0 : 0 < U := by rw [hU]; positivity
  have hV1' : 0 < 1 - V := by rw [← hxv]; linarith
  have hE2 : E ^ 2 = ((1 - V) ^ 2 - (A - V) ^ 2) / 4 := by rw [hE, hVdef]; ring
  have hD2 : D ^ 2 = V + E ^ 2 := by rw [hD, hE, hVdef]; ring
  have hba : wb k s (u + 1) V - wa k s (u + 1) V = θ * (T + (1 - V) * U) := by linarith
  have hJ : (wb k s (u + 1) V - wa k s (u + 1) V) * D ^ 2 / V - (wH k s (u + 1) V - wa k s (u + 1) V) =
      θ * ((1 - V) * U + (T + (1 - V) * U) * E ^ 2 / V) := by
    rw [hba, fT, hD2]; field_simp; ring
  have hJ' : 0 < (1 - V) * U + (T + (1 - V) * U) * E ^ 2 / V := by
    have : 0 ≤ (T + (1 - V) * U) * E ^ 2 / V := by positivity
    have := mul_pos hV1' hU0
    linarith
  refine form_nonneg hV0.ne' hD2 (by rw [hJ]; exact mul_pos hθ hJ') ?_
  rw [hJ, fT, fU]
  have hdl : wH k s (u + 1) V - wH k s u ((wA k s u + Zp) / 2) ≤ θ * (x * c.δ₀.eval v) := by
    rw [← fδ]; linarith
  refine (mul_le_mul_of_nonneg_left hdl (mul_pos hθ hJ').le).trans ?_
  have core : ((1 - V) * U + (T + (1 - V) * U) * E ^ 2 / V) * (x * c.δ₀.eval v) ≤ T * ((1 - V) * U) := by
    rcases le_or_gt (c.δ₀.eval v) 0 with hδ | hδ
    · have h1 : x * c.δ₀.eval v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos x0.le hδ
      have h2 := mul_nonpos_of_nonneg_of_nonpos hJ'.le h1
      have h3 : 0 ≤ T * ((1 - V) * U) := by positivity
      linarith
    · have h := h57 hδ
      have eDR : c.R.eval v = c.W * v ^ 2 - c.δ₀.eval v := by rw [eδ]; ring
      rw [c.N_eval, c.M_eval, c.D_eval, c.I_eval, eDR, hAi] at h
      have := det_core (x := x) (v := v) (e := v - n * c.d) (F := c.F) (J := c.J₀) (W := c.W)
        (δ := c.δ₀.eval v) (A := A) x0 hend hV1 hv00 h
      rw [hxv] at this
      rw [hE2]; exact this
  have := mul_le_mul_of_nonneg_left core (mul_pos hθ hθ).le
  linarith

end SharpSlope

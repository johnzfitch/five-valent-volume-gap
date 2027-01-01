/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 3: the power series that solve the ordinary equation
`z (1 + z) y'' + (2 + 5z/2) y' + (1/2 - a - D z - H z²) y = 0`: at `z = 0`, with the logarithm, at `z = -1`, and at a point of the positive ray.
-/
import PhaseRule.ConnectionPower

namespace LevelCrossing.Ser

open PhaseRule.Connection Complex

/-- The coefficients of `x · ∑ a_n x^n`; `r` is the value with the index `-1`. -/
def sh (r : ℂ) (a : ℕ → ℂ) : ℕ → ℂ
  | 0 => r
  | n + 1 => a n

theorem conv_sh {a : ℕ → ℂ} {R : ℝ} (h : Conv a R) (r : ℂ) : Conv (sh r a) R := fun x h0 hx => by
  obtain ⟨B, hB⟩ := h x h0 hx
  refine ⟨max ‖r‖ (B * x), fun n => ?_⟩
  cases n with
  | zero => simp [sh]
  | succ n =>
    refine le_max_of_le_right ?_
    have := mul_le_mul_of_nonneg_right (hB n) h0
    rwa [mul_assoc, ← pow_succ] at this

theorem conv_of_geo {a : ℕ → ℂ} {K q : ℝ} (hq : 0 < q) (h : ∀ n, ‖a n‖ ≤ K * q ^ n) : Conv a q⁻¹ := fun x h0 hx => by
  refine ⟨K, fun n => ?_⟩
  have hK : 0 ≤ K := by simpa using (norm_nonneg _).trans (h 0)
  have h1 : (q * x) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by
    have := mul_le_mul_of_nonneg_left hx.le hq.le; rwa [mul_inv_cancel₀ hq.ne'] at this)
  calc _ ≤ K * q ^ n * x ^ n := mul_le_mul_of_nonneg_right (h n) (pow_nonneg h0 n)
    _ = K * (q * x) ^ n := by rw [mul_pow, mul_assoc]
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left h1 hK
    _ = K := mul_one K

/-- The coefficient of `x^n` of `(p₀ + p₁x + p₂x²) y'' + (r₀ + r₁x) y' + (s₀ + s₁x + s₂x²) y`. -/
def oco (p0 p1 p2 r0 r1 s0 s1 s2 : ℂ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  p0 * ((n + 1) * (n + 2) * b (n + 2)) + (p1 * n + r0) * ((n + 1) * b (n + 1)) + (p2 * (n * (n - 1)) + r1 * n + s0) * b n + s1 * sh 0 b n +
    s2 * sh 0 (sh 0 b) n

theorem hasSum_ode {b : ℕ → ℂ} {R : ℝ} (h : Conv b R) (p0 p1 p2 r0 r1 s0 s1 s2 : ℂ) {x : ℂ} (hx : ‖x‖ < R) :
    HasSum (fun n => oco p0 p1 p2 r0 r1 s0 s1 s2 b n * x ^ n)
      ((p0 + p1 * x + p2 * x ^ 2) * psum (dco (dco b)) x + (r0 + r1 * x) * psum (dco b) x + (s0 + s1 * x + s2 * x ^ 2) * psum b x) := by
  have shs : ∀ {f : ℕ → ℂ} {l : ℂ}, HasSum (fun n => f n * x ^ n) l → HasSum (fun n => sh 0 f n * x ^ n) (x * l) := fun hf =>
    hasSum_shift hf rfl fun _ => rfl
  have h0 := h.hasSum hx
  have h1 := h.dco.hasSum hx
  have h2 := h.dco.dco.hasSum hx
  have key := (((h2.mul_left p0).add ((shs h2).mul_left p1)).add ((shs (shs h2)).mul_left p2)).add
    (((h1.mul_left r0).add ((shs h1).mul_left r1)).add (((h0.mul_left s0).add ((shs h0).mul_left s1)).add ((shs (shs h0)).mul_left s2)))
  have e1 : ∀ n : ℕ, sh 0 (dco b) n = n * b n := fun n => by cases n <;> simp [sh, dco]
  have e2 : ∀ n : ℕ, sh 0 (dco (dco b)) n = n * ((n + 1) * b (n + 1)) := fun n => by cases n <;> simp [sh, dco]
  have e3 : ∀ n : ℕ, sh 0 (sh 0 (dco (dco b))) n = n * (n - 1) * b n := fun n => by
    rcases n with _ | _ | n
    · simp [sh]
    · simp [sh]
    · simp only [sh, dco]; push_cast; ring
  convert key using 1
  · funext n
    rw [e1, e2, e3, oco]
    simp only [dco]
    push_cast
    ring
  · ring

theorem hasSum_congr' {f g : ℕ → ℂ} {l : ℂ} (h : HasSum f l) (e : ∀ n, f n = g n) : HasSum g l := (funext e : f = g) ▸ h

/-! ### The four series -/

/-- the states of the regular series at `z = 0` -/
noncomputable def us (a D H : ℂ) : ℕ → ℂ × ℂ × ℂ
  | 0 => (1, 0, 0)
  | n + 1 => (((a - (n + 1) * (n + 1 / 2)) * (us a D H n).1 + D * (us a D H n).2.1 + H * (us a D H n).2.2) / ((n + 1) * (n + 2)),
      (us a D H n).1, (us a D H n).2.1)
noncomputable def uc (a D H : ℂ) (n : ℕ) : ℂ := (us a D H n).1

/-- the states of the series next to the logarithm -/
noncomputable def vs (a D H : ℂ) : ℕ → ℂ × ℂ × ℂ
  | 0 => (0, -1, 0)
  | n + 1 => (((a - (n + 1) * (n + 1 / 2)) * (vs a D H n).1 + D * (vs a D H n).2.1 + H * (vs a D H n).2.2 +
      a * ((2 * n + 3) * uc a D H (n + 1) + (2 * n + 3 / 2) * uc a D H n)) / ((n + 1) * (n + 2)), (vs a D H n).1, (vs a D H n).2.1)
noncomputable def vc (a D H : ℂ) (n : ℕ) : ℂ := (vs a D H n).1

/-- the states of the series at `z = -1` with the exponent `e / 2`, `e = 0, 1` -/
noncomputable def ws (e a D H : ℂ) : ℕ → ℂ × ℂ × ℂ
  | 0 => (1, 0, 0)
  | n + 1 => ((((n + 1) * (n + 1 / 2 + e) - a + D - H) * (ws e a D H n).1 - (D - 2 * H) * (ws e a D H n).2.1 - H * (ws e a D H n).2.2) /
      ((n + 1) * (n + 1 / 2 + e)), (ws e a D H n).1, (ws e a D H n).2.1)
noncomputable def wc (e a D H : ℂ) (n : ℕ) : ℂ := (ws e a D H n).1

/-- the states `b_{n+1}, b_n, b_{n-1}, b_{n-2}` of the Taylor series at a point of the ray, in the relative variable -/
noncomputable def ts (t q0 q1 q2 y0 y1 : ℂ) : ℕ → ℂ × ℂ × ℂ × ℂ
  | 0 => (y1, y0, 0, 0)
  | n + 1 => let p := ts t q0 q1 q2 y0 y1 n
      (-((n + 1) * ((1 + t) * n + 2 + t / 2) * p.1 + (t * n * (n + 3 / 2) + q0) * p.2.1 + q1 * p.2.2.1 + q2 * p.2.2.2) / ((n + 1) * (n + 2)),
        p.1, p.2.1, p.2.2.1)
noncomputable def tc (t q0 q1 q2 y0 y1 : ℂ) (n : ℕ) : ℂ := (ts t q0 q1 q2 y0 y1 n).2.1

variable (e a D H t q0 q1 q2 y0 y1 : ℂ)

theorem us_eq (n : ℕ) : us a D H n = (uc a D H n, sh 0 (uc a D H) n, sh 0 (sh 0 (uc a D H)) n) := by
  rcases n with _ | _ | n <;> rfl
theorem vs_eq (n : ℕ) : vs a D H n = (vc a D H n, sh (-1) (vc a D H) n, sh 0 (sh (-1) (vc a D H)) n) := by
  rcases n with _ | _ | n <;> rfl
theorem ws_eq (n : ℕ) : ws e a D H n = (wc e a D H n, sh 0 (wc e a D H) n, sh 0 (sh 0 (wc e a D H)) n) := by
  rcases n with _ | _ | n <;> rfl
theorem ts_eq (n : ℕ) : ts t q0 q1 q2 y0 y1 n = (tc t q0 q1 q2 y0 y1 (n + 1), tc t q0 q1 q2 y0 y1 n, sh 0 (tc t q0 q1 q2 y0 y1) n,
    sh 0 (sh 0 (tc t q0 q1 q2 y0 y1)) n) := by
  rcases n with _ | _ | n <;> rfl

theorem n1_ne (n : ℕ) : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
theorem n2_ne (n : ℕ) : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)

theorem uc_rec (n : ℕ) : ((n : ℂ) + 1) * (n + 2) * uc a D H (n + 1) =
    (a - (n + 1) * (n + 1 / 2)) * uc a D H n + D * sh 0 (uc a D H) n + H * sh 0 (sh 0 (uc a D H)) n := by
  have h : uc a D H (n + 1) = ((a - (n + 1) * (n + 1 / 2)) * (us a D H n).1 + D * (us a D H n).2.1 + H * (us a D H n).2.2) /
    ((n + 1) * (n + 2)) := rfl
  rw [h, us_eq, mul_div_cancel₀ _ (mul_ne_zero (n1_ne n) (n2_ne n))]

theorem vc_rec (n : ℕ) : ((n : ℂ) + 1) * (n + 2) * vc a D H (n + 1) =
    (a - (n + 1) * (n + 1 / 2)) * vc a D H n + D * sh (-1) (vc a D H) n + H * sh 0 (sh (-1) (vc a D H)) n +
      a * ((2 * n + 3) * uc a D H (n + 1) + (2 * n + 3 / 2) * uc a D H n) := by
  have h : vc a D H (n + 1) = ((a - (n + 1) * (n + 1 / 2)) * (vs a D H n).1 + D * (vs a D H n).2.1 + H * (vs a D H n).2.2 +
      a * ((2 * n + 3) * uc a D H (n + 1) + (2 * n + 3 / 2) * uc a D H n)) / ((n + 1) * (n + 2)) := rfl
  rw [h, vs_eq, mul_div_cancel₀ _ (mul_ne_zero (n1_ne n) (n2_ne n))]

theorem ne_half {e : ℂ} (he : e = 0 ∨ e = 1) (n : ℕ) : (n : ℂ) + 1 / 2 + e ≠ 0 := by
  have : (n : ℂ) + 1 / 2 + e = ((n + 1 / 2 + e.re : ℝ) : ℂ) := by rcases he with rfl | rfl <;> push_cast <;> simp
  rw [this, Complex.ofReal_ne_zero]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases he with rfl | rfl <;> simp <;> positivity

theorem wc_rec {e : ℂ} (he : e = 0 ∨ e = 1) (n : ℕ) : ((n : ℂ) + 1) * (n + 1 / 2 + e) * wc e a D H (n + 1) =
    ((n + 1) * (n + 1 / 2 + e) - a + D - H) * wc e a D H n - (D - 2 * H) * sh 0 (wc e a D H) n - H * sh 0 (sh 0 (wc e a D H)) n := by
  have h : wc e a D H (n + 1) = (((n + 1) * (n + 1 / 2 + e) - a + D - H) * (ws e a D H n).1 - (D - 2 * H) * (ws e a D H n).2.1 -
    H * (ws e a D H n).2.2) / ((n + 1) * (n + 1 / 2 + e)) := rfl
  rw [h, ws_eq, mul_div_cancel₀ _ (mul_ne_zero (n1_ne n) (ne_half he n))]

theorem tc_rec (n : ℕ) : ((n : ℂ) + 1) * (n + 2) * tc t q0 q1 q2 y0 y1 (n + 2) =
    -((n + 1) * ((1 + t) * n + 2 + t / 2) * tc t q0 q1 q2 y0 y1 (n + 1) + (t * n * (n + 3 / 2) + q0) * tc t q0 q1 q2 y0 y1 n +
      q1 * sh 0 (tc t q0 q1 q2 y0 y1) n + q2 * sh 0 (sh 0 (tc t q0 q1 q2 y0 y1)) n) := by
  have h : tc t q0 q1 q2 y0 y1 (n + 2) = (ts t q0 q1 q2 y0 y1 (n + 1)).1 := rfl
  rw [h, ts, ts_eq]
  simp only
  rw [mul_div_cancel₀ _ (mul_ne_zero (n1_ne n) (n2_ne n))]

/-! ### The equations -/

theorem uc_ode {R : ℝ} (h : Conv (uc a D H) R) {z : ℂ} (hz : ‖z‖ < R) :
    z * (1 + z) * psum (dco (dco (uc a D H))) z + (2 + 5 / 2 * z) * psum (dco (uc a D H)) z +
      (1 / 2 - a - D * z - H * z ^ 2) * psum (uc a D H) z = 0 := by
  have h1 := hasSum_ode h 0 1 1 2 (5 / 2) (1 / 2 - a) (-D) (-H) hz
  have h2 : ∀ n, oco 0 1 1 2 (5 / 2) (1 / 2 - a) (-D) (-H) (uc a D H) n = 0 := fun n => by
    rw [oco]; linear_combination uc_rec a D H n
  simp only [h2, zero_mul] at h1
  linear_combination h1.unique hasSum_zero

theorem wc_ode {e : ℂ} (he : e = 0 ∨ e = 1) {R : ℝ} (h : Conv (wc e a D H) R) {x : ℂ} (hx : ‖x‖ < R) :
    (x ^ 2 - x) * psum (dco (dco (wc e a D H))) x + ((5 / 2 + e) * x - (1 / 2 + e)) * psum (dco (wc e a D H)) x +
      (1 / 2 + e - a + D - H - (D - 2 * H) * x - H * x ^ 2) * psum (wc e a D H) x = 0 := by
  have h1 := hasSum_ode h 0 (-1) 1 (-(1 / 2 + e)) (5 / 2 + e) (1 / 2 + e - a + D - H) (-(D - 2 * H)) (-H) hx
  have h2 : ∀ n, oco 0 (-1) 1 (-(1 / 2 + e)) (5 / 2 + e) (1 / 2 + e - a + D - H) (-(D - 2 * H)) (-H) (wc e a D H) n = 0 := fun n => by
    rw [oco]; linear_combination -wc_rec a D H he n
  simp only [h2, zero_mul] at h1
  linear_combination h1.unique hasSum_zero

theorem tc_ode {R : ℝ} (h : Conv (tc t q0 q1 q2 y0 y1) R) {x : ℂ} (hx : ‖x‖ < R) :
    (1 + x) * (1 + t * x) * psum (dco (dco (tc t q0 q1 q2 y0 y1))) x + (2 + t / 2 + 5 / 2 * t * x) * psum (dco (tc t q0 q1 q2 y0 y1)) x +
      (q0 + q1 * x + q2 * x ^ 2) * psum (tc t q0 q1 q2 y0 y1) x = 0 := by
  have h1 := hasSum_ode h 1 (1 + t) t (2 + t / 2) (5 / 2 * t) q0 q1 q2 hx
  have h2 : ∀ n, oco 1 (1 + t) t (2 + t / 2) (5 / 2 * t) q0 q1 q2 (tc t q0 q1 q2 y0 y1) n = 0 := fun n => by
    rw [oco]; linear_combination tc_rec t q0 q1 q2 y0 y1 n
  simp only [h2, zero_mul] at h1
  linear_combination h1.unique hasSum_zero

/-- The equation for the series next to the logarithm, multiplied by `z`. -/
theorem vc_ode {R : ℝ} (h : Conv (vc a D H) R) (h' : Conv (uc a D H) R) {z : ℂ} (hz : ‖z‖ < R) :
    z * (z * (1 + z) * psum (dco (dco (vc a D H))) z + (2 + 5 / 2 * z) * psum (dco (vc a D H)) z +
      (1 / 2 - a - D * z - H * z ^ 2) * psum (vc a D H) z) =
    a * psum (uc a D H) z + 3 / 2 * a * z * psum (uc a D H) z + 2 * a * z * (1 + z) * psum (dco (uc a D H)) z - a - D * z - H * z ^ 2 := by
  have h1 := hasSum_ode h 0 1 1 2 (5 / 2) (1 / 2 - a) (-D) (-H) hz
  have h2 := hasSum_ode h' 0 0 0 (2 * a) (2 * a) (3 / 2 * a) 0 0 hz
  have h3 : HasSum (fun n : ℕ => (if n = 0 then a else 0) * z ^ n) a := by
    simpa using hasSum_single (f := fun n : ℕ => (if n = 0 then a else 0) * z ^ n) 0 fun n hn => by simp [hn]
  have h4a : HasSum (fun n : ℕ => (if n = 0 then D else 0) * z ^ n) D := by
    simpa using hasSum_single (f := fun n : ℕ => (if n = 0 then D else 0) * z ^ n) 0 fun n hn => by simp [hn]
  have h4b : HasSum (fun n : ℕ => (if n = 1 then H else 0) * z ^ n) (H * z) := by
    simpa using hasSum_single (f := fun n : ℕ => (if n = 1 then H else 0) * z ^ n) 1 fun n hn => by simp [hn]
  have h7 := h1.sub (h2.sub (h4a.add h4b))
  have h6 : ∀ n : ℕ, oco 0 1 1 2 (5 / 2) (1 / 2 - a) (-D) (-H) (vc a D H) n * z ^ n -
      (oco 0 0 0 (2 * a) (2 * a) (3 / 2 * a) 0 0 (uc a D H) n * z ^ n - ((if n = 0 then D else 0) * z ^ n + (if n = 1 then H else 0) * z ^ n)) =
        a * uc a D H (n + 1) * z ^ n := fun n => by
    have hr := vc_rec a D H n
    have e1 : D * sh (-1) (vc a D H) n + H * sh 0 (sh (-1) (vc a D H)) n = D * sh 0 (vc a D H) n + H * sh 0 (sh 0 (vc a D H)) n -
        (if n = 0 then D else 0) - (if n = 1 then H else 0) := by
      rcases n with _ | _ | n <;> simp [sh, sub_eq_add_neg]
    rw [oco, oco]
    linear_combination (z ^ n) * hr + z ^ n * e1
  have h8 := hasSum_shift (hasSum_congr' h7 h6) (b' := fun n => if n = 0 then 0 else a * uc a D H n) rfl fun n => rfl
  have h9 := ((h'.hasSum hz).mul_left a).sub h3
  have h10 : ∀ n : ℕ, a * (uc a D H n * z ^ n) - (if n = 0 then a else 0) * z ^ n = (if n = 0 then 0 else a * uc a D H n) * z ^ n := fun n => by
    rcases n with _ | n
    · simp [uc, us]
    · simp [mul_assoc]
  have h11 := h8.unique (hasSum_congr' h9 h10)
  linear_combination h11

end LevelCrossing.Ser

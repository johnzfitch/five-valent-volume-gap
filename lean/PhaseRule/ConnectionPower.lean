/-
Tools for `connection`: power series whose coefficients satisfy a recursion, their derivatives, and the equations of Gauss and of Kummer.
-/
import PhaseRule.Series

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- The sum of a power series. -/
noncomputable def psum (a : ℕ → ℂ) (u : ℂ) : ℂ := ∑' n, a n * u ^ n

/-- The coefficients of the derivative. -/
def dco (a : ℕ → ℂ) (n : ℕ) : ℂ := (n + 1) * a (n + 1)

/-- The series converges for `|u| < R`: `a_n r^n` is bounded for every `r < R`. -/
def Conv (a : ℕ → ℂ) (R : ℝ) : Prop := ∀ r : ℝ, 0 ≤ r → r < R → ∃ B : ℝ, ∀ n, ‖a n‖ * r ^ n ≤ B

/-- A summable majorant for the derivative. -/
theorem Conv.deriv_bound {a : ℕ → ℂ} {R : ℝ} (h : Conv a R) {r : ℝ} (h0 : 0 ≤ r) (hr : r < R) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ n, ‖dco a n‖ * r ^ n ≤ v n := by
  obtain ⟨t, ht1, ht2⟩ := exists_between hr
  have ht : 0 < t := h0.trans_lt ht1
  obtain ⟨B, hB⟩ := h t ht.le ht2
  have hx : ‖r / t‖ < 1 := by rw [Real.norm_of_nonneg (by positivity), div_lt_one ht]; exact ht1
  have hs : Summable fun n : ℕ => ((n : ℝ) + 1) * (r / t) ^ n := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hx
    have h2 := summable_geometric_of_norm_lt_one hx
    refine (h1.add h2).congr fun n => ?_
    rw [pow_one]; ring
  refine ⟨fun n => B / t * (((n : ℝ) + 1) * (r / t) ^ n), hs.mul_left _, fun n => ?_⟩
  have h3 := hB (n + 1)
  have h4 : ‖a (n + 1)‖ ≤ B / t ^ (n + 1) := by rwa [le_div_iff₀ (by positivity)]
  have h5 : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_of_nonneg (by positivity)]
  rw [dco, norm_mul, h5]
  calc ((n : ℝ) + 1) * ‖a (n + 1)‖ * r ^ n ≤ ((n : ℝ) + 1) * (B / t ^ (n + 1)) * r ^ n := by gcongr
    _ = B / t * (((n : ℝ) + 1) * (r / t) ^ n) := by rw [div_pow, pow_succ]; field_simp

theorem Conv.dco {a : ℕ → ℂ} {R : ℝ} (h : Conv a R) : Conv (dco a) R := fun r h0 hr => by
  obtain ⟨v, hv, hb⟩ := h.deriv_bound h0 hr
  obtain ⟨B, hB⟩ := hv.tendsto_atTop_zero.bddAbove_range
  exact ⟨B, fun n => (hb n).trans (hB ⟨n, rfl⟩)⟩

theorem Conv.summable {a : ℕ → ℂ} {R : ℝ} (h : Conv a R) {u : ℂ} (hu : ‖u‖ < R) : Summable fun n => a n * u ^ n := by
  obtain ⟨t, ht1, ht2⟩ := exists_between hu
  have ht : 0 < t := (norm_nonneg u).trans_lt ht1
  obtain ⟨B, hB⟩ := h t ht.le ht2
  have hx : ‖‖u‖ / t‖ < 1 := by rw [Real.norm_of_nonneg (by positivity), div_lt_one ht]; exact ht1
  refine Summable.of_norm_bounded ((summable_geometric_of_norm_lt_one hx).mul_left B) fun n => ?_
  have h4 : ‖a n‖ ≤ B / t ^ n := by rw [le_div_iff₀ (by positivity)]; exact hB n
  rw [norm_mul, norm_pow, div_pow]
  calc ‖a n‖ * ‖u‖ ^ n ≤ B / t ^ n * ‖u‖ ^ n := by gcongr
    _ = _ := by ring

theorem Conv.hasSum {a : ℕ → ℂ} {R : ℝ} (h : Conv a R) {u : ℂ} (hu : ‖u‖ < R) : HasSum (fun n => a n * u ^ n) (psum a u) := (h.summable hu).hasSum

theorem Conv.hasDerivAt {a : ℕ → ℂ} {R : ℝ} (h : Conv a R) {u : ℂ} (hu : ‖u‖ < R) : HasDerivAt (psum a) (psum (Connection.dco a) u) u := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hu
  have hr0 : 0 < r := (norm_nonneg u).trans_lt hr1
  obtain ⟨v, hv, hb⟩ := h.deriv_bound hr0.le hr2
  have key : HasDerivAt (fun z => ∑' n, a (n + 1) * z ^ (n + 1)) (∑' n, Connection.dco a n * u ^ n) u := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun n z => a (n + 1) * z ^ (n + 1)) (g' := fun n z => Connection.dco a n * z ^ n) hv (Metric.isOpen_ball (x := (0 : ℂ)) (ε := r))
      (convex_ball _ _).isPreconnected (fun n y _ => ?_) (fun n y hy => ?_) (y₀ := 0) (Metric.mem_ball_self hr0) ?_ (by simpa using hr1)
    · refine ((hasDerivAt_pow (n + 1) y).const_mul (a (n + 1))).congr_deriv ?_
      rw [Connection.dco]; push_cast; ring
    · have hy' : ‖y‖ < r := by simpa using hy
      rw [norm_mul, norm_pow]
      exact le_trans (by gcongr) (hb n)
    · simpa using summable_zero
  have e : ∀ z : ℂ, ‖z‖ < R → psum a z = a 0 + ∑' n, a (n + 1) * z ^ (n + 1) := fun z hz => by
    unfold psum
    rw [(h.summable hz).tsum_eq_zero_add]; simp
  refine (key.const_add (a 0)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hu] with z hz using e z hz

theorem psum_zero (a : ℕ → ℂ) : psum a 0 = a 0 := by
  unfold psum
  rw [tsum_eq_single 0 (fun n hn => by rw [zero_pow hn, mul_zero])]; simp

/-- Multiplication by `u`. -/
theorem hasSum_shift {b b' : ℕ → ℂ} {u l : ℂ} (h : HasSum (fun n => b n * u ^ n) l) (h0 : b' 0 = 0) (h1 : ∀ n, b' (n + 1) = b n) :
    HasSum (fun n => b' n * u ^ n) (u * l) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, h0, zero_mul, sub_zero, h1]
  refine (h.mul_left u).congr_fun fun n => ?_
  ring

/-- Gauss' equation. -/
theorem gauss_ode {a : ℕ → ℂ} {A B C : ℂ} {R : ℝ} (h : Conv a R) (hrec : ∀ n : ℕ, (C + n) * (n + 1) * a (n + 1) = (A + n) * (B + n) * a n) {u : ℂ} (hu : ‖u‖ < R) :
    u * (1 - u) * psum (dco (dco a)) u + (C - (A + B + 1) * u) * psum (dco a) u - A * B * psum a u = 0 := by
  have s0 := h.hasSum hu
  have s1 := h.dco.hasSum hu
  have s2 := h.dco.dco.hasSum hu
  have t1 := hasSum_shift (b' := fun n => (n : ℂ) * a n) s1 (by simp) (fun n => by rw [dco]; push_cast; ring)
  have t2 := hasSum_shift (b' := fun n => (n : ℂ) * dco a n) s2 (by simp) (fun n => by simp only [dco]; push_cast; ring)
  have t3 := hasSum_shift (b' := fun n => (n : ℂ) * (n - 1) * a n) t2 (by simp) (fun n => by rw [dco]; push_cast; ring)
  have key := (((t2.sub t3).add (s1.mul_left C)).sub (t1.mul_left (A + B + 1))).sub (s0.mul_left (A * B))
  have hz : (fun n : ℕ => (n : ℂ) * dco a n * u ^ n - (n : ℂ) * (n - 1) * a n * u ^ n + C * (dco a n * u ^ n) - (A + B + 1) * ((n : ℂ) * a n * u ^ n) - A * B * (a n * u ^ n)) =
      fun _ => 0 := by
    funext n
    rw [dco]
    linear_combination u ^ n * hrec n
  rw [hz] at key
  have := key.unique hasSum_zero
  linear_combination this

/-- Kummer's equation. -/
theorem kummer_ode {a : ℕ → ℂ} {A C : ℂ} {R : ℝ} (h : Conv a R) (hrec : ∀ n : ℕ, (C + n) * (n + 1) * a (n + 1) = (A + n) * a n) {v : ℂ} (hv : ‖v‖ < R) :
    v * psum (dco (dco a)) v + (C - v) * psum (dco a) v - A * psum a v = 0 := by
  have s0 := h.hasSum hv
  have s1 := h.dco.hasSum hv
  have s2 := h.dco.dco.hasSum hv
  have t1 := hasSum_shift (b' := fun n => (n : ℂ) * a n) s1 (by simp) (fun n => by rw [dco]; push_cast; ring)
  have t2 := hasSum_shift (b' := fun n => (n : ℂ) * dco a n) s2 (by simp) (fun n => by simp only [dco]; push_cast; ring)
  have key := ((t2.add (s1.mul_left C)).sub t1).sub (s0.mul_left A)
  have hz : (fun n : ℕ => (n : ℂ) * dco a n * v ^ n + C * (dco a n * v ^ n) - (n : ℂ) * a n * v ^ n - A * (a n * v ^ n)) = fun _ => 0 := by
    funext n
    rw [dco]
    linear_combination v ^ n * hrec n
  rw [hz] at key
  have := key.unique hasSum_zero
  linear_combination this

/-- Convergence from the quotients of the coefficients. -/
theorem conv_of_ratio {a t : ℕ → ℂ} {l : ℂ} {R : ℝ} (h : ∀ n, a (n + 1) = t n * a n) (ht : Tendsto t atTop (𝓝 l)) (hl : ‖l‖ * R ≤ 1) (hR : ‖l‖ = 0 ∨ 0 < ‖l‖) : Conv a R := by
  intro r h0 hr
  have h1 : ‖l‖ * r < 1 := by
    rcases hR with h2 | h2
    · rw [h2, zero_mul]; exact one_pos
    · exact (mul_lt_mul_of_pos_left hr h2).trans_le hl
  have h2 : ∀ᶠ n in atTop, ‖t n‖ * r < 1 := (ht.norm.mul_const r).eventually_lt_const h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 h2
  have h3 : ∀ n, N ≤ n → ‖a n‖ * r ^ n ≤ ‖a N‖ * r ^ N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      refine le_trans ?_ ih
      rw [h n, norm_mul, pow_succ]
      have := (hN n hn).le
      have h4 : 0 ≤ ‖a n‖ * r ^ n := by positivity
      nlinarith
  refine ⟨∑ n ∈ Finset.range (N + 1), ‖a n‖ * r ^ n, fun n => ?_⟩
  have hs : ∀ k, k ≤ N → ‖a k‖ * r ^ k ≤ ∑ n ∈ Finset.range (N + 1), ‖a n‖ * r ^ n := fun k hk =>
    Finset.single_le_sum (f := fun n => ‖a n‖ * r ^ n) (fun i _ => by positivity) (Finset.mem_range.2 (by omega))
  rcases le_total n N with hn | hn
  · exact hs n hn
  · exact (h3 n hn).trans (hs N le_rfl)

/-- A bound for the coefficients when finitely many quotients are large. -/
theorem coeff_bound {a t : ℕ → ℂ} {k w : ℕ → ℝ} {y : ℝ} {J : ℕ} (hy : 1 ≤ y) (h0 : ‖a 0‖ ≤ w 0) (hw : ∀ n, 0 ≤ w n) (hw1 : ∀ n, w (n + 1) = k n * w n)
    (h : ∀ n, a (n + 1) = t n * a n) (ht : ∀ n, ‖t n‖ ≤ k n * (if n < J then y else 1)) (n : ℕ) : ‖a n‖ ≤ w n * y ^ J := by
  have key : ∀ n, ‖a n‖ ≤ w n * y ^ min n J := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [h n, norm_mul, hw1]
      have h1 := mul_le_mul (ht n) ih (norm_nonneg _) ((norm_nonneg _).trans (ht n))
      refine h1.trans (le_of_eq ?_)
      split_ifs with hn
      · rw [min_eq_left hn.le, min_eq_left (Nat.succ_le_iff.2 hn), pow_succ]; ring
      · rw [min_eq_right (by omega : J ≤ n), min_eq_right (by omega : J ≤ n + 1)]; ring
  refine (key n).trans ?_
  have := hw n
  gcongr
  · exact min_le_right _ _

/-- The quotient `(j + 1) / |1 + z + j|`. -/
theorem quot_bound {z : ℂ} {Z : ℝ} (hz : ‖z‖ ≤ Z) (him : z.im ≠ 0) (h1 : |z.im| ≤ 1) {J : ℕ} (hJ : 2 * Z ≤ J) (j : ℕ) :
    ((j : ℝ) + 1) / ‖1 + z + j‖ ≤ 2 * ((J : ℝ) + 1) * (if j < J then |z.im|⁻¹ else 1) := by
  have hy : 0 < |z.im| := abs_pos.2 him
  have hn : |z.im| ≤ ‖1 + z + j‖ := by
    have := abs_im_le_norm (1 + z + j)
    simpa using this
  have hp : 0 < ‖1 + z + j‖ := hy.trans_le hn
  have hJ0 : (0 : ℝ) ≤ J := J.cast_nonneg
  split_ifs with hj
  · have hj' : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
    calc ((j : ℝ) + 1) / ‖1 + z + j‖ ≤ (J : ℝ) / |z.im| := by gcongr
      _ = J * |z.im|⁻¹ := div_eq_mul_inv _ _
      _ ≤ _ := by gcongr; linarith
  · have hj' : (J : ℝ) ≤ j := by exact_mod_cast not_lt.1 hj
    have h3 : ((j : ℝ) + 1) - ‖z‖ ≤ ‖1 + z + j‖ := by
      have h4 := norm_sub_norm_le ((j : ℂ) + 1) (-z)
      rw [norm_neg, show (j : ℂ) + 1 - -z = 1 + z + j by ring, show (j : ℂ) + 1 = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_of_nonneg (by positivity)] at h4
      exact h4
    rw [mul_one, div_le_iff₀ hp]
    nlinarith

end PhaseRule.Connection

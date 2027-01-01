/-
The equation `f'' = q f` with holomorphic `q` on a convex open set: the solution as a series of iterated primitives.
The equation is written as the system `f' = g`, `g' = q f`.
-/
import Mathlib

namespace PhaseRule.OdeAux

open Complex Set Metric

/-- A holomorphic function on a convex open set has a primitive that vanishes at a given point. -/
theorem exists_primitive {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ω) (w₀ : ℂ) :
    ∃ H : ℂ → ℂ, H w₀ = 0 ∧ ∀ w ∈ Ω, HasDerivAt H (h w) w := by
  obtain ⟨g, hg⟩ := hc.exists_forall_hasDerivWithinAt hh
  exact ⟨fun w => g w - g w₀, by simp, fun w hw => ((hg w hw).hasDerivAt (hΩ.mem_nhds hw)).sub_const _⟩

/-- Integration of a power bound along a segment. -/
theorem primitive_bound {K : Set ℂ} {w₀ : ℂ} (hK : StarConvex ℝ w₀ K) {h H : ℂ → ℂ} (hH : ∀ w ∈ K, HasDerivAt H (h w) w)
    (hH0 : H w₀ = 0) {c : ℝ} {n : ℕ} (hb : ∀ w ∈ K, ‖h w‖ ≤ c * ‖w - w₀‖ ^ n) {w : ℂ} (hw : w ∈ K) :
    ‖H w‖ ≤ c * ‖w - w₀‖ ^ (n + 1) / (n + 1) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, w₀ + t * (w - w₀) ∈ K := by
    intro t ht
    have := hK.add_smul_sub_mem hw ht.1 ht.2
    simpa using this
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => H (w₀ + t * (w - w₀))) (h (w₀ + t * (w - w₀)) * (w - w₀)) t := by
    intro t ht
    have h1 : HasDerivAt (fun z : ℂ => w₀ + z * (w - w₀)) (w - w₀) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (w - w₀)).const_add w₀
    exact (HasDerivAt.comp (t : ℂ) (hH _ (hmem t ht)) h1).comp_ofReal
  have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c * ‖w - w₀‖ ^ (n + 1) * t ^ (n + 1) / (n + 1)) (c * ‖w - w₀‖ ^ (n + 1) * t ^ n) t := by
    intro t
    have h1 := ((hasDerivAt_pow (n + 1) t).const_mul (c * ‖w - w₀‖ ^ (n + 1))).div_const ((n : ℝ) + 1)
    convert h1 using 1
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := (0 : ℝ)) (b := 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [hH0]) hB
    (fun t ht => by
      have h1 := hb _ (hmem t (Ico_subset_Icc_self ht))
      have h2 : ‖w₀ + t * (w - w₀) - w₀‖ = t * ‖w - w₀‖ := by
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      rw [h2] at h1
      rw [norm_mul]
      calc _ ≤ c * (t * ‖w - w₀‖) ^ n * ‖w - w₀‖ := by gcongr
        _ = _ := by ring) (right_mem_Icc.2 zero_le_one)
  simpa using key

/-- The iterated primitives. -/
theorem exists_iterates {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q Ω) (w₀ a b : ℂ) :
    ∃ F G : ℕ → ℂ → ℂ, (∀ w, F 0 w = a) ∧ (∀ w, G 0 w = b) ∧ (∀ n, F (n + 1) w₀ = 0) ∧ (∀ n, G (n + 1) w₀ = 0) ∧
      (∀ n, ∀ w ∈ Ω, HasDerivAt (F (n + 1)) (G n w) w) ∧ ∀ n, ∀ w ∈ Ω, HasDerivAt (G (n + 1)) (q w * F n w) w := by
  classical
  let P : (ℂ → ℂ) → ℂ → ℂ := fun h => if hh : DifferentiableOn ℂ h Ω then (exists_primitive hΩ hc hh w₀).choose else 0
  have hP : ∀ h, DifferentiableOn ℂ h Ω → P h w₀ = 0 ∧ ∀ w ∈ Ω, HasDerivAt (P h) (h w) w := by
    intro h hh
    simp only [P, dite_eq_left hh]
    exact (exists_primitive hΩ hc hh w₀).choose_spec
  let S : ℕ → (ℂ → ℂ) × (ℂ → ℂ) := fun n => Nat.rec (fun _ => a, fun _ => b) (fun _ p => (P p.2, P (fun w => q w * p.1 w))) n
  have hS : ∀ n, DifferentiableOn ℂ (S n).1 Ω ∧ DifferentiableOn ℂ (S n).2 Ω := by
    intro n
    induction n with
    | zero => exact ⟨differentiableOn_const a, differentiableOn_const b⟩
    | succ n ih =>
      exact ⟨fun w hw => ((hP _ ih.2).2 w hw).differentiableAt.differentiableWithinAt,
        fun w hw => ((hP _ (hq.mul ih.1)).2 w hw).differentiableAt.differentiableWithinAt⟩
  exact ⟨fun n => (S n).1, fun n => (S n).2, fun _ => rfl, fun _ => rfl, fun n => (hP _ (hS n).2).1, fun n => (hP _ (hq.mul (hS n).1)).1,
    fun n => (hP _ (hS n).2).2, fun n => (hP _ (hq.mul (hS n).1)).2⟩

/-- The factorial bound for the iterated primitives. -/
theorem iterates_bound {K : Set ℂ} {w₀ a b : ℂ} (hK : StarConvex ℝ w₀ K) {q : ℂ → ℂ} {F G : ℕ → ℂ → ℂ} (hF0 : ∀ w, F 0 w = a)
    (hG0 : ∀ w, G 0 w = b) (hF1 : ∀ n, F (n + 1) w₀ = 0) (hG1 : ∀ n, G (n + 1) w₀ = 0)
    (hF : ∀ n, ∀ w ∈ K, HasDerivAt (F (n + 1)) (G n w) w) (hG : ∀ n, ∀ w ∈ K, HasDerivAt (G (n + 1)) (q w * F n w) w) {L : ℝ} (hL : 1 ≤ L)
    (hq : ∀ w ∈ K, ‖q w‖ ≤ L) (n : ℕ) :
    ∀ w ∈ K, ‖F n w‖ ≤ (‖a‖ + ‖b‖) * L ^ n / n.factorial * ‖w - w₀‖ ^ n ∧ ‖G n w‖ ≤ (‖a‖ + ‖b‖) * L ^ n / n.factorial * ‖w - w₀‖ ^ n := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  induction n with
  | zero => intro w _; simp [hF0, hG0]
  | succ n ih =>
    have hfac : ∀ x : ℝ, L * ((‖a‖ + ‖b‖) * L ^ n / n.factorial) * x / (n + 1) = (‖a‖ + ‖b‖) * L ^ (n + 1) / (n + 1).factorial * x := by
      intro x
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    have hnn : 0 ≤ (‖a‖ + ‖b‖) * L ^ n / n.factorial := by positivity
    intro w hw
    rw [← hfac]
    constructor
    · refine primitive_bound hK (hF n) (hF1 n) (fun z hz => ((ih z hz).2).trans ?_) hw
      gcongr
      exact le_mul_of_one_le_left hnn hL
    · refine primitive_bound hK (hG n) (hG1 n) (fun z hz => ?_) hw
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hq z hz) (ih z hz).1 (norm_nonneg _) hL0

/-- Existence for the first-order system. -/
theorem system_exists {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) {q : ℂ → ℂ} (hq : DifferentiableOn ℂ q Ω) {w₀ : ℂ} (h0 : w₀ ∈ Ω) (a b : ℂ) :
    ∃ f g : ℂ → ℂ, (∀ w ∈ Ω, HasDerivAt f (g w) w ∧ HasDerivAt g (q w * f w) w) ∧ f w₀ = a ∧ g w₀ = b := by
  obtain ⟨F, G, hF0, hG0, hF1, hG1, hF, hG⟩ := exists_iterates hΩ hc hq w₀ a b
  refine ⟨fun w => ∑' n, F n w, fun w => ∑' n, G n w, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hw)
    set K := (fun p : ℝ × ℂ => w₀ + p.1 * (p.2 - w₀)) '' (Icc 0 1 ×ˢ closedBall w r) with hKdef
    have hKΩ : K ⊆ Ω := by
      rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
      simpa using hc.add_smul_sub_mem h0 (hrΩ hz) ht
    have hKc : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall w r)).image (by fun_prop)
    have hKx : StarConvex ℝ w₀ K := by
      rw [starConvex_iff_forall_pos (by exact ⟨(0, w), ⟨by simp, mem_closedBall_self hr.le⟩, by simp⟩)]
      rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩ α β hα hβ hαβ
      refine ⟨(β * t, z), ⟨⟨mul_nonneg hβ.le ht.1, ?_⟩, hz⟩, ?_⟩
      · exact (mul_le_of_le_one_left ht.1 (by linarith)).trans ht.2
      · have : (α : ℂ) + β = 1 := by exact_mod_cast hαβ
        simp only [real_smul]; push_cast
        linear_combination (-w₀) * this
    have hBK : ball w r ⊆ K := fun z hz => ⟨(1, z), ⟨by simp, ball_subset_closedBall hz⟩, by simp⟩
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hq.continuousOn.mono hKΩ)
    obtain ⟨R, hR⟩ := hKc.exists_bound_of_continuousOn (f := fun z => z - w₀) (by fun_prop)
    have hb := iterates_bound hKx hF0 hG0 hF1 hG1 (fun n z hz => hF n z (hKΩ hz)) (fun n z hz => hG n z (hKΩ hz)) (le_max_left 1 M)
      (fun z hz => (hM z hz).trans (le_max_right 1 M))
    set L := max 1 M
    have hL0 : 0 ≤ L := zero_le_one.trans (le_max_left 1 M)
    let u : ℕ → ℝ := fun n => (‖a‖ + ‖b‖) * ((L * R) ^ n / n.factorial)
    have hu : Summable u := (Real.summable_pow_div_factorial (L * R)).mul_left _
    have hle : ∀ n, ∀ z ∈ ball w r, (‖a‖ + ‖b‖) * L ^ n / n.factorial * ‖z - w₀‖ ^ n ≤ u n := by
      intro n z hz
      have h1 := hR z (hBK hz)
      calc _ ≤ (‖a‖ + ‖b‖) * L ^ n / n.factorial * R ^ n := by gcongr
        _ = u n := by simp only [u, mul_pow]; ring
    have hFu : ∀ n, ∀ z ∈ ball w r, ‖F n z‖ ≤ u n := fun n z hz => (hb n z (hBK hz)).1.trans (hle n z hz)
    have hGu : ∀ n, ∀ z ∈ ball w r, ‖G n z‖ ≤ u n := fun n z hz => (hb n z (hBK hz)).2.trans (hle n z hz)
    have hww := mem_ball_self (x := w) hr
    have hF0' : F 0 = fun _ => a := funext hF0
    have hG0' : G 0 = fun _ => b := funext hG0
    have hFd : ∀ n, DifferentiableOn ℂ (F n) (ball w r) := by
      rintro (_ | n)
      · rw [hF0']; exact differentiableOn_const a
      · exact fun z hz => (hF n z (hKΩ (hBK hz))).differentiableAt.differentiableWithinAt
    have hGd : ∀ n, DifferentiableOn ℂ (G n) (ball w r) := by
      rintro (_ | n)
      · rw [hG0']; exact differentiableOn_const b
      · exact fun z hz => (hG n z (hKΩ (hBK hz))).differentiableAt.differentiableWithinAt
    have sF := hasSum_deriv_of_summable_norm hu hFd isOpen_ball hFu hww
    have sG := hasSum_deriv_of_summable_norm hu hGd isOpen_ball hGu hww
    have dF := (differentiableOn_tsum_of_summable_norm hu hFd isOpen_ball hFu).differentiableAt (isOpen_ball.mem_nhds hww)
    have dG := (differentiableOn_tsum_of_summable_norm hu hGd isOpen_ball hGu).differentiableAt (isOpen_ball.mem_nhds hww)
    have sG0 : Summable fun n => G n w := Summable.of_norm_bounded hu fun n => hGu n w hww
    have sF0 : Summable fun n => F n w := Summable.of_norm_bounded hu fun n => hFu n w hww
    constructor
    · convert! dF.hasDerivAt using 1
      rw [← sF.tsum_eq, sF.summable.tsum_eq_zero_add, hF0', deriv_const, zero_add]
      exact tsum_congr fun n => (hF n w hw).deriv.symm
    · convert! dG.hasDerivAt using 1
      rw [← sG.tsum_eq, sG.summable.tsum_eq_zero_add, hG0', deriv_const, zero_add, ← tsum_mul_left]
      exact tsum_congr fun n => (hG n w hw).deriv.symm
  · change ∑' n, F n w₀ = a
    rw [tsum_eq_single 0 (fun n hn => by obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact hF1 m), hF0]
  · change ∑' n, G n w₀ = b
    rw [tsum_eq_single 0 (fun n hn => by obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn; exact hG1 m), hG0]

/-- From the second-order equation to the system. -/
theorem system_of_ode {Ω : Set ℂ} (hΩ : IsOpen Ω) {q f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hf1 : ∀ w ∈ Ω, deriv (deriv f) w = q w * f w)
    {w : ℂ} (hw : w ∈ Ω) : HasDerivAt f (deriv f w) w ∧ HasDerivAt (deriv f) (q w * f w) w := by
  refine ⟨(hf.differentiableAt (hΩ.mem_nhds hw)).hasDerivAt, ?_⟩
  rw [← hf1 w hw]
  exact ((hf.deriv hΩ).differentiableAt (hΩ.mem_nhds hw)).hasDerivAt

/-- The Wronskian of two solutions is constant. -/
theorem wronskian {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω) {q f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω)
    (hg : DifferentiableOn ℂ g Ω) (hf1 : ∀ w ∈ Ω, deriv (deriv f) w = q w * f w) (hg1 : ∀ w ∈ Ω, deriv (deriv g) w = q w * g w) {w w' : ℂ}
    (hw : w ∈ Ω) (hw' : w' ∈ Ω) : f w * deriv g w - deriv f w * g w = f w' * deriv g w' - deriv f w' * g w' := by
  have h : ∀ z ∈ Ω, HasDerivAt (fun z => f z * deriv g z - deriv f z * g z) 0 z := by
    intro z hz
    obtain ⟨h1, h2⟩ := system_of_ode hΩ hf hf1 hz
    obtain ⟨h3, h4⟩ := system_of_ode hΩ hg hg1 hz
    convert! (h1.fun_mul h4).fun_sub (h2.fun_mul h3) using 1
    ring
  exact hΩ.is_const_of_deriv_eq_zero hc (fun z hz => (h z hz).differentiableAt.differentiableWithinAt) (fun z hz => (h z hz).deriv) hw hw'

end PhaseRule.OdeAux

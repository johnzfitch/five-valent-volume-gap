/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 5: Cauchy's bounds for a bounded function of two complex variables that is holomorphic in each of
them. The derivatives vary slowly, so that two values give a derivative with a known error.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

namespace LevelCrossing.Bi

open Complex Filter Topology

/-- `F` is holomorphic in each variable in the unit bidisc, with the bound `M`. -/
structure Sep (F : ℂ → ℂ → ℂ) (M : ℝ) : Prop where
  d1 : ∀ y, ‖y‖ < 1 → DifferentiableOn ℂ (fun x => F x y) (Metric.ball 0 1)
  d2 : ∀ x, ‖x‖ < 1 → DifferentiableOn ℂ (F x) (Metric.ball 0 1)
  bd : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → ‖F x y‖ ≤ M

theorem Sep.swap {F : ℂ → ℂ → ℂ} {M : ℝ} (h : Sep F M) : Sep (fun x y => F y x) M := ⟨h.d2, h.d1, fun x y hx hy => h.bd y x hy hx⟩

/-- Cauchy's bound with the radius `r`. -/
theorem cauchy {f : ℂ → ℂ} {R C r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {x : ℂ} (hr : 0 < r) (hx : ‖x‖ + r < R) (hC : ∀ w, ‖w‖ ≤ ‖x‖ + r → ‖f w‖ ≤ C) :
    ‖deriv f x‖ ≤ C / r := by
  have hsub : ∀ w ∈ Metric.closedBall x r, ‖w‖ ≤ ‖x‖ + r := fun w hw => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    calc ‖w‖ = ‖x + (w - x)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  refine norm_deriv_le_of_forall_mem_sphere_norm_le hr ?_ fun w hw => hC w (hsub w (Metric.sphere_subset_closedBall hw))
  refine DifferentiableOn.diffContOnCl (hf.mono ?_)
  rw [closure_ball x hr.ne']
  exact fun w hw => by rw [Metric.mem_ball, dist_zero_right]; exact (hsub w hw).trans_lt hx

/-- the variation of a holomorphic function in a smaller disc -/
theorem vary {f : ℂ → ℂ} {R C r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {ρ : ℝ} (hr : 0 < r) (hR : ρ + r < R) (hC : ∀ w, ‖w‖ ≤ ρ + r → ‖f w‖ ≤ C)
    {x x' : ℂ} (hx : ‖x‖ ≤ ρ) (hx' : ‖x'‖ ≤ ρ) : ‖f x' - f x‖ ≤ C / r * ‖x' - x‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Metric.closedBall 0 ρ) (fun w hw => ?_) (fun w hw => ?_) (convex_closedBall _ _) (by simpa) (by simpa)
  · rw [mem_closedBall_zero_iff] at hw
    exact hf.differentiableAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  · rw [mem_closedBall_zero_iff] at hw
    exact cauchy hf hr (by linarith) fun v hv => hC v (by linarith)

variable {F : ℂ → ℂ → ℂ} {M : ℝ}

theorem Sep.pos (h : Sep F M) : 0 ≤ M := (norm_nonneg _).trans (h.bd 0 0 (by simp) (by simp))

/-- the variation of the first derivative -/
theorem Sep.var1 (h : Sep F M) {x x' y y' : ℂ} (hx : ‖x‖ ≤ 1 / 2) (hx' : ‖x'‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2) (hy' : ‖y'‖ ≤ 1 / 2) :
    ‖deriv (fun x => F x y') x' - deriv (fun x => F x y) x‖ ≤ 40 * M * (‖x' - x‖ + ‖y' - y‖) := by
  have hM := h.pos
  have e1 : ‖deriv (fun x => F x y') x' - deriv (fun x => F x y') x‖ ≤ 5 * M / (1 / 5) * ‖x' - x‖ := by
    refine vary (R := 1) (ρ := 1 / 2) ((h.d1 y' (by linarith)).deriv Metric.isOpen_ball) (by norm_num) (by norm_num) (fun w hw => ?_) hx hx'
    refine (cauchy (R := 1) (r := 1 / 5) (C := M) (h.d1 y' (by linarith)) (by norm_num) (by linarith) fun v hv => h.bd _ _ (by linarith) (by linarith)).trans (by linarith)
  have hd : ∀ y, ‖y‖ ≤ 1 / 2 → DifferentiableAt ℂ (fun x => F x y) x := fun y hy =>
    (h.d1 y (by linarith)).differentiableAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  have e2 : ‖deriv (fun x => F x y' - F x y) x‖ ≤ (M / (1 / 5) * ‖y' - y‖) / (1 / 5) := by
    refine cauchy (R := 1) (r := 1 / 5) ((h.d1 y' (by linarith)).sub (h.d1 y (by linarith))) (by norm_num) (by linarith) fun w hw => ?_
    exact vary (R := 1) (ρ := 1 / 2) (h.d2 w (by linarith)) (by norm_num) (by norm_num) (fun v hv => h.bd _ _ (by linarith) (by linarith)) hy hy'
  rw [deriv_fun_sub (hd y' hy') (hd y hy)] at e2
  calc _ = ‖(deriv (fun x => F x y') x' - deriv (fun x => F x y') x) + (deriv (fun x => F x y') x - deriv (fun x => F x y) x)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by nlinarith [mul_nonneg hM (norm_nonneg (x' - x)), mul_nonneg hM (norm_nonneg (y' - y))])

/-- **The linear approximation** near a point `(x₀, y₀)`. -/
theorem Sep.lin (h : Sep F M) {x₀ y₀ : ℂ} {δ : ℝ} (hx₀ : ‖x₀‖ ≤ 1 / 4) (hy₀ : ‖y₀‖ ≤ 1 / 4) (hδ : δ ≤ 1 / 4) {x x' y y' : ℂ} (hx : ‖x - x₀‖ ≤ δ) (hx' : ‖x' - x₀‖ ≤ δ)
    (hy : ‖y - y₀‖ ≤ δ) (hy' : ‖y' - y₀‖ ≤ δ) :
    ‖F x' y' - F x y - (deriv (fun x => F x y₀) x₀ * (x' - x) + deriv (F x₀) y₀ * (y' - y))‖ ≤ 80 * M * δ * (‖x' - x‖ + ‖y' - y‖) := by
  have hM := h.pos
  have big : ∀ {u u₀ : ℂ}, ‖u₀‖ ≤ 1 / 4 → ‖u - u₀‖ ≤ δ → ‖u‖ ≤ 1 / 2 := fun {u u₀} h1 h2 => by
    calc ‖u‖ = ‖u₀ + (u - u₀)‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have gen : ∀ {G : ℂ → ℂ → ℂ}, Sep G M → ∀ {x₀ y₀ x x' y : ℂ}, ‖x₀‖ ≤ 1 / 4 → ‖y₀‖ ≤ 1 / 4 → ‖x - x₀‖ ≤ δ → ‖x' - x₀‖ ≤ δ → ‖y - y₀‖ ≤ δ →
      ‖G x' y - G x y - deriv (fun x => G x y₀) x₀ * (x' - x)‖ ≤ 80 * M * δ * ‖x' - x‖ := by
    intro G hG x₀ y₀ x x' y h0 h1 h2 h3 h4
    have hb : ∀ w ∈ Metric.closedBall x₀ δ, HasDerivWithinAt (fun w => G w y - deriv (fun x => G x y₀) x₀ * w)
        (deriv (fun x => G x y) w - deriv (fun x => G x y₀) x₀) (Metric.closedBall x₀ δ) w := fun w hw => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have hw' := big h0 hw
      have := ((hG.d1 y (by linarith [big h1 h4])).differentiableAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith : w ∈ Metric.ball 0 1))).hasDerivAt
      exact ((this.sub ((hasDerivAt_id w).const_mul _)).congr_deriv (by simp)).hasDerivWithinAt
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hb (C := 80 * M * δ) (fun w hw => by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      refine (hG.var1 (by linarith) (big h0 hw) (by linarith) (big h1 h4)).trans ?_
      nlinarith) (convex_closedBall _ _) (x := x) (y := x') (by rwa [Metric.mem_closedBall, dist_eq_norm]) (by rwa [Metric.mem_closedBall, dist_eq_norm])
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  have h1 := gen h hx₀ hy₀ hx hx' hy'
  have h2 := gen h.swap hy₀ hx₀ hy hy' hx
  calc _ = ‖(F x' y' - F x y' - deriv (fun x => F x y₀) x₀ * (x' - x)) + (F x y' - F x y - deriv (F x₀) y₀ * (y' - y))‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

/-- The complex derivative in both variables together. -/
theorem Sep.strict (h : Sep F M) {x₀ y₀ : ℂ} (hx₀ : ‖x₀‖ ≤ 1 / 4) (hy₀ : ‖y₀‖ ≤ 1 / 4) :
    HasStrictFDerivAt (fun p : ℂ × ℂ => F p.1 p.2)
      (deriv (fun x => F x y₀) x₀ • ContinuousLinearMap.fst ℂ ℂ ℂ + deriv (F x₀) y₀ • ContinuousLinearMap.snd ℂ ℂ ℂ) (x₀, y₀) := by
  have hM := h.pos
  refine .of_isLittleO ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set δ := min (1 / 4) (c / (160 * M + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have h2 : 160 * M * δ ≤ c := by
    have h3 : δ * (160 * M + 1) ≤ c := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    linarith
  filter_upwards [Metric.closedBall_mem_nhds ((x₀, y₀), (x₀, y₀)) hδ0] with p hp
  obtain ⟨⟨x', y'⟩, x, y⟩ := p
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff, Prod.dist_eq, max_le_iff] at hp
  simp only [dist_eq_norm] at hp
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hp
  have := h.lin hx₀ hy₀ (min_le_left _ _) a3 a1 a4 a2
  simp only [Prod.mk_sub_mk, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  refine this.trans ?_
  have n1 : ‖x' - x‖ ≤ ‖(x' - x, y' - y)‖ := norm_fst_le (x' - x, y' - y)
  have n2 : ‖y' - y‖ ≤ ‖(x' - x, y' - y)‖ := norm_snd_le (x' - x, y' - y)
  have n3 : 0 ≤ 80 * M * δ := by positivity
  calc _ ≤ 80 * M * δ * (2 * ‖(x' - x, y' - y)‖) := mul_le_mul_of_nonneg_left (by linarith) n3
    _ = 160 * M * δ * ‖(x' - x, y' - y)‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

end LevelCrossing.Bi

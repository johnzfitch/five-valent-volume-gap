/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the singular coefficient and the mean of an exact solution to first order in
`ρ`, with an explicit bound for the rest.
-/
import HearingSpins.ExpSide

namespace HearingSpins.ExpLeft

open Complex Filter Topology Set PhaseRule PhaseRule.Connection ExpForm

/-- A bound with weights: `‖h w‖ u ≤ A v` for all `(w, u, v)` in the set. -/
def Wb (S : Set (ℂ × ℝ × ℝ)) (h : ℂ → ℂ) (A : ℝ) : Prop := ∀ x ∈ S, ‖h x.1‖ * x.2.1 ≤ A * x.2.2

/-- The size of the error of the approximate solution. -/
noncomputable def errX (ρ : ℝ) (δ b e : ℂ) : ℝ := (ρ ^ 2 + ‖δ‖) * (1 + ρ * ‖b‖) + ρ ^ 2 * (1 + ‖e‖) * ‖b‖

theorem errX_nonneg {ρ : ℝ} (h : 0 ≤ ρ) (δ b e : ℂ) : 0 ≤ errX ρ δ b e := by unfold errX; positivity

/-- The bound for the forcing term. -/
theorem forcing_bound {S : Set (ℂ × ℝ × ℝ)} (hS : ∀ x ∈ S, 0 ≤ x.2.1 ∧ 0 ≤ x.2.2) {F B₀ B₁ q₁ r : ℂ → ℂ} {D c ρ : ℝ} {b e δ : ℂ} (hρ : 0 ≤ ρ) (hc : 1 ≤ c)
    (hD : 0 ≤ D) (h1 : Wb S F D) (h2 : Wb S (fun w => B₀ w * deriv F w) D) (h3 : ∀ x ∈ S, ‖B₁ x.1‖ ≤ c) (h4 : ∀ x ∈ S, ‖q₁ x.1‖ ≤ c)
    (h5 : ∀ x ∈ S, ‖r x.1‖ ≤ c * (ρ ^ 2 + ‖δ‖)) :
    Wb S (fun w => -(r w * (F w + ρ * form (fun w => b * B₀ w) (fun w => b * B₁ w) F w) + (ρ : ℂ) ^ 2 * ((q₁ w + e) * form (fun w => b * B₀ w) (fun w => b * B₁ w) F w)))
      (2 * c * (1 + c) * errX ρ δ b e * D) := by
  intro x hx
  obtain ⟨hu, hv⟩ := hS x hx
  have k1 := h1 x hx
  have k2 := h2 x hx
  have k3 := h3 x hx
  have k4 := h4 x hx
  have k5 := h5 x hx
  simp only at k2 ⊢
  set w := x.1
  set u := x.2.1
  set v := x.2.2
  have hDv : 0 ≤ D * v := by positivity
  have hG : ‖form (fun w => b * B₀ w) (fun w => b * B₁ w) F w‖ * u ≤ ‖b‖ * (1 + c) * (D * v) := by
    have e : form (fun w => b * B₀ w) (fun w => b * B₁ w) F w = b * (B₀ w * deriv F w - B₁ w * F w / 2) := by unfold form; ring
    rw [e, norm_mul]
    have a1 : ‖B₀ w * deriv F w - B₁ w * F w / 2‖ * u ≤ (1 + c) * (D * v) := by
      have a2 : ‖B₁ w * F w / 2‖ * u ≤ c * (D * v) := by
        rw [norm_div, norm_mul, Complex.norm_two]
        have : ‖B₁ w‖ * (‖F w‖ * u) ≤ c * (D * v) := by gcongr
        have h0 : 0 ≤ ‖B₁ w‖ * (‖F w‖ * u) := by positivity
        calc _ = ‖B₁ w‖ * (‖F w‖ * u) / 2 := by ring
          _ ≤ _ := by linarith
      calc _ ≤ (‖B₀ w * deriv F w‖ + ‖B₁ w * F w / 2‖) * u := by gcongr; exact norm_sub_le _ _
        _ ≤ _ := by rw [add_mul, add_mul]; linarith
    calc _ = ‖b‖ * (‖B₀ w * deriv F w - B₁ w * F w / 2‖ * u) := by ring
      _ ≤ ‖b‖ * ((1 + c) * (D * v)) := by gcongr
      _ = _ := by ring
  set G := form (fun w => b * B₀ w) (fun w => b * B₁ w) F w
  have hFG : ‖F w + ρ * G‖ * u ≤ (1 + ρ * (‖b‖ * (1 + c))) * (D * v) := by
    calc _ ≤ (‖F w‖ + ρ * ‖G‖) * u := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_of_nonneg hρ]
      _ = ‖F w‖ * u + ρ * (‖G‖ * u) := by ring
      _ ≤ D * v + ρ * (‖b‖ * (1 + c) * (D * v)) := by gcongr
      _ = _ := by ring
  have hqe : ‖q₁ w + e‖ ≤ c * (1 + ‖e‖) := by
    refine (norm_add_le _ _).trans ?_
    nlinarith [norm_nonneg e]
  rw [norm_neg]
  calc _ ≤ (‖r w‖ * ‖F w + ρ * G‖ + ρ ^ 2 * (‖q₁ w + e‖ * ‖G‖)) * u := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hρ]
    _ = ‖r w‖ * (‖F w + ρ * G‖ * u) + ρ ^ 2 * (‖q₁ w + e‖ * (‖G‖ * u)) := by ring
    _ ≤ c * (ρ ^ 2 + ‖δ‖) * ((1 + ρ * (‖b‖ * (1 + c))) * (D * v)) + ρ ^ 2 * (c * (1 + ‖e‖) * (‖b‖ * (1 + c) * (D * v))) := by gcongr
    _ ≤ 2 * c * (1 + c) * errX ρ δ b e * (D * v) := by
      have p1 : 0 ≤ (ρ ^ 2 + ‖δ‖) * (D * v) := by positivity
      have p2 : 0 ≤ (ρ ^ 2 + ‖δ‖) * (ρ * ‖b‖) * (D * v) := by positivity
      have p3 : 0 ≤ ρ ^ 2 * (1 + ‖e‖) * ‖b‖ * (D * v) := by positivity
      have hc0 : 0 ≤ c := by linarith
      have q1 := mul_nonneg hc0 p1
      have q2 := mul_nonneg (mul_nonneg hc0 (show 0 ≤ 1 + c by linarith)) p2
      have q3 := mul_nonneg (mul_nonneg hc0 (show 0 ≤ 1 + c by linarith)) p3
      have q4 := mul_nonneg (mul_nonneg hc0 hc0) p1
      unfold errX
      nlinarith
    _ = _ := by ring

/-- The points of the left side, with weights. -/
def SL (m : ℕ) (s a : ℝ) : Set (ℂ × ℝ × ℝ) :=
  {x | (x.1 ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) (Real.exp (-a) : ℝ) ∧ x.2 = (1, 1)) ∨
    ∃ t, a ≤ t ∧ x = (((Real.exp (-t) : ℝ) : ℂ), Real.exp ((1 / 2 + m) * t), 2 * Real.exp ((2 * m + 1) * t))}

/-- The bounds at the corner, as in `ExpEnd.left_end`. -/
def LeftEnd (m : ℕ) (M a C : ℝ) : Prop := ∀ (q h u : ℂ → ℂ) (A : ℝ), 0 ≤ A → LeftRest m M q → FSol q h u →
    (∀ t, a ≤ t → ‖h (Real.exp (-t) : ℝ)‖ * Real.exp ((1 / 2 + m) * t) ≤ A * (2 * Real.exp ((2 * m + 1) * t))) →
    (∀ t, a ≤ t → ‖u (Real.exp (-t) : ℝ)‖ * Real.exp ((1 / 2 + m) * t) ≤ C * (dat u (Real.exp (-a) : ℝ) + A) * (2 * Real.exp ((2 * m + 1) * t)) ∧
      ‖Complex.sinh (Real.exp (-t) : ℝ) * deriv u (Real.exp (-t) : ℝ)‖ * Real.exp ((1 / 2 + m) * t) ≤
        C * (dat u (Real.exp (-a) : ℝ) + A) * (2 * Real.exp ((2 * m + 1) * t))) ∧
    ∃ l, Tendsto (bL m u) atTop (𝓝 l) ∧ ‖l‖ ≤ C * (dat u (Real.exp (-a) : ℝ) + A)

/-- The forcing term on the left. -/
noncomputable def hL (lam ρ : ℝ) (δ b e : ℂ) (F : ℂ → ℂ) : ℂ → ℂ := fun w =>
  -((ρ ^ 2 * (cosh w ^ 2 / 16) + δ) * (F w + ρ * gL b F w) + (ρ : ℂ) ^ 2 * ((lam * cosh w / 8 + e) * gL b F w))

/-- The bound for the forcing term on the left. -/
theorem left_forcing (m : ℕ) (n lam Λ : ℝ) {s a C₁ M : ℝ} (hs : 0 < s) (ha0 : 0 ≤ a) (hC₁ : 0 ≤ C₁) (hrest : ∀ E : ℂ, ‖E‖ ≤ Λ → LeftRest m M (qL m n lam 0 E))
    (hend : LeftEnd m M a C₁) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (ρ : ℝ) (δ b e E₀ : ℂ) (F : ℂ → ℂ), 0 ≤ ρ → ‖E₀‖ ≤ Λ → Sol (qL m n lam 0 E₀) F →
      (∃ l, Tendsto (bL m F) atTop (𝓝 l)) ∧ Wb (SL m s a) (hL lam ρ δ b e F) (K₀ * (errX ρ δ b e * dat F s)) := by
  have hx₁ := Real.exp_pos (-a)
  have hsm : (s : ℂ) ∈ RH := real_mem hs
  set x₁ := Real.exp (-a) with hx₁d
  set K := segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) x₁ with hK
  have hKc : IsCompact K := (isCompact_seg _ _).union (isCompact_seg _ _)
  have hKR : K ⊆ RH := union_subset (convex_RH.segment_subset hsm (per_mem hsm)) (convex_RH.segment_subset hsm (real_mem hx₁))
  obtain ⟨C₂, hC₂, hcomp⟩ := qL_compact m n lam Λ hKc hKR
  obtain ⟨c₁, hc₁⟩ := hKc.exists_bound_of_continuousOn continuous_cosh.continuousOn
  obtain ⟨c₂, hc₂⟩ := hKc.exists_bound_of_continuousOn continuous_sinh.continuousOn
  have hzero : ∀ t, a ≤ t → ‖(0 : ℂ → ℂ) (Real.exp (-t) : ℝ)‖ * Real.exp ((1 / 2 + m) * t) ≤ 0 * (2 * Real.exp ((2 * m + 1) * t)) := fun t _ => by simp
  -- the constants
  set G₁ := gc (2 * Real.pi) C₂ + gc ‖(x₁ : ℂ) - s‖ C₂ with hG₁
  have hg1 : 1 ≤ gc (2 * Real.pi) C₂ := one_le_gc (by positivity) hC₂
  have hg2 : 1 ≤ gc ‖(x₁ : ℂ) - s‖ C₂ := one_le_gc (norm_nonneg _) hC₂
  set c := 2 + |c₁| + |c₂| + |lam| * (|c₁| + 2) + (|c₁| + 2) ^ 2 with hc
  have hc1 : 1 ≤ c := by
    have : 0 ≤ |c₁| + |c₂| + |lam| * (|c₁| + 2) + (|c₁| + 2) ^ 2 := by positivity
    linarith
  set D₁ := (1 + c) * G₁ + C₁ * G₁ with hD₁
  have hG₁0 : 0 ≤ G₁ := by linarith
  have hD₁0 : 0 ≤ D₁ := by positivity
  refine ⟨2 * c * (1 + c) * D₁, by positivity, ?_⟩
  intro ρ δ b e E₀ F h0 hE₀ hF
  set D := dat F s
  have hD0 : 0 ≤ D := dat_nonneg _ _
  set S := SL m s a with hS
  have hSn : ∀ x ∈ S, 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 := by
    rintro x (⟨-, hx⟩ | ⟨t, -, rfl⟩)
    · rw [hx]; exact ⟨zero_le_one, zero_le_one⟩
    · exact ⟨(Real.exp_pos _).le, by positivity⟩
  have hx1 : ∀ t, a ≤ t → 0 < Real.exp (-t) ∧ Real.exp (-t) ≤ 1 := fun t ht => ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith)⟩
  have hcosh : ∀ x ∈ S, ‖cosh x.1‖ ≤ |c₁| + 2 := by
    rintro x (⟨hx, -⟩ | ⟨t, ht, rfl⟩)
    · linarith [hc₁ _ hx, le_abs_self c₁]
    · obtain ⟨x0, x1⟩ := hx1 t ht
      simp only
      rw [← ofReal_cosh, Complex.norm_of_nonneg (Real.cosh_pos _).le]
      have h2 : Real.cosh (Real.exp (-t)) ≤ Real.exp (Real.exp (-t) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
      have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := Real.exp (-t) ^ 2 / 2) (by rw [abs_of_pos (by positivity)]; nlinarith))).2
      have h4 : Real.exp (-t) ^ 2 / 2 ≤ 1 / 2 := by nlinarith
      have h5 : 0 ≤ Real.exp (-t) ^ 2 / 2 := by positivity
      nlinarith [abs_nonneg c₁]
  have hdatK : ∀ w ∈ K, dat F w ≤ G₁ * D := by
    rintro w (hw | hw)
    · have := sol_bound hF hsm (per_mem hsm) hC₂ (fun w hw => (hcomp 0 _ le_rfl zero_le_one hE₀).1 w (Or.inl hw)) hw
      rw [add_sub_cancel_left, norm_per] at this
      exact this.trans (by gcongr; linarith)
    · have := sol_bound hF hsm (real_mem hx₁) hC₂ (fun w hw => (hcomp 0 _ le_rfl zero_le_one hE₀).1 w (Or.inr hw)) hw
      exact this.trans (by gcongr; linarith)
  obtain ⟨hFe, l, hl, -⟩ := hend _ _ F 0 le_rfl (hrest _ hE₀) hF.fsol hzero
  have hdx : C₁ * (dat F x₁ + 0) ≤ D₁ * D := by
    have := hdatK x₁ (Or.inr (right_mem_segment ℝ _ _))
    have h3 : 0 ≤ (1 + c) * G₁ * D := by positivity
    calc _ ≤ C₁ * (G₁ * D) := by rw [add_zero]; gcongr
      _ ≤ _ := by rw [hD₁, add_mul]; linarith
  have hKD : (1 + c) * (G₁ * D) ≤ D₁ * D := by
    have : 0 ≤ C₁ * G₁ * D := by positivity
    calc _ = (1 + c) * G₁ * D := by ring
      _ ≤ _ := by rw [hD₁, add_mul ((1 + c) * G₁)]; linarith
  refine ⟨⟨l, hl⟩, ?_⟩
  have hbd := forcing_bound (S := S) hSn (F := F) (B₀ := sinh) (B₁ := cosh) (q₁ := fun w => lam * cosh w / 8) (r := fun w => ρ ^ 2 * (cosh w ^ 2 / 16) + δ) (D := D₁ * D) (c := c) (b := b) (e := e) (δ := δ) h0 hc1
    (by positivity) (by
      rintro x (⟨hx, hx'⟩ | ⟨t, ht, rfl⟩)
      · rw [hx', mul_one, mul_one]
        have : 0 ≤ c * (G₁ * D) := by positivity
        linarith [(norm_le_dat F x.1).trans (hdatK _ hx)]
      · exact (hFe t ht).1.trans (mul_le_mul_of_nonneg_right hdx (by positivity)))
    (by
      rintro x (⟨hx, hx'⟩ | ⟨t, ht, rfl⟩)
      · rw [hx', mul_one, mul_one, norm_mul]
        have k1 := (norm_deriv_le_dat F x.1).trans (hdatK _ hx)
        have k2 : ‖sinh x.1‖ ≤ 1 + c := by
          have : 0 ≤ |c₁| + |lam| * (|c₁| + 2) + (|c₁| + 2) ^ 2 := by positivity
          linarith [hc₂ _ hx, le_abs_self c₂]
        exact (mul_le_mul k2 k1 (norm_nonneg _) (by linarith)).trans hKD
      · exact (hFe t ht).2.trans (mul_le_mul_of_nonneg_right hdx (by positivity)))
    (fun x hx => (hcosh x hx).trans (by
      have : 0 ≤ |c₂| + |lam| * (|c₁| + 2) + (|c₁| + 2) ^ 2 := by positivity
      linarith))
    (fun x hx => by
      rw [norm_div, norm_mul, norm_real, Real.norm_eq_abs, show ‖(8 : ℂ)‖ = 8 by simp]
      have k1 : |lam| * ‖cosh x.1‖ ≤ |lam| * (|c₁| + 2) := by gcongr; exact hcosh x hx
      have : 0 ≤ |c₁| + |c₂| + (|c₁| + 2) ^ 2 := by positivity
      have : 0 ≤ |lam| * (|c₁| + 2) := by positivity
      linarith)
    (fun x hx => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_of_nonneg h0, show ‖(16 : ℂ)‖ = 16 by simp, mul_add]
      have k1 : ‖cosh x.1‖ ^ 2 ≤ (|c₁| + 2) ^ 2 := by gcongr; exact hcosh x hx
      have k2 : ‖cosh x.1‖ ^ 2 / 16 ≤ c := by
        have : 0 ≤ |c₁| + |c₂| + |lam| * (|c₁| + 2) := by positivity
        nlinarith [sq_nonneg (|c₁| + 2)]
      refine add_le_add ?_ ?_
      · rw [mul_comm c]; gcongr
      · exact le_mul_of_one_le_left (norm_nonneg _) hc1)
  have e1 : 2 * c * (1 + c) * D₁ * (errX ρ δ b e * D) = 2 * c * (1 + c) * errX ρ δ b e * (D₁ * D) := by ring
  rw [e1]
  exact hbd

/-- **The left side to first order.** -/
theorem left_second (m : ℕ) (n lam Z Λ : ℝ) {s : ℝ} (hs : 0 < s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (E σ : ℂ) (f g : ℂ → ℂ) (β : ℂ), 0 ≤ ρ → ρ ≤ 1 →
    ‖E‖ ≤ Λ → ‖σ ^ 2 / 4‖ ≤ Λ → ‖σ‖ ≤ Z → σ.im ≠ 0 → σ ^ 2 - 1 ≠ 0 → Sol (qL m n lam ρ E) f → Sol (qL m n lam ρ E) g → HasMultiplier (mu σ) f →
    HasMultiplier (mu (-σ)) g → (f s, deriv f s) ≠ 0 → (g s, deriv g s) ≠ 0 → SingularAt m f β →
    ∃ a : ℂ, ‖a * β - cL m * Tz m n (-σ) * (1 + ρ * -(bl lam σ * m))‖ ≤
        C * (errX ρ (E - σ ^ 2 / 4 - ρ * e1 m n lam σ) (bl lam σ) (e1 m n lam σ) * dat (fl m n lam (-σ)) s / ‖mu σ - mu (-σ)‖) ∧
      ‖a * mean σ f s - (1 + ρ * (bl lam σ * (σ - 3) / 4 * ((m ^ 2 - n ^ 2) / (1 - σ))))‖ ≤
        C * (errX ρ (E - σ ^ 2 / 4 - ρ * e1 m n lam σ) (bl lam σ) (e1 m n lam σ) * dat (fl m n lam (-σ)) s / ‖mu σ - mu (-σ)‖) := by
  obtain ⟨M, hM, hrest⟩ := qL_rest m n lam Λ
  obtain ⟨a, C₁, ha0, hC₁, hend⟩ := ExpEnd.left_end m hM
  have hx₁ := Real.exp_pos (-a)
  have hsm : (s : ℂ) ∈ RH := real_mem hs
  set x₁ := Real.exp (-a) with hx₁d
  set K := segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) x₁ with hK
  have hKc : IsCompact K := (isCompact_seg _ _).union (isCompact_seg _ _)
  have hKR : K ⊆ RH := union_subset (convex_RH.segment_subset hsm (per_mem hsm)) (convex_RH.segment_subset hsm (real_mem hx₁))
  obtain ⟨C₂, hC₂, hcomp⟩ := qL_compact m n lam Λ hKc hKR
  have hzero : ∀ t, a ≤ t → ‖(0 : ℂ → ℂ) (Real.exp (-t) : ℝ)‖ * Real.exp ((1 / 2 + m) * t) ≤ 0 * (2 * Real.exp ((2 * m + 1) * t)) := fun t _ => by simp
  obtain ⟨C, hC, hside⟩ := ExpSide.forced_side (q := qL m n lam) (Coef := SingularAt m) (Z := Z) (Λ := Λ)
    (End := fun h A => ∀ t, a ≤ t → ‖h (Real.exp (-t) : ℝ)‖ * Real.exp ((1 / 2 + m) * t) ≤ A * (2 * Real.exp ((2 * m + 1) * t))) hs hx₁ hC₁ hC₂
    (fun ρ E _ _ => qL_diff m n lam ρ E) (fun ρ E h0 h1 hE => (hcomp ρ E h0 h1 hE).1) (fun h A hh t ht => by rw [norm_neg]; exact hh t ht)
    (fun ρ E f h0 h1 hE hf => by
      obtain ⟨-, l, hl, -⟩ := hend _ _ f 0 le_rfl (hrest ρ E h0 h1 hE).1 hf.fsol hzero
      exact ⟨_, left_singular m hf.fsol hl⟩)
    (fun f f₁ a β β₁ β' h h₁ h' => by
      refine singular_unique h' (((Tendsto.const_mul a h).sub h₁).congr fun x => ?_)
      rw [← mul_div_assoc, sub_div])
    (fun ρ E h u A h0 h1 hE hA hu hh => by
      obtain ⟨-, l, hl, hl'⟩ := hend _ _ u A hA (hrest ρ E h0 h1 hE).1 hu hh
      refine ⟨_, left_singular m hu hl, ?_⟩
      rw [norm_mul]
      calc _ ≤ 1 * ‖l‖ := by gcongr; exact norm_kapL_le m
        _ ≤ _ := by rwa [one_mul])
  obtain ⟨K₀, hK₀, hforce⟩ := left_forcing m n lam Λ hs ha0 hC₁ (fun E hE => (hrest 0 E le_rfl zero_le_one hE).1) hend
  refine ⟨C * K₀, by positivity, ?_⟩
  intro ρ E σ f g β h0 h1 hE hE₀ hσZ hσ hσ1 hf hg hμ hν hf0 hg0 hβ
  have hz : (-σ).im ≠ 0 := by simpa using hσ
  set F := fl m n lam (-σ) with hFd
  have hF : Sol (qL m n lam 0 (σ ^ 2 / 4)) F := by have := (fl_spec m n lam hz).1; rwa [neg_sq] at this
  have hFm : HasMultiplier (mu σ) F := by have := fl_mult m n lam hz; rwa [neg_neg] at this
  set b := bl lam σ
  set e := e1 m n lam σ
  set δ := E - σ ^ 2 / 4 - ρ * e with hδ
  set D := dat F s
  have hD0 : 0 ≤ D := dat_nonneg _ _
  obtain ⟨⟨l, hl⟩, hbd⟩ := hforce ρ δ b e _ F h0 hE₀ hF
  have hG := left_eq m n lam hσ1 hF
  have hpert : FSol (qL m n lam ρ E) (hL lam ρ δ b e F) (fun w => F w + ρ * gL b F w) := perturbed (q := qL m n lam ρ E) (r := fun w => ρ ^ 2 * (cosh w ^ 2 / 16) + δ) (ρ := (ρ : ℂ)) hF hG (fun w _ => qL_split m n lam ρ E e w σ)
  have hGm := ExpMeanR.gL_mult (b := b) hFm
  have hGd := ExpMeanR.gL_diff b hF
  set A := K₀ * (errX ρ δ b e * D) with hAd
  have hA0 : 0 ≤ A := by have := errX_nonneg h0 δ b e; positivity
  have hβ₀ : SingularAt m F (cL m * Tz m n (-σ)) := fl_sing m n lam hz
  have hβG := ExpEnd.gL_sing m (b := b) hF hl hβ₀
  have hh1 : ∀ w ∈ K, ‖hL lam ρ δ b e F w‖ ≤ A := fun w hw => by
    have := hbd (w, 1, 1) (Or.inl ⟨hw, rfl⟩)
    rwa [mul_one, mul_one] at this
  have hh2 : ∀ t, a ≤ t → ‖hL lam ρ δ b e F (Real.exp (-t) : ℝ)‖ * Real.exp ((1 / 2 + m) * t) ≤ A * (2 * Real.exp ((2 * m + 1) * t)) :=
    fun t ht => hbd (_, _, _) (Or.inr ⟨t, ht, rfl⟩)
  have hmu : HasMultiplier (mu σ) (fun w => F w + ρ * gL b F w) := fun w hw => by
    have a1 := hFm w hw
    have a2 := hGm w hw
    simp only at a1 a2 ⊢
    rw [a1, a2]; ring
  have hsg : SingularAt m (fun w => F w + ρ * gL b F w) (cL m * Tz m n (-σ) * (1 + ρ * -(b * m))) := by
    refine ((hβ₀.add (Tendsto.const_mul (ρ : ℂ) hβG)).congr (fun x => ?_)).trans_eq ?_
    · rw [← mul_div_assoc, add_div]
    · congr 1; ring
  obtain ⟨a', β', k1, k2, k3⟩ := hside ρ E σ f g _ _ A _ h0 h1 hE hσZ hf hg hpert hμ hν hmu (mu_ne hσ) hf0 hg0 hA0 hh1 hh2 hsg
  have hm1 : mean σ (fun w => F w + ρ * gL b F w) s = 1 + ρ * (b * (σ - 3) / 4 * ((m ^ 2 - n ^ 2) / (1 - σ))) := by
    have e1 := ExpMean.mean_comb hF.1 hGd σ 1 ρ hs
    have e2 : mean σ F s = 1 := by have := fl_mean m n lam hz hs; rwa [neg_neg] at this
    rw [ExpMean.mean_gL m n lam hσ b hs, e2, one_mul] at e1
    simpa only [one_mul] using e1
  rw [singular_unique k1 hβ] at k2
  rw [hm1] at k3
  have hfin : C * (A / ‖mu σ - mu (-σ)‖) = C * K₀ * (errX ρ δ b e * D / ‖mu σ - mu (-σ)‖) := by rw [hAd]; ring
  rw [hfin] at k2 k3
  exact ⟨a', k2, k3⟩

end HearingSpins.ExpLeft

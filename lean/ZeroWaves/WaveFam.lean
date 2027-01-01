/-
"Which Wave at Zero?" (`masses.tex`), Section 2: the functions `Re x(σ; y, t) / σ` and their derivatives in `y` and `t`, for all real energies: analytic in the
energy, with bounds that are locally uniform in the energy. The gate is `Re x(0; y, t) = 0`.
-/
import ZeroWaves.WaveH
import ZeroWaves.WaveCauchy
import ZeroWaves.WavePhase

namespace ZeroWaves.Fam

open Complex Metric Set Filter Topology ZeroWaves.H ZeroWaves.Lift ZeroWaves.Cauchy ZeroWaves.Coeff

theorem exists_ext {θ : ℝ → ℝ} (h : IsHol θ) (σ₀ : ℝ) : ∃ δ > 0, δ ≤ 1 / 4 ∧ ∃ Θ : ℂ → ℂ, ∃ B, DifferentiableOn ℂ Θ (ball (σ₀ : ℂ) δ) ∧
    (∀ ζ ∈ ball (σ₀ : ℂ) δ, ‖Θ ζ‖ ≤ B) ∧ ∀ s : ℝ, Θ s = θ s := by
  classical
  obtain ⟨δ, hδ, H, h1, h2⟩ := h σ₀
  have hs : ball (σ₀ : ℂ) (min (δ / 2) (1 / 4)) ⊆ ball (σ₀ : ℂ) δ := ball_subset_ball ((min_le_left _ _).trans (by linarith))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (σ₀ : ℂ) (δ / 2)).exists_bound_of_continuousOn (h1.continuousOn.mono (closedBall_subset_ball (by linarith)))
  refine ⟨min (δ / 2) (1 / 4), by positivity, min_le_right _ _, fun ζ => if ζ ∈ ball (σ₀ : ℂ) δ then H ζ else θ ζ.re, B, ?_, fun ζ hζ => ?_, fun s => ?_⟩
  · exact (h1.mono hs).congr fun ζ hζ => ite_eq_left (hs hζ)
  · dsimp only
    rw [ite_eq_left (hs hζ)]
    exact hB ζ (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hζ))
  · dsimp only
    split_ifs with h3
    · exact h2 s h3
    · simp

/-- The first function. -/
def l0 : List (ℂ × ℕ × ℕ) := [(1, 0, 0)]

/-- The derivatives of the first function. -/
inductive Rch : List (ℂ × ℕ × ℕ) → Prop
  | base : Rch l0
  | y {l} : Rch l → Rch (Dy l)
  | t {l} : Rch l → Rch (Dt l)

/-- The phase as a function of a complex variable; only real energies matter. -/
def cx (θ : ℝ → ℝ) (ζ : ℂ) : ℂ := θ ζ.re

/-- The real part vanishes at zero energy. -/
def Gate (a : ℕ → ℂ) (R : ℕ) (θ : ℝ → ℝ) : Prop := ∀ y, Ok a y → ∀ t, (HH a R (cx θ) l0 0 y t).re = 0

/-- `Re x / σ` and its derivatives. -/
noncomputable def KK (a : ℕ → ℂ) (R : ℕ) (θ : ℝ → ℝ) (l : List (ℂ × ℕ × ℕ)) (y t σ : ℝ) : ℝ := Lo (fun ζ => HH a R (cx θ) l ζ y t) σ

variable {a : ℕ → ℂ} {R : ℕ} {θ : ℝ → ℝ}

theorem HH_ext {Θ : ℂ → ℂ} (h : ∀ s : ℝ, Θ s = θ s) (l : List (ℂ × ℕ × ℕ)) (y t s : ℝ) : HH a R Θ l s y t = HH a R (cx θ) l s y t := by
  simp only [HH, T1, cx, h, ofReal_re]

theorem KK_ext {Θ : ℂ → ℂ} (h : ∀ s : ℝ, Θ s = θ s) (l : List (ℂ × ℕ × ℕ)) (y t : ℝ) : Lo (fun ζ => HH a R Θ l ζ y t) = KK a R θ l y t := by
  funext σ
  simp only [KK, Lo, HH_ext h]

theorem gate_zero : Gate 0 R θ := by
  intro y _ t
  have h : ∀ j, ee 0 R 0 j = 0 := fun j => by
    cases j with
    | zero => rw [ee_zero]
    | succ j => rw [ee_succ]; simp
  have h0 : ee 0 R 0 = 0 := funext h
  simp [HH, l0, T1, Prod.TT, lv, h0, Series.fn, PhaseRule.Connection.psum]

theorem gate_all (hR : 0 < R) (hG : Gate a R θ) {l : List (ℂ × ℕ × ℕ)} (hl : Rch l) : ∀ y, Ok a y → ∀ t, (HH a R (cx θ) l 0 y t).re = 0 := by
  have h0 : (0 : ℂ) ∈ St := by simp [St]
  induction hl with
  | base => exact hG
  | @y l _ ih =>
    intro y hy t
    have h1 := deriv_re (HH_y (Θ := cx θ) hR hy h0 l t)
    obtain ⟨y', h2, h3⟩ := ok_open hy
    have h4 : (fun s => (HH a R (cx θ) l 0 s t).re) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [lt_mem_nhds h2] with s hs using ih s (h3.mono hs.le) t
    exact (h1.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_const y (0 : ℝ))
  | @t l _ ih =>
    intro y hy t
    have h1 := deriv_re (HH_t (Θ := cx θ) hR hy h0 l t)
    have h4 : (fun s => (HH a R (cx θ) l 0 y s).re) = fun _ => 0 := funext fun s => ih y hy s
    rw [h4] at h1
    exact h1.unique (hasDerivAt_const t (0 : ℝ))

/-- The function is differentiable at zero energy. -/
theorem diff0 (hR : 0 < R) (hθ : IsHol θ) (l : List (ℂ × ℕ × ℕ)) {y : ℝ} (hy : Ok a y) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ => (HH a R (cx θ) l s y t).re) 0 := by
  obtain ⟨δ, hδ, hδ', Θ, B, h1, h2, h3⟩ := exists_ext hθ 0
  have h4 : ((0 : ℝ) : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ := mem_ball_self hδ
  have h5 := ((HH_diff hR hy hδ' h1 l t) _ h4).differentiableAt (isOpen_ball.mem_nhds h4)
  have h6 := (deriv_re h5.hasDerivAt.comp_ofReal).differentiableAt
  simpa only [HH_ext h3] using h6

theorem KK_sub (hR : 0 < R) (hθ : IsHol θ) {Θ : ℂ → ℂ} (h : ∀ s : ℝ, Θ s = θ s) (l : List (ℂ × ℕ × ℕ)) {y : ℝ} (hy : Ok a y) (t : ℝ) :
    (fun s => KK a R θ l y t s - KK 0 R θ l y t s) = Lo (fun ζ => ((1 : ℝ) : ℂ) * HH a R Θ l ζ y t + ((-1 : ℝ) : ℂ) * HH 0 R Θ l ζ y t) := by
  funext s
  have e : ∀ b, (fun s : ℝ => (HH b R Θ l s y t).re) = fun s : ℝ => (HH b R (cx θ) l s y t).re := fun b => funext fun s => by rw [HH_ext h]
  rw [Lo_add (h := fun ζ => HH a R Θ l ζ y t) (g := fun ζ => HH 0 R Θ l ζ y t) (fun _ => by rw [e]; exact diff0 hR hθ l hy t)
    (fun _ => by rw [e]; exact diff0 hR hθ l (ok_zero y) t), KK_ext h, KK_ext h]
  ring

/-- **The local statement.** -/
theorem locals (hR : 0 < R) (hθ : IsHol θ) (hG : Gate a R θ) (σ₀ : ℝ) : ∃ ρ > 0, ∀ l, Rch l → ∀ y₁, Ok a y₁ → ∀ N, ∃ C, 0 ≤ C ∧ ∀ y ≥ y₁, ∀ t, ∀ σ ∈ ball σ₀ ρ,
    AnalyticAt ℝ (KK a R θ l y t) σ ∧ |iteratedDeriv N (KK a R θ l y t) σ| ≤ C * Real.exp (|y| / 4) ∧
    |iteratedDeriv N (fun s => KK a R θ l y t s - KK 0 R θ l y t s) σ| ≤ C * (Real.exp (|y| / 4) * Real.exp (-y)) ∧
    HasDerivAt (fun t => iteratedDeriv N (KK a R θ l y t) σ) (iteratedDeriv N (KK a R θ (Dt l) y t) σ) t ∧
    (y₁ < y → HasDerivAt (fun y => iteratedDeriv N (KK a R θ l y t) σ) (iteratedDeriv N (KK a R θ (Dy l) y t) σ) y) := by
  obtain ⟨δ, hδ, hδ', Θ, B, h1, h2, h3⟩ := exists_ext hθ σ₀
  obtain ⟨ρ, hρ, c, hc, m1, m2, m3⟩ := master σ₀ hδ
  refine ⟨ρ, hρ, fun l hl y₁ hy₁ N => ?_⟩
  have re0 : ∀ l, Rch l → ∀ y, Ok a y → ∀ t, (HH a R Θ l 0 y t).re = 0 := fun l hl y hy t => by
    have := gate_all hR hG hl y hy t
    rwa [← ofReal_zero, ← HH_ext h3, ofReal_zero] at this
  have re1 : ∀ l, Rch l → ∀ y t, (HH 0 R Θ l 0 y t).re = 0 := fun l hl y t => by
    have := gate_all hR (gate_zero (θ := θ)) hl y (ok_zero y) t
    rwa [← ofReal_zero, ← HH_ext h3, ofReal_zero] at this
  -- the class
  have cls : ∀ l, Rch l → ∃ M, 0 ≤ M ∧ ∀ y ≥ y₁, ∀ t, Cl σ₀ δ (fun ζ => HH a R Θ l ζ y t) (M * Real.exp (|y| / 4)) ∧
      Cl σ₀ δ (fun ζ => ((1 : ℝ) : ℂ) * HH a R Θ l ζ y t + ((-1 : ℝ) : ℂ) * HH 0 R Θ l ζ y t) (M * Real.exp (|y| / 4) * Real.exp (-y)) := fun l hl => by
    obtain ⟨M, hM, h4⟩ := HH_bound hR hy₁ hδ' h2 l
    refine ⟨M, hM, fun y hy t => ⟨⟨HH_diff hR (hy₁.mono hy) hδ' h1 l t, fun ζ hζ => (h4 y hy t ζ hζ).1, re0 l hl y (hy₁.mono hy) t⟩, ?_, fun ζ hζ => ?_, ?_⟩⟩
    · exact ((HH_diff hR (hy₁.mono hy) hδ' h1 l t).const_mul _).add ((HH_diff hR (ok_zero y) hδ' h1 l t).const_mul _)
    · have := (h4 y hy t ζ hζ).2
      rwa [show ((1 : ℝ) : ℂ) * HH a R Θ l ζ y t + ((-1 : ℝ) : ℂ) * HH 0 R Θ l ζ y t = HH a R Θ l ζ y t - HH 0 R Θ l ζ y t by push_cast; ring]
    · rw [add_re, re_ofReal_mul, re_ofReal_mul, re0 l hl y (hy₁.mono hy) t, re1 l hl y t]; ring
  have hst : ∀ ζ ∈ ball (σ₀ : ℂ) δ, ζ ∈ St := fun ζ hζ => by
    rw [mem_ball, dist_eq_norm] at hζ
    have := (abs_im_le_norm (ζ - σ₀)).trans_lt (hζ.trans_le hδ')
    simpa [St] using this
  obtain ⟨M, hM, c0⟩ := cls l hl
  obtain ⟨M1, hM1, c1⟩ := cls _ (.t hl)
  obtain ⟨M2, hM2, c2⟩ := cls _ (.t (.t hl))
  obtain ⟨M3, hM3, c3⟩ := cls _ (.y hl)
  obtain ⟨M4, hM4, c4⟩ := cls _ (.y (.y hl))
  have wk : ∀ {h B B'}, Cl σ₀ δ h B → B ≤ B' → Cl σ₀ δ h B' := fun H h => ⟨H.diff, fun ζ hζ => (H.bd ζ hζ).trans h, H.re⟩
  refine ⟨c N * M, mul_nonneg (hc N) hM, fun y hy t σ hσ => ⟨?_, ?_, ?_, ?_, fun hy' => ?_⟩⟩
  · rw [← KK_ext h3]; exact (m1 _ _ (c0 y hy t).1 σ hσ).1
  · rw [← KK_ext h3]; exact ((m1 _ _ (c0 y hy t).1 σ hσ).2 N).trans (le_of_eq (by ring))
  · have h5 := (m1 _ _ (c0 y hy t).2 σ hσ).2 N
    have h6 : (fun s => KK a R θ l y t s - KK 0 R θ l y t s) = Lo (fun ζ => ((1 : ℝ) : ℂ) * HH a R Θ l ζ y t + ((-1 : ℝ) : ℂ) * HH 0 R Θ l ζ y t) :=
      KK_sub hR hθ h3 l (hy₁.mono hy) t
    rw [h6]; exact h5.trans (le_of_eq (by ring))
  · have h5 := m3 (fun t ζ => HH a R Θ l ζ y t) (fun t ζ => HH a R Θ (Dt l) ζ y t) t ((M + M1 + M2) * Real.exp (|y| / 4)) 1 one_pos
      (fun s _ => wk (c0 y hy _).1 (by gcongr; linarith)) (wk (c1 y hy _).1 (by gcongr; linarith)) (fun s hs ζ hζ =>
        Prod.quad (f := fun t => HH a R Θ l ζ y t) (f' := fun t => HH a R Θ (Dt l) ζ y t) (f'' := fun t => HH a R Θ (Dt (Dt l)) ζ y t) (by positivity)
          (fun s _ => HH_t hR (hy₁.mono hy) (hst ζ hζ) l _) (fun s _ => HH_t hR (hy₁.mono hy) (hst ζ hζ) _ _)
          (fun s _ => ((c2 y hy _).1.bd ζ hζ).trans (by gcongr; linarith)) hs) σ hσ N
    simpa only [KK_ext h3] using h5
  · have e1 : ∀ s, |s| < y - y₁ → y₁ ≤ y + s ∧ Real.exp (|y + s| / 4) ≤ Real.exp ((|y| + (y - y₁)) / 4) := fun s hs => by
      have := abs_lt.1 hs
      have := abs_add_le y s
      exact ⟨by linarith, by gcongr; linarith⟩
    have e2 := (e1 0 (by simpa using hy')).2
    rw [add_zero] at e2
    have h5 := m3 (fun y ζ => HH a R Θ l ζ y t) (fun y ζ => HH a R Θ (Dy l) ζ y t) y ((M + M3 + M4) * Real.exp ((|y| + (y - y₁)) / 4)) (y - y₁) (by linarith)
      (fun s hs => wk (c0 _ (e1 s hs).1 _).1 (mul_le_mul (by linarith) (e1 s hs).2 (by positivity) (by positivity)))
      (wk (c3 y hy _).1 (mul_le_mul (by linarith) e2 (by positivity) (by positivity))) (fun s hs ζ hζ =>
        Prod.quad (f := fun y => HH a R Θ l ζ y t) (f' := fun y => HH a R Θ (Dy l) ζ y t) (f'' := fun y => HH a R Θ (Dy (Dy l)) ζ y t) (by positivity)
          (fun s hs => HH_y hR (hy₁.mono (e1 s hs).1) (hst ζ hζ) l _) (fun s hs => HH_y hR (hy₁.mono (e1 s hs).1) (hst ζ hζ) _ _)
          (fun s hs => ((c4 _ (e1 s hs).1 _).1.bd ζ hζ).trans (mul_le_mul (by linarith) (e1 s hs).2 (by positivity) (by positivity))) hs) σ hσ N
    simpa only [KK_ext h3] using h5

/-- The bounds for all energies of a bounded interval. -/
theorem bounds (hR : 0 < R) (hθ : IsHol θ) (hG : Gate a R θ) {l : List (ℂ × ℕ × ℕ)} (hl : Rch l) {y₁ : ℝ} (hy₁ : Ok a y₁) (N : ℕ) (S : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ y ≥ y₁, ∀ t, ∀ σ ∈ Icc (-S) S, |iteratedDeriv N (KK a R θ l y t) σ| ≤ C * Real.exp (|y| / 4) ∧
    |iteratedDeriv N (fun s => KK a R θ l y t s - KK 0 R θ l y t s) σ| ≤ C * (Real.exp (|y| / 4) * Real.exp (-y)) := by
  refine isCompact_Icc.induction_on (p := fun A => ∃ C, 0 ≤ C ∧ ∀ y ≥ y₁, ∀ t, ∀ σ ∈ A, |iteratedDeriv N (KK a R θ l y t) σ| ≤ C * Real.exp (|y| / 4) ∧
    |iteratedDeriv N (fun s => KK a R θ l y t s - KK 0 R θ l y t s) σ| ≤ C * (Real.exp (|y| / 4) * Real.exp (-y))) ?_ ?_ ?_ ?_
  · exact ⟨0, le_rfl, fun y _ t σ h => h.elim⟩
  · rintro A B hAB ⟨C, hC, h⟩
    exact ⟨C, hC, fun y hy t σ hσ => h y hy t σ (hAB hσ)⟩
  · rintro A B ⟨C, hC, h⟩ ⟨C', hC', h'⟩
    refine ⟨C + C', by positivity, fun y hy t σ hσ => ?_⟩
    rcases hσ with hσ | hσ
    · exact ⟨(h y hy t σ hσ).1.trans (by gcongr; linarith), (h y hy t σ hσ).2.trans (by gcongr; linarith)⟩
    · exact ⟨(h' y hy t σ hσ).1.trans (by gcongr; linarith), (h' y hy t σ hσ).2.trans (by gcongr; linarith)⟩
  · intro σ₀ _
    obtain ⟨ρ, hρ, h⟩ := locals hR hθ hG σ₀
    obtain ⟨C, hC, h1⟩ := h l hl y₁ hy₁ N
    exact ⟨ball σ₀ ρ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hρ), C, hC, fun y hy t σ hσ => ⟨(h1 y hy t σ hσ).2.1, (h1 y hy t σ hσ).2.2.1⟩⟩

theorem KK_an (hR : 0 < R) (hθ : IsHol θ) (hG : Gate a R θ) {l : List (ℂ × ℕ × ℕ)} (hl : Rch l) {y : ℝ} (hy : Ok a y) (t σ : ℝ) :
    AnalyticAt ℝ (KK a R θ l y t) σ := by
  obtain ⟨ρ, hρ, h⟩ := locals hR hθ hG σ
  obtain ⟨C, hC, h1⟩ := h l hl y hy 0
  exact (h1 y le_rfl t σ (mem_ball_self hρ)).1

theorem KK_t (hR : 0 < R) (hθ : IsHol θ) (hG : Gate a R θ) {l : List (ℂ × ℕ × ℕ)} (hl : Rch l) {y : ℝ} (hy : Ok a y) (t σ : ℝ) (N : ℕ) :
    HasDerivAt (fun t => iteratedDeriv N (KK a R θ l y t) σ) (iteratedDeriv N (KK a R θ (Dt l) y t) σ) t := by
  obtain ⟨ρ, hρ, h⟩ := locals hR hθ hG σ
  obtain ⟨C, hC, h1⟩ := h l hl y hy N
  exact (h1 y le_rfl t σ (mem_ball_self hρ)).2.2.2.1

theorem KK_y (hR : 0 < R) (hθ : IsHol θ) (hG : Gate a R θ) {l : List (ℂ × ℕ × ℕ)} (hl : Rch l) {y : ℝ} (hy : Ok a y) (t σ : ℝ) (N : ℕ) :
    HasDerivAt (fun y => iteratedDeriv N (KK a R θ l y t) σ) (iteratedDeriv N (KK a R θ (Dy l) y t) σ) y := by
  obtain ⟨ρ, hρ, h⟩ := locals hR hθ hG σ
  obtain ⟨y', h2, h3⟩ := ok_open hy
  obtain ⟨C, hC, h1⟩ := h l hl y' h3 N
  exact (h1 y h2.le t σ (mem_ball_self hρ)).2.2.2.2 h2

end ZeroWaves.Fam

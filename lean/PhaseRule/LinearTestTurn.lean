/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: the half-turns at the corners `0` and `πi`
of a pair of solutions with the multipliers `μ, μ⁻¹` and the same singular coefficient at `0`.
-/
import PhaseRule.LinearTestSing
import PhaseRule.LinearTestAlg

namespace PhaseRule.LinearTest

open Complex Filter Topology Set Metric ComplexConjugate

/-- Two independent solutions with multipliers on the domain `Om`. -/
structure Pair (m n lam ρ : ℝ) (E μ μ' : ℂ) (f g : ℂ → ℂ) : Prop where
  sf : Sol Om (fun w => coeff m n lam ρ w + E) f
  sg : Sol Om (fun w => coeff m n lam ρ w + E) g
  mf : ∀ w ∈ Rp, f (w + 2 * Real.pi * I) = μ * f w
  mg : ∀ w ∈ Rp, g (w + 2 * Real.pi * I) = μ' * g w
  wr : ∀ w ∈ Om, wr f g w ≠ 0

variable {m n lam ρ : ℝ} {E μ μ' : ℂ} {f g : ℂ → ℂ}

theorem neg_mem_Up {w : ℂ} (hw : w ∈ Lo) : -w ∈ Up :=
  show 0 < (-w).im ∧ (-w).im < Real.pi by rw [neg_im]; exact ⟨by linarith [hw.2], by linarith [hw.1]⟩

theorem add_pi_mem_Up {w : ℂ} (hw : w ∈ Lo) : w + Real.pi * I ∈ Up :=
  show 0 < (w + Real.pi * I).im ∧ (w + Real.pi * I).im < Real.pi by simp; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

theorem sub_pi_mem_Lo {w : ℂ} (hw : w ∈ Up) : w - Real.pi * I ∈ Lo :=
  show -Real.pi < (w - Real.pi * I).im ∧ (w - Real.pi * I).im < 0 by simp; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

theorem add_pi_mem_Rp {w : ℂ} : w + Real.pi * I ∈ Rp ↔ w ∈ Rp := by simp [Rp]
theorem sub_pi_mem_Rp {w : ℂ} : w - Real.pi * I ∈ Rp ↔ w ∈ Rp := by simp [Rp]

theorem Sol.turn {q y : ℂ → ℂ} (hy : Sol Om q y) (he : ∀ w, q (-w) = q w) : Sol Lo q fun w => y (-w) :=
  (hy.neg.mono fun _ hw => Up_sub (neg_mem_Up hw)).congr_coeff fun w _ => he w

/-- The half-turn at the corner `w = 0`. -/
theorem Pair.turn_first (P : Pair m n lam ρ E μ μ' f g) {Y : ℂ → ℂ} {a α : ℂ} (hα : α ^ 2 = -1) (hY : EqOn (fun w => f w - g w) (fun w => a * Y w) Om)
    (hT : ∀ w ∈ Lo, Y (-w) = α * Y w) : ∃ h : ℂ, ∀ w ∈ Lo, f (-w) = α * ((1 + h) * f w - h * g w) ∧ g (-w) = α * (h * f w + (1 - h) * g w) := by
  have hq := (differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)).mono Lo_sub
  have he : ∀ w, (fun w => coeff m n lam ρ w + E) (-w) = (fun w => coeff m n lam ρ w + E) w := fun w => by simp only [coeff_neg]
  have hf := P.sf.mono Lo_sub
  have hg := P.sg.mono Lo_sub
  have h0 := lo_pt.2
  obtain ⟨A, B, h1⟩ := hf.exists_comb hg (P.sf.turn he) isOpen_Lo convex_Lo.isPreconnected hq h0 (P.wr _ (Lo_sub h0))
  obtain ⟨C, D, h2⟩ := hf.exists_comb hg (P.sg.turn he) isOpen_Lo convex_Lo.isPreconnected hq h0 (P.wr _ (Lo_sub h0))
  have hdet : A * D - B * C = -1 := by
    have h3 := wr_comb hf hg isOpen_Lo h1 h2 h0
    have h4 : LinearTest.wr (fun w => f (-w)) (fun w => g (-w)) (1 - Real.pi / 2 * I) = -LinearTest.wr f g (-(1 - Real.pi / 2 * I)) := by
      simp only [LinearTest.wr, deriv_comp_neg]; ring
    rw [h4, P.sf.wr_const P.sg isOpen_Om preconnected_Om (Up_sub (neg_mem_Up h0)) (Lo_sub h0)] at h3
    exact mul_right_cancel₀ (P.wr _ (Lo_sub h0)) (by linear_combination -h3)
  obtain ⟨e1, e2⟩ : A - C = α ∧ B - D = -α := by
    refine comb_unique hf hg isOpen_Lo h0 (P.wr _ (Lo_sub h0)) fun w hw => ?_
    have h3 := hY (Up_sub (neg_mem_Up hw))
    have h4 := hY (Lo_sub hw)
    have h5 := h1 hw
    have h6 := h2 hw
    simp only at h3 h4 h5 h6 ⊢
    rw [hT w hw] at h3
    linear_combination h3 - α * h4 - h5 + h6
  have hα0 : α ≠ 0 := fun h => by rw [h] at hα; norm_num at hα
  have e3 : D = α - C := by
    refine mul_left_cancel₀ hα0 ?_
    have : A = α + C := by linear_combination e1
    have : B = D - α := by linear_combination e2
    subst_vars
    linear_combination hdet - hα
  refine ⟨C / α, fun w hw => ⟨?_, ?_⟩⟩
  · have h5 := h1 hw
    simp only at h5
    rw [h5, show A = α + C by linear_combination e1, show B = -C by linear_combination e2 + e3]
    field_simp; ring
  · have h5 := h2 hw
    simp only at h5
    rw [h5, e3]
    field_simp

/-- The pair in the coordinate of the second corner: `f♯(ζ) = f(ζ + πi)` below and `μ f(ζ - πi)` above. -/
theorem exists_sharp {μ : ℂ} (hf : Sol Om (fun w => coeff m n lam ρ w + E) f) (hm : ∀ w ∈ Rp, f (w + 2 * Real.pi * I) = μ * f w) :
    ∃ F, Sol Om (fun w => coeff n m (-lam) ρ w + E) F ∧ (∀ w ∈ Rp ∪ Lo, F w = f (w + Real.pi * I)) ∧ ∀ w ∈ Rp ∪ Up, F w = μ * f (w - Real.pi * I) := by
  have hq := differentiableOn_coeff (m := n) (n := m) (lam := -lam) (ρ := ρ) (E := E)
  have s1 : ∀ Ω : Set ℂ, (∀ w ∈ Ω, w + Real.pi * I ∈ Om) → Sol Ω (fun w => coeff n m (-lam) ρ w + E) fun w => f (w + Real.pi * I) := fun Ω h =>
    ((hf.shift (Real.pi * I)).mono h).congr_coeff fun w _ => by rw [coeff_pi]
  have s2 : ∀ Ω : Set ℂ, IsOpen Ω → (∀ w ∈ Ω, w - Real.pi * I ∈ Om) → Sol Ω (fun w => coeff n m (-lam) ρ w + E) fun w => μ * f (w - Real.pi * I) := by
    intro Ω hΩ h
    have h3 : Sol Ω (fun w => coeff n m (-lam) ρ w + E) fun w => f (w - Real.pi * I) :=
      ((hf.shift (-(Real.pi * I))).mono h).congr_coeff fun w _ => by
        have := coeff_pi (m := n) (n := m) (lam := -lam) (ρ := ρ) (w + -(Real.pi * I))
        rw [neg_add_cancel_right, neg_neg] at this
        simp only [this]
    simpa using h3.comb h3 hΩ μ 0
  have e : ∀ w ∈ Rp, f (w + Real.pi * I) = μ * f (w - Real.pi * I) := fun w hw => by
    rw [← hm _ (sub_pi_mem_Rp.2 hw)]; ring_nf
  obtain ⟨F, a1, a2, a3⟩ := exists_extension hq (s1 Rp fun w hw => Rp_sub (add_pi_mem_Rp.2 hw))
  refine ⟨F, a1, fun w hw => ?_, fun w hw => ?_⟩
  · rcases hw with hw | hw
    · exact a2 hw
    · exact (a1.mono Lo_sub).eqOn_of_open (s1 Lo fun w hw => Up_sub (add_pi_mem_Up hw)) isOpen_Lo convex_Lo.isPreconnected (hq.mono Lo_sub)
        (isOpen_Rp.inter isOpen_Lo) inter_subset_right ⟨_, lo_pt⟩ (fun w hw => a2 hw.1) hw
  · rcases hw with hw | hw
    · rw [← e w hw]; exact a2 hw
    · exact (a1.mono Up_sub).eqOn_of_open (s2 Up isOpen_Up fun w hw => Lo_sub (sub_pi_mem_Lo hw)) isOpen_Up convex_Up.isPreconnected
        (hq.mono Up_sub) (isOpen_Rp.inter isOpen_Up) inter_subset_right ⟨_, up_pt⟩ (fun w hw => by simp only [← e w hw.1]; exact a2 hw.1) hw

/-- The regular solution at the second corner is a combination with a real ratio, and the parameter of the first half-turn is real. -/
theorem Pair.second (P : Pair m n lam ρ E μ μ' f g) {F G Y : ℂ → ℂ} {α β h ω : ℂ} {s t e : ℝ}
    (hT : ∀ w ∈ Lo, f (-w) = α * ((1 + h) * f w - h * g w) ∧ g (-w) = α * (h * f w + (1 - h) * g w))
    (hF : Sol Om (fun w => coeff n m (-lam) ρ w + E) F) (hF1 : ∀ w ∈ Rp ∪ Lo, F w = f (w + Real.pi * I))
    (hF2 : ∀ w ∈ Rp ∪ Up, F w = μ * f (w - Real.pi * I)) (hG : Sol Om (fun w => coeff n m (-lam) ρ w + E) G)
    (hG1 : ∀ w ∈ Rp ∪ Lo, G w = g (w + Real.pi * I)) (hG2 : ∀ w ∈ Rp ∪ Up, G w = μ' * g (w - Real.pi * I))
    (hY : Sol Om (fun w => coeff n m (-lam) ρ w + E) Y) (hY0 : ∃ w ∈ Om, Y w ≠ 0) (hYT : ∀ w ∈ Lo, Y (-w) = β * Y w)
    (hω : ω ≠ 0) (hμ : μ = ω * s) (hμ' : μ * μ' = 1) (hωe : (e : ℂ) * ω ^ 2 = 1) (hαβ : α * β = ω * t)
    (hs : s ≠ 0) (hs1 : s ^ 2 ≠ 1) (ht : t ^ 2 = 1) (he : e ^ 2 = 1) :
    h.im = 0 ∧ ∃ a₁ a₂ : ℂ, (a₁ * conj a₂).im = 0 ∧ (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧ EqOn Y (fun w => a₁ * F w + a₂ * G w) Om := by
  have hq := differentiableOn_coeff (m := n) (n := m) (lam := -lam) (ρ := ρ) (E := E)
  have h0 := lo_pt.2
  have hW : LinearTest.wr F G (1 - Real.pi / 2 * I) ≠ 0 := by
    have h1 := deriv_eqOn isOpen_Lo (fun w hw => hF1 w (Or.inr hw)) h0
    have h2 := deriv_eqOn isOpen_Lo (fun w hw => hG1 w (Or.inr hw)) h0
    simp only [deriv_comp_add_const] at h1 h2
    unfold LinearTest.wr
    rw [h1, h2, hF1 _ (Or.inr h0), hG1 _ (Or.inr h0)]
    exact P.wr _ (Up_sub (add_pi_mem_Up h0))
  obtain ⟨a₁, a₂, hab⟩ := hF.exists_comb hG hY isOpen_Om preconnected_Om hq (Lo_sub h0) hW
  have hne : a₁ ≠ 0 ∨ a₂ ≠ 0 := by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    obtain ⟨w, hw, h3⟩ := hY0
    refine h3 ((hab hw).trans ?_)
    rw [not_not.1 h1, not_not.1 h2]; ring
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have hμ2 : μ' = e * ω / s := by
    rw [hμ] at hμ'
    rw [eq_div_iff hsC]
    refine mul_left_cancel₀ hω ?_
    linear_combination hμ' - hωe
  -- the half-turn at the second corner
  have hFT : ∀ w ∈ Lo, α * F (-w) = -(α ^ 2) * 0 + μ * ((1 - h) * F w + h * G w) ∧ α * G (-w) = μ' * (-h * F w + (1 + h) * G w) := fun w hw => by
    have h1 : -(w + Real.pi * I) ∈ Lo := by
      have := sub_pi_mem_Lo (neg_mem_Up hw)
      rwa [show -w - Real.pi * I = -(w + Real.pi * I) by ring] at this
    obtain ⟨h2, h3⟩ := hT _ h1
    rw [neg_neg, ← hF1 w (Or.inr hw)] at h2
    rw [neg_neg, ← hG1 w (Or.inr hw)] at h3
    rw [hF2 _ (Or.inr (neg_mem_Up hw)), hG2 _ (Or.inr (neg_mem_Up hw)), show -w - Real.pi * I = -(w + Real.pi * I) by ring, h2, h3]
    constructor <;> ring
  obtain ⟨e1, e2⟩ : a₁ * μ * (1 - h) - a₂ * μ' * h = α * β * a₁ ∧ a₁ * μ * h + a₂ * μ' * (1 + h) = α * β * a₂ := by
    refine comb_unique (hF.mono Lo_sub) (hG.mono Lo_sub) isOpen_Lo h0 hW fun w hw => ?_
    have h1 := hab (Up_sub (neg_mem_Up hw))
    have h2 := hab (Lo_sub hw)
    obtain ⟨h3, h4⟩ := hFT w hw
    simp only at h1 h2 ⊢
    rw [hYT w hw] at h1
    linear_combination -a₁ * h3 - a₂ * h4 - α * h1 + α * β * h2
  rw [hαβ, hμ, hμ2] at e1 e2
  have r1 : a₁ * (s * (1 - h)) - a₂ * (e / s * h) = t * a₁ := mul_left_cancel₀ hω (by linear_combination e1)
  have r2 : a₁ * (s * h) + a₂ * (e / s * (1 + h)) = t * a₂ := mul_left_cancel₀ hω (by linear_combination e2)
  obtain ⟨r3, r4⟩ := real_ratio hs hs1 ht he hne r1 r2
  exact ⟨r3, a₁, a₂, r4, hne, hab⟩

end PhaseRule.LinearTest

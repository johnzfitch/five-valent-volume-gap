/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the growing coefficient and the mean of an exact solution on the right side
to first order in `ρ`, with an explicit bound for the rest.
-/
import HearingSpins.ExpLeft

namespace HearingSpins.ExpRight

open Complex Filter Topology Set PhaseRule PhaseRule.Connection ExpForm ExpLeft

/-- The points of the right side, with weights. -/
def SR (k s a : ℝ) : Set (ℂ × ℝ × ℝ) :=
  {x | (x.1 ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) a ∧ x.2 = (1, 1)) ∨
    ∃ t : ℝ, a ≤ t ∧ x = ((t : ℂ), Real.exp (ph k t), 2 * Real.exp (ps k t))}

/-- The bounds at infinity, as in `ExpEnd.right_end`. -/
def RightEnd (k M a C : ℝ) : Prop := ∀ (q h u : ℂ → ℂ) (A : ℝ), 0 ≤ A → RightRest k M q → FSol q h u →
    (∀ t : ℝ, a ≤ t → ‖h t‖ * Real.exp (ph k t) ≤ A * (2 * Real.exp (ps k t))) →
    (∀ t : ℝ, a ≤ t → ‖u t‖ * Real.exp (ph k t) ≤ C * (dat u a + A) * (2 * Real.exp (ps k t)) ∧
      ‖Complex.exp (-t) * deriv u t‖ * Real.exp (ph k t) ≤ C * (dat u a + A) * (2 * Real.exp (ps k t))) ∧
    ∃ l, Tendsto (bR k u) atTop (𝓝 l) ∧ ‖l‖ ≤ C * (dat u a + A)

/-- The forcing term on the right. -/
noncomputable def hR (m n lam ρ : ℝ) (δ b e : ℂ) (F : ℂ → ℂ) : ℂ → ℂ := fun w =>
  -((r2 m n lam ρ (exp (-w)) + δ) * (F w + ρ * gR b F w) + (ρ : ℂ) ^ 2 * (((m ^ 2 - n ^ 2) * exp (-w) + e) * gR b F w))

theorem seg_re {s a : ℝ} (hs : 1 ≤ s) (ha : 1 ≤ a) {w : ℂ} (hw : w ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) a) : 1 ≤ w.re ∧ w.re ≤ s + a := by
  rcases hw with hw | hw
  · rw [segment_eq_image'] at hw
    obtain ⟨t, -, rfl⟩ := hw
    simp [per_re]; constructor <;> linarith
  · rw [segment_eq_image'] at hw
    obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hw
    simp only [add_re, ofReal_re, real_smul, mul_re, ofReal_im, zero_mul, sub_zero, sub_re]
    constructor <;> nlinarith

theorem seg_bound {m n lam M s a : ℝ} (hs : 1 ≤ s) (ha : 1 ≤ a) {ρ : ℝ} {E : ℂ}
    (h : ∀ w : ℂ, 1 ≤ w.re → ‖qR m n lam ρ E w‖ ≤ M + ‖exp w‖ ^ 2 + |lam| * ‖exp w‖) :
    ∀ w ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) a, ‖qR m n lam ρ E w‖ ≤ M + Real.exp (s + a) ^ 2 + |lam| * Real.exp (s + a) := fun w hw => by
  obtain ⟨h1, h2⟩ := seg_re hs ha hw
  have h3 : ‖exp w‖ ≤ Real.exp (s + a) := by rw [norm_exp]; exact Real.exp_le_exp.2 h2
  exact (h w h1).trans (by gcongr)

/-- The bound for the forcing term on the right. -/
theorem right_forcing (m n lam Λ : ℝ) {s a C₁ M : ℝ} (hs : 1 ≤ s) (ha : 1 ≤ a) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M)
    (hrest : ∀ E : ℂ, ‖E‖ ≤ Λ → RightRest (lam / 2) M (qR m n lam 0 E))
    (hrest' : ∀ E : ℂ, ‖E‖ ≤ Λ → ∀ w : ℂ, 1 ≤ w.re → ‖qR m n lam 0 E w‖ ≤ M + ‖exp w‖ ^ 2 + |lam| * ‖exp w‖)
    (hend : RightEnd (lam / 2) M a C₁) : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (ρ : ℝ) (δ b e E₀ : ℂ) (F : ℂ → ℂ), 0 ≤ ρ → ρ ≤ 1 → ‖E₀‖ ≤ Λ → Sol (qR m n lam 0 E₀) F →
      (∃ l, Tendsto (bR (lam / 2) F) atTop (𝓝 l)) ∧ Wb (SR (lam / 2) s a) (hR m n lam ρ δ b e F) (K₀ * (errX ρ δ b e * dat F s)) := by
  have hs0 : 0 < s := by linarith
  have ha0 : 0 < a := by linarith
  have hsm : (s : ℂ) ∈ RH := real_mem hs0
  set k := lam / 2 with hk
  obtain ⟨K, hK0, hr2⟩ := r2_le m n lam
  have hzero : ∀ t : ℝ, a ≤ t → ‖(0 : ℂ → ℂ) t‖ * Real.exp (ph k t) ≤ 0 * (2 * Real.exp (ps k t)) := fun t _ => by simp
  set C₂ := M + Real.exp (s + a) ^ 2 + |lam| * Real.exp (s + a) with hC₂d
  have hC₂ : 0 ≤ C₂ := by positivity
  set G₁ := gc (2 * Real.pi) C₂ + gc ‖(a : ℂ) - s‖ C₂ with hG₁
  have hg1 : 1 ≤ gc (2 * Real.pi) C₂ := one_le_gc (by positivity) hC₂
  have hg2 : 1 ≤ gc ‖(a : ℂ) - s‖ C₂ := one_le_gc (norm_nonneg _) hC₂
  set c := 1 + |m ^ 2 - n ^ 2| + K with hc
  have hc1 : 1 ≤ c := by linarith [abs_nonneg (m ^ 2 - n ^ 2)]
  set D₁ := G₁ + C₁ * G₁ with hD₁
  have hG₁0 : 0 ≤ G₁ := by linarith
  have hD₁0 : 0 ≤ D₁ := by positivity
  refine ⟨2 * c * (1 + c) * D₁, by positivity, ?_⟩
  intro ρ δ b e E₀ F h0 h1 hE₀ hF
  set D := dat F s
  have hD0 : 0 ≤ D := dat_nonneg _ _
  set S := SR k s a with hS
  have hSn : ∀ x ∈ S, 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 := by
    rintro x (⟨-, hx⟩ | ⟨t, -, rfl⟩)
    · rw [hx]; exact ⟨zero_le_one, zero_le_one⟩
    · exact ⟨(Real.exp_pos _).le, by positivity⟩
  have hhalf : ∀ x ∈ S, ‖exp (-x.1)‖ ≤ 1 / 2 := by
    rintro x (⟨hx, -⟩ | ⟨t, ht, rfl⟩)
    · exact expneg_half (seg_re hs ha hx).1
    · exact expneg_half (by rw [ofReal_re]; linarith)
  have hqK := seg_bound hs ha (hrest' E₀ hE₀)
  have hdatK : ∀ w ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) a, dat F w ≤ G₁ * D := by
    rintro w (hw | hw)
    · have := sol_bound hF hsm (per_mem hsm) hC₂ (fun w hw => hqK w (Or.inl hw)) hw
      rw [add_sub_cancel_left, norm_per] at this
      exact this.trans (by gcongr; linarith)
    · have := sol_bound hF hsm (real_mem ha0) hC₂ (fun w hw => hqK w (Or.inr hw)) hw
      exact this.trans (by gcongr; linarith)
  obtain ⟨hFe, l, hl, -⟩ := hend _ _ F 0 le_rfl (hrest E₀ hE₀) hF.fsol hzero
  have hdx : C₁ * (dat F a + 0) ≤ D₁ * D := by
    have := hdatK a (Or.inr (right_mem_segment ℝ _ _))
    have h3 : 0 ≤ G₁ * D := by positivity
    calc _ ≤ C₁ * (G₁ * D) := by rw [add_zero]; gcongr
      _ ≤ _ := by rw [hD₁, add_mul]; linarith
  have hKD : G₁ * D ≤ D₁ * D := by
    have : 0 ≤ C₁ * G₁ * D := by positivity
    rw [hD₁, add_mul]; linarith
  refine ⟨⟨l, hl⟩, ?_⟩
  have hbd := forcing_bound (S := S) hSn (F := F) (B₀ := fun w => exp (-w)) (B₁ := fun w => -exp (-w)) (q₁ := fun w => (m ^ 2 - n ^ 2) * exp (-w))
    (r := fun w => r2 m n lam ρ (exp (-w)) + δ) (D := D₁ * D) (c := c) (b := b) (e := e) (δ := δ) h0 hc1
    (by positivity) (by
      rintro x (⟨hx, hx'⟩ | ⟨t, ht, rfl⟩)
      · rw [hx', mul_one, mul_one]
        exact ((norm_le_dat F x.1).trans (hdatK _ hx)).trans hKD
      · exact (hFe t ht).1.trans (mul_le_mul_of_nonneg_right hdx (by positivity)))
    (by
      intro x hxS
      have hh := hhalf x hxS
      rcases hxS with ⟨hx, hx'⟩ | ⟨t, ht, rfl⟩
      · rw [hx', mul_one, mul_one, norm_mul]
        have k1 := ((norm_deriv_le_dat F x.1).trans (hdatK _ hx)).trans hKD
        calc _ ≤ 1 * (D₁ * D) := mul_le_mul (by linarith) k1 (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      · exact (hFe t ht).2.trans (mul_le_mul_of_nonneg_right hdx (by positivity)))
    (fun x hx => by rw [norm_neg]; linarith [hhalf x hx])
    (fun x hx => by
      have e1 : ((m : ℂ) ^ 2 - (n : ℂ) ^ 2) = ((m ^ 2 - n ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [norm_mul, e1, norm_real, Real.norm_eq_abs]
      have := hhalf x hx
      have h5 := abs_nonneg (m ^ 2 - n ^ 2)
      nlinarith)
    (fun x hx => by
      refine (norm_add_le _ _).trans ?_
      have k1 := hr2 ρ _ h0 h1 (hhalf x hx)
      have k2 : K * ρ ^ 2 ≤ c * ρ ^ 2 := by gcongr; linarith [abs_nonneg (m ^ 2 - n ^ 2)]
      have k3 : ‖δ‖ ≤ c * ‖δ‖ := le_mul_of_one_le_left (norm_nonneg _) hc1
      rw [mul_add]; linarith)
  have e1 : 2 * c * (1 + c) * D₁ * (errX ρ δ b e * D) = 2 * c * (1 + c) * errX ρ δ b e * (D₁ * D) := by ring
  have e2 : gR b F = form (fun w => b * exp (-w)) (fun w => b * -exp (-w)) F := by funext w; simp only [gR, form]; ring
  rw [e1]
  unfold hR
  rw [e2]
  exact hbd

/-- **The right side to first order.** -/
theorem right_second (m : ℕ) (n lam Z Λ : ℝ) {s : ℝ} (hs1 : 1 ≤ s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ) (E σ : ℂ) (f g : ℂ → ℂ) (β : ℂ), 0 ≤ ρ → ρ ≤ 1 →
    ‖E‖ ≤ Λ → ‖σ ^ 2 / 4‖ ≤ Λ → ‖σ‖ ≤ Z → σ.im ≠ 0 → σ ^ 2 - 1 ≠ 0 → Sol (qR m n lam ρ E) f → Sol (qR m n lam ρ E) g → HasMultiplier (mu σ) f →
    HasMultiplier (mu (-σ)) g → (f s, deriv f s) ≠ 0 → (g s, deriv g s) ≠ 0 → GrowsLike lam 1 f β →
    ∃ a : ℂ, ‖a * β - gz (lam / 2) σ * (1 + ρ * (br m n σ / 8))‖ ≤
        C * (errX ρ (E - σ ^ 2 / 4 - ρ * e1 m n lam σ) (br m n σ) (e1 m n lam σ) * dat (ks (lam / 2) σ) s / ‖mu σ - mu (-σ)‖) ∧
      ‖a * mean σ f s - (1 + ρ * (br m n σ * (σ + 3) / 2 * (lam / 16 / (1 + σ))))‖ ≤
        C * (errX ρ (E - σ ^ 2 / 4 - ρ * e1 m n lam σ) (br m n σ) (e1 m n lam σ) * dat (ks (lam / 2) σ) s / ‖mu σ - mu (-σ)‖) := by
  obtain ⟨M, hM, hrest⟩ := qR_bounds m n lam Λ
  obtain ⟨a, C₁, ha1, hC₁, hend⟩ := ExpEnd.right_end (lam / 2) hM
  have hs : 0 < s := by linarith
  have ha0 : 0 < a := by linarith
  have hzero : ∀ t : ℝ, a ≤ t → ‖(0 : ℂ → ℂ) t‖ * Real.exp (ph (lam / 2) t) ≤ 0 * (2 * Real.exp (ps (lam / 2) t)) := fun t _ => by simp
  have hC₂ : 0 ≤ M + Real.exp (s + a) ^ 2 + |lam| * Real.exp (s + a) := by positivity
  obtain ⟨C, hC, hside⟩ := ExpSide.forced_side (q := qR m n lam) (Coef := GrowsLike lam 1) (Z := Z) (Λ := Λ)
    (End := fun h A => ∀ t : ℝ, a ≤ t → ‖h t‖ * Real.exp (ph (lam / 2) t) ≤ A * (2 * Real.exp (ps (lam / 2) t))) hs ha0 hC₁ hC₂
    (fun ρ E h0 h1 => qR_diff m n lam h0 h1 E) (fun ρ E h0 h1 hE => seg_bound hs1 ha1 (hrest ρ E h0 h1 hE).2.1) (fun h A hh t ht => by rw [norm_neg]; exact hh t ht)
    (fun ρ E f h0 h1 hE hf => by
      obtain ⟨-, l, hl, -⟩ := hend _ _ f 0 le_rfl (hrest ρ E h0 h1 hE).1 hf.fsol hzero
      exact ⟨_, right_growing lam hf.fsol hl⟩)
    (fun f f₁ a β β₁ β' h h₁ h' => by
      refine grows_unique h' (((Tendsto.const_mul a h).sub h₁).congr fun x => ?_)
      simp only [mul_div_assoc, sub_div])
    (fun ρ E h u A h0 h1 hE hA hu hh => by
      obtain ⟨-, l, hl, hl'⟩ := hend _ _ u A hA (hrest ρ E h0 h1 hE).1 hu hh
      exact ⟨_, right_growing lam hu hl, hl'⟩)
  obtain ⟨K₀, hK₀, hforce⟩ := right_forcing m n lam Λ hs1 ha1 hC₁ hM (fun E hE => (hrest 0 E le_rfl zero_le_one hE).1)
    (fun E hE => (hrest 0 E le_rfl zero_le_one hE).2.1) hend
  refine ⟨C * K₀, by positivity, ?_⟩
  intro ρ E σ f g β h0 h1 hE hE₀ hσZ hσ hσ1 hf hg hμ hν hf0 hg0 hβ
  obtain ⟨hF, hFm, hF1, hβ₀⟩ := (right_model m n lam).1 σ hσ
  have hmG := ExpMeanR.mean_gR m n lam hσ (br m n σ) hs
  set F := ks (lam / 2) σ with hFd
  set b := br m n σ
  set e := e1 m n lam σ
  set δ := E - σ ^ 2 / 4 - ρ * e with hδ
  set D := dat F s
  have hD0 : 0 ≤ D := dat_nonneg _ _
  obtain ⟨⟨l, hl⟩, hbd⟩ := hforce ρ δ b e _ F h0 h1 hE₀ hF
  have hG := right_eq m n lam hσ1 hF
  have hpert : FSol (qR m n lam ρ E) (hR m n lam ρ δ b e F) (fun w => F w + ρ * gR b F w) :=
    perturbed (q := qR m n lam ρ E) (r := fun w => r2 m n lam ρ (exp (-w)) + δ) (ρ := (ρ : ℂ)) (q₁ := fun w => (m ^ 2 - n ^ 2) * exp (-w)) hF hG (fun w _ => qR_split m n lam ρ E e w σ)
  have hGm := ExpMeanR.gR_mult (b := b) hFm
  have hGd := ExpMeanR.gR_diff b hF
  set A := K₀ * (errX ρ δ b e * D) with hAd
  have hA0 : 0 ≤ A := by have := errX_nonneg h0 δ b e; positivity
  have hle : gz (lam / 2) σ = l := grows_unique hβ₀ (right_growing lam hF.fsol hl)
  have hβG := ExpEnd.gR_grows lam hF (b := b) hl
  rw [← hle] at hβG
  have hh1 : ∀ w ∈ segment ℝ (s : ℂ) (s + per) ∪ segment ℝ (s : ℂ) a, ‖hR m n lam ρ δ b e F w‖ ≤ A := fun w hw => by
    have := hbd (w, 1, 1) (Or.inl ⟨hw, rfl⟩)
    rwa [mul_one, mul_one] at this
  have hh2 : ∀ t : ℝ, a ≤ t → ‖hR m n lam ρ δ b e F t‖ * Real.exp (ph (lam / 2) t) ≤ A * (2 * Real.exp (ps (lam / 2) t)) :=
    fun t ht => hbd (_, _, _) (Or.inr ⟨t, ht, rfl⟩)
  have hmu : HasMultiplier (mu σ) (fun w => F w + ρ * gR b F w) := fun w hw => by
    have a1 := hFm w hw
    have a2 := hGm w hw
    simp only at a1 a2 ⊢
    rw [a1, a2]; ring
  have hsg : GrowsLike lam 1 (fun w => F w + ρ * gR b F w) (gz (lam / 2) σ * (1 + ρ * (b / 8))) := by
    refine ((hβ₀.add (Tendsto.const_mul (ρ : ℂ) hβG)).congr (fun x => ?_)).trans_eq ?_
    · rw [← mul_div_assoc, add_div]
    · congr 1; ring
  obtain ⟨a', β', k1, k2, k3⟩ := hside ρ E σ f g _ _ A _ h0 h1 hE hσZ hf hg hpert hμ hν hmu (mu_ne hσ) hf0 hg0 hA0 hh1 hh2 hsg
  have hm1 : mean σ (fun w => F w + ρ * gR b F w) s = 1 + ρ * (b * (σ + 3) / 2 * (lam / 16 / (1 + σ))) := by
    have e1 := ExpMean.mean_comb hF.1 hGd σ 1 ρ hs
    rw [hmG, hF1 s hs, one_mul] at e1
    simpa only [one_mul] using e1
  rw [grows_unique k1 hβ] at k2
  rw [hm1] at k3
  have hfin : C * (A / ‖mu σ - mu (-σ)‖) = C * K₀ * (errX ρ δ b e * D / ‖mu σ - mu (-σ)‖) := by rw [hAd]; ring
  rw [hfin] at k2 k3
  exact ⟨a', k2, k3⟩

end HearingSpins.ExpRight

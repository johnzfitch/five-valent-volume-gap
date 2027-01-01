/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: Green's identity of a singular pair of the cut operator with an exact pair `(φ, ψ)` of one end
problem at the same `σ`. A cutoff `χ` in `s` localises to one side of the junction.
-/
import LevelCrossing.ThirdGreen

namespace LevelCrossing.ThirdMode

open HalfStrip HalfStrip.Tail Set Filter Topology MeasureTheory PhaseRule.LinearTest ThirdPot ThirdProf ThirdGreen

/-- A pair of functions with `2 φ_{st} + U φ = σ ψ`, `2 ψ_{st} + U ψ = σ φ` and the conditions at `t = 0` and `t = π`. -/
structure Mode (U : ℝ × ℝ → ℝ) (σ : ℝ) (φ ψ φs ψs φt ψt : ℝ × ℝ → ℝ) : Prop where
  dF : ∀ p ∈ Dm, HasDerivAt (fun s => φ (s, p.2)) (φs p) p.1
  dG : ∀ p ∈ Dm, HasDerivAt (fun s => ψ (s, p.2)) (ψs p) p.1
  dFt : ∀ p ∈ Dm, HasDerivAt (fun t => φs (p.1, t)) ((σ * ψ p - U p * φ p) / 2) p.2
  dGt : ∀ p ∈ Dm, HasDerivAt (fun t => ψs (p.1, t)) ((σ * φ p - U p * ψ p) / 2) p.2
  tF : ∀ p ∈ Dm, HasDerivAt (fun t => φ (p.1, t)) (φt p) p.2
  tG : ∀ p ∈ Dm, HasDerivAt (fun t => ψ (p.1, t)) (ψt p) p.2
  cF : ContinuousOn φ Dm
  cG : ContinuousOn ψ Dm
  cFs : ContinuousOn φs Dm
  cGs : ContinuousOn ψs Dm
  cFt : ContinuousOn φt Dm
  cGt : ContinuousOn ψt Dm
  low : ∀ s, 0 ≤ s → φ (s, 0) = 0
  free : ∀ s, 0 < s → ψ (s, Real.pi) = 0

/-- The conditions on the end `s = 0`. -/
structure LeftEnd (φ ψ : ℝ × ℝ → ℝ) : Prop where
  left : ∀ t ∈ Icc 0 Real.pi, φ (0, t) = 0
  corner : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧ ∀ p ∈ Dm,
    (dist p (0, 0) ≤ r → |φ p| ≤ C * dist p (0, 0) ^ (1 / 2 : ℝ) ∧ |ψ p| ≤ C * dist p (0, 0) ^ (1 / 2 : ℝ)) ∧
    (dist p (0, Real.pi) ≤ r → |φ p| ≤ C * dist p (0, Real.pi) ^ (1 / 2 : ℝ) ∧ |ψ p| ≤ C * dist p (0, Real.pi) ^ (1 / 2 : ℝ))

/-- The condition at infinity. -/
def RightEnd (φ ψ : ℝ × ℝ → ℝ) : Prop := ∃ C X : ℝ, ∀ p ∈ closedStrip, X ≤ p.1 → |φ p| ≤ C * Real.exp (-p.1) ∧ |ψ p| ≤ C * Real.exp (-p.1)

variable {L σ : ℝ} {F G : H} {U φ ψ φs ψs φt ψt : ℝ × ℝ → ℝ} {χ η : ℝ → ℝ}

theorem side_zero {p : ℝ × ℝ} (hp : p ∈ Dm) (h : p ∉ strip) : Real.sinh p.1 * Real.sin p.2 = 0 := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hp
  rcases (show (0 : ℝ) ≤ p.1 from h1).eq_or_lt with h4 | h4
  · rw [← h4]; simp
  rcases h2.eq_or_lt with h5 | h5
  · rw [← h5]; simp
  rcases h3.eq_or_lt with h6 | h6
  · rw [h6]; simp
  · exact absurd ⟨h4, h5, h6⟩ h

theorem pot_diff (hL : 11.3525 ≤ L) {p : ℝ × ℝ} (hp : p ∈ Dm) : |potT L p - cutV L p| ≤ 5 / 2 * Real.exp (-L / 2) := by
  by_cases h : p ∈ strip
  · rw [abs_sub_comm]; exact cut_bound hL h
  · have h1 := side_zero hp h
    have h2 : potT L p = 0 := by rw [potT_eq, h1]; ring
    have h3 : cutV L p = 0 := by
      unfold cutV
      split_ifs with h4
      · rw [potL_eq, h1]; ring
      · have h5 : 0 < p.1 := lt_of_lt_of_le (by unfold jun; linarith) (not_lt.1 h4)
        have h6 : Real.sin p.2 = 0 := (mul_eq_zero.1 h1).resolve_left (Real.sinh_pos_iff.2 h5).ne'
        rw [potR, h6]; ring
    rw [h2, h3]; simp; positivity

theorem cont_strip_fn {f : ℝ → ℝ} (hf : Continuous f) (S : Set (ℝ × ℝ)) : ContinuousOn (fun p : ℝ × ℝ => f p.1) S := (hf.comp continuous_fst).continuousOn

/-- The localised pair has the data of `ThirdProf`. -/
theorem data (hL : 11.3525 ≤ L) (M : Mode U σ φ ψ φs ψs φt ψt) (hU : ∀ p ∈ Dm, χ p.1 ≠ 0 → cutV L p = U p) (cU : ContinuousOn U Dm)
    (dχ : ∀ s, HasDerivAt χ (-η s) s) (cη : Continuous η) {a b : ℝ} (ha : 0 < a) (hη : ∀ s, s ∉ Icc a b → η s = 0)
    (left : ∀ t ∈ Icc 0 Real.pi, χ 0 * φ (0, t) = 0)
    (corner : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧ ∀ p ∈ Dm,
      (dist p (0, 0) ≤ r → |χ p.1 * φ p| ≤ C * dist p (0, 0) ^ (1 / 2 : ℝ) ∧ |χ p.1 * ψ p| ≤ C * dist p (0, 0) ^ (1 / 2 : ℝ)) ∧
      (dist p (0, Real.pi) ≤ r → |χ p.1 * φ p| ≤ C * dist p (0, Real.pi) ^ (1 / 2 : ℝ) ∧ |χ p.1 * ψ p| ≤ C * dist p (0, Real.pi) ^ (1 / 2 : ℝ)))
    (bound : ∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |χ p.1 * φ p| ≤ C * Real.exp (-p.1) ∧ |χ p.1 * ψ p| ≤ C * Real.exp (-p.1)) :
    Data (potT L) (Even 3) (fun p => χ p.1 * φ p) (fun p => χ p.1 * ψ p) (fun p => χ p.1 * φs p - η p.1 * φ p) (fun p => χ p.1 * ψs p - η p.1 * ψ p)
      (fun p => χ p.1 * (σ * ψ p) - 2 * (η p.1 * φt p) + (potT L p - U p) * (χ p.1 * φ p))
      (fun p => χ p.1 * (σ * φ p) - 2 * (η p.1 * ψt p) + (potT L p - U p) * (χ p.1 * ψ p)) ∧
    ∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |χ p.1 * (σ * φ p) - 2 * (η p.1 * ψt p) + (potT L p - U p) * (χ p.1 * ψ p)| ≤ C * Real.exp (-p.1) := by
  have cχ : Continuous χ := continuous_iff_continuousAt.2 fun s => (dχ s).continuousAt
  have c1 := cont_strip_fn cχ Dm
  have c2 := cont_strip_fn cη Dm
  have cV : ContinuousOn (potT L) Dm := cont_potential
  have key : ∀ g gt : ℝ × ℝ → ℝ, ∀ f : ℝ × ℝ → ℝ, ContinuousOn gt Dm → (∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |χ p.1 * g p| ≤ C * Real.exp (-p.1)) →
      (∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |χ p.1 * f p| ≤ C * Real.exp (-p.1)) →
      ∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |χ p.1 * (σ * f p) - 2 * (η p.1 * gt p) + (potT L p - U p) * (χ p.1 * g p)| ≤ C * Real.exp (-p.1) := by
    rintro g gt f hgt ⟨C₁, hC1, h1⟩ ⟨C₂, hC2, h2⟩
    have hK : IsCompact (Icc a b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
    have hKs : (Icc a b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ⊆ Dm := fun p hp => mem_Dm_of_pos (ha.trans_le hp.1.1) hp.2
    obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn ((c2.mul hgt).mono hKs)
    refine ⟨|σ| * C₂ + 2 * (|N| * Real.exp b) + 5 / 2 * Real.exp (-L / 2) * C₁, by positivity, fun p hp => ?_⟩
    have e0 := Real.exp_pos (-p.1)
    have t1 : |χ p.1 * (σ * f p)| ≤ |σ| * C₂ * Real.exp (-p.1) := by
      rw [show χ p.1 * (σ * f p) = σ * (χ p.1 * f p) by ring, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h2 p hp) (abs_nonneg _)
    have t2 : |η p.1 * gt p| ≤ |N| * Real.exp b * Real.exp (-p.1) := by
      by_cases h : p.1 ∈ Icc a b
      · have h3 := hN p ⟨h, hp.1.2⟩
        rw [Real.norm_eq_abs] at h3
        have h4 : 1 ≤ Real.exp b * Real.exp (-p.1) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [h.2])
        calc _ ≤ |N| * 1 := by rw [mul_one]; exact h3.trans (le_abs_self _)
          _ ≤ |N| * (Real.exp b * Real.exp (-p.1)) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
          _ = _ := by ring
      · rw [hη _ h, zero_mul, abs_zero]; positivity
    have t3 : |(potT L p - U p) * (χ p.1 * g p)| ≤ 5 / 2 * Real.exp (-L / 2) * C₁ * Real.exp (-p.1) := by
      by_cases h : χ p.1 = 0
      · rw [h, zero_mul, mul_zero, abs_zero]; positivity
      · rw [← hU p hp h, abs_mul, mul_assoc]
        exact mul_le_mul (pot_diff hL hp) (h1 p hp) (abs_nonneg _) (by positivity)
    have t4 : |2 * (η p.1 * gt p)| ≤ 2 * (|N| * Real.exp b * Real.exp (-p.1)) := by rw [abs_mul, abs_two]; linarith
    calc _ ≤ |χ p.1 * (σ * f p)| + |2 * (η p.1 * gt p)| + |(potT L p - U p) * (χ p.1 * g p)| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ ≤ _ := by linarith
  obtain ⟨C, hC, hb⟩ := bound
  have b1 : ∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |χ p.1 * φ p| ≤ C * Real.exp (-p.1) := ⟨C, hC, fun p hp => (hb p hp).1⟩
  have b2 : ∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |χ p.1 * ψ p| ≤ C * Real.exp (-p.1) := ⟨C, hC, fun p hp => (hb p hp).2⟩
  refine ⟨⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, c1.mul M.cF, c1.mul M.cG, (c1.mul M.cFs).sub (c2.mul M.cF),
    (c1.mul M.cGs).sub (c2.mul M.cG), ?_, ?_, left, fun s hs => by simp only; rw [M.low s hs, mul_zero],
    fun h => absurd h (by decide), fun _ s hs => by simp only; rw [M.free s hs, mul_zero], corner, ⟨C, 1, fun p hp h => hb p (mem_Dm_of_pos (zero_lt_one.trans_le h) hp.2)⟩, key _ _ _ M.cFt b1 b2⟩, key _ _ _ M.cGt b2 b1⟩
  · convert (dχ p.1).mul (M.dF p hp) using 1; ring
  · convert (dχ p.1).mul (M.dG p hp) using 1; ring
  · convert ((M.dFt p hp).const_mul (χ p.1)).sub ((M.tF p hp).const_mul (η p.1)) using 1; ring
  · convert ((M.dGt p hp).const_mul (χ p.1)).sub ((M.tG p hp).const_mul (η p.1)) using 1; ring
  · exact ((c1.mul (M.cG.const_mul σ)).sub ((c2.mul M.cFt).const_mul 2)).add ((cV.sub cU).mul (c1.mul M.cF))
  · exact ((c1.mul (M.cF.const_mul σ)).sub ((c2.mul M.cGt).const_mul 2)).add ((cV.sub cU).mul (c1.mul M.cG))

/-- **Green's identity**, tested in `s`. -/
theorem row_weak (hL : 11.3525 ≤ L) (h : CutPair L σ F G) (M : Mode U σ φ ψ φs ψs φt ψt) (hU : ∀ p ∈ Dm, χ p.1 ≠ 0 → cutV L p = U p) (cU : ContinuousOn U Dm)
    (dχ : ∀ s, HasDerivAt χ (-η s) s) (cη : Continuous η) {a b : ℝ} (ha : 0 < a) (hη : ∀ s, s ∉ Icc a b → η s = 0)
    (left : ∀ t ∈ Icc 0 Real.pi, χ 0 * φ (0, t) = 0)
    (corner : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧ ∀ p ∈ Dm,
      (dist p (0, 0) ≤ r → |χ p.1 * φ p| ≤ C * dist p (0, 0) ^ (1 / 2 : ℝ) ∧ |χ p.1 * ψ p| ≤ C * dist p (0, 0) ^ (1 / 2 : ℝ)) ∧
      (dist p (0, Real.pi) ≤ r → |χ p.1 * φ p| ≤ C * dist p (0, Real.pi) ^ (1 / 2 : ℝ) ∧ |χ p.1 * ψ p| ≤ C * dist p (0, Real.pi) ^ (1 / 2 : ℝ)))
    (bound : ∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |χ p.1 * φ p| ≤ C * Real.exp (-p.1) ∧ |χ p.1 * ψ p| ≤ C * Real.exp (-p.1)) :
    ∫ p in strip, η p.1 * (φt p * G p + ψt p * F p) = 0 := by
  obtain ⟨D, hB⟩ := data hL M hU cU dχ cη ha hη left corner bound
  obtain ⟨h1, h2⟩ := green h D hB
  have hs : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
  have e1 : ∀ p ∈ strip, (cutV L p - U p) * χ p.1 = 0 := fun p hp => by
    by_cases h3 : χ p.1 = 0
    · rw [h3, mul_zero]
    · rw [hU p (strip_sub hp) h3, sub_self, zero_mul]
  -- the integrable products
  have mF := Lp.memLp F
  have mG := Lp.memLp G
  have mη : ∀ g : ℝ × ℝ → ℝ, ContinuousOn g Dm → MemLp (fun p => η p.1 * g p) 2 (volume.restrict strip) := fun g hg => by
    have hK : IsCompact (Icc a b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
    have hc := (cont_strip_fn cη Dm).mul hg
    obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (hc.mono fun p hp => mem_Dm_of_pos (ha.trans_le hp.1.1) hp.2)
    refine memLp_exp hc (C := |N| * Real.exp b) (by positivity) fun p hp => ?_
    by_cases h : p.1 ∈ Icc a b
    · have h3 := hN p ⟨h, hp.1.2⟩
      rw [Real.norm_eq_abs] at h3
      have h4 : 1 ≤ Real.exp b * Real.exp (-p.1) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [h.2])
      calc _ ≤ |N| * 1 := by rw [mul_one]; exact h3.trans (le_abs_self _)
        _ ≤ |N| * (Real.exp b * Real.exp (-p.1)) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = _ := by ring
    · simp only [hη _ h, zero_mul, abs_zero]; positivity
  have i1 : Integrable (fun p => η p.1 * φt p * G p) (volume.restrict strip) := (mη _ M.cFt).integrable_mul mG
  have i2 : Integrable (fun p => η p.1 * ψt p * F p) (volume.restrict strip) := (mη _ M.cGt).integrable_mul mF
  have i3 : Integrable (fun p => χ p.1 * ψ p * G p) (volume.restrict strip) := D.memLp.2.integrable_mul mG
  have i4 : Integrable (fun p => χ p.1 * φ p * F p) (volume.restrict strip) := D.memLp.1.integrable_mul mF
  have k1 : σ * ∫ p in strip, χ p.1 * ψ p * G p = 2 * (∫ p in strip, η p.1 * φt p * G p) + σ * ∫ p in strip, χ p.1 * φ p * F p := by
    rw [← h1, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2)]
    · refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hs] with p hp
      linear_combination -(φ p * G p) * e1 p hp
    · refine ((i3.const_mul σ).sub (i1.const_mul 2)).congr ?_
      filter_upwards [ae_restrict_mem hs] with p hp
      simp only [Pi.sub_apply]
      linear_combination -(φ p * G p) * e1 p hp
  have k2 : σ * ∫ p in strip, χ p.1 * φ p * F p = 2 * (∫ p in strip, η p.1 * ψt p * F p) + σ * ∫ p in strip, χ p.1 * ψ p * G p := by
    obtain ⟨C, hC, hB⟩ := hB
    have i6 := (memLp_exp D.cB hC hB).integrable_mul mF
    have i5 : Integrable (fun p => (potT L p - U p) * (χ p.1 * ψ p) * F p) (volume.restrict strip) := by
      refine ((i6.sub (i4.const_mul σ)).add (i2.const_mul 2)).congr (.of_forall fun p => ?_)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      ring
    have h3 : ∫ p in strip, (σ * G p - (cutV L p - potT L p) * F p) * (χ p.1 * ψ p) =
        σ * (∫ p in strip, χ p.1 * ψ p * G p) + ∫ p in strip, (potT L p - U p) * (χ p.1 * ψ p) * F p := by
      rw [← integral_const_mul, ← integral_add (i3.const_mul σ) i5]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hs] with p hp
      linear_combination -(ψ p * F p) * e1 p hp
    have h4 : ∫ p in strip, F p * (χ p.1 * (σ * φ p) - 2 * (η p.1 * ψt p) + (potT L p - U p) * (χ p.1 * ψ p)) =
        σ * (∫ p in strip, χ p.1 * φ p * F p) - 2 * (∫ p in strip, η p.1 * ψt p * F p) + ∫ p in strip, (potT L p - U p) * (χ p.1 * ψ p) * F p := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i4.const_mul σ) (i2.const_mul 2),
        ← integral_add ((i4.const_mul σ).sub' (i2.const_mul 2)) i5]
      refine integral_congr_ae (.of_forall fun p => ?_)
      ring
    rw [h3, h4] at h2
    linarith
  have k3 : ∫ p in strip, η p.1 * (φt p * G p + ψt p * F p) = (∫ p in strip, η p.1 * φt p * G p) + ∫ p in strip, η p.1 * ψt p * F p := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (.of_forall fun p => by ring)
  rw [k3]; linarith

end LevelCrossing.ThirdMode

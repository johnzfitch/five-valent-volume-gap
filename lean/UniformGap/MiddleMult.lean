/-
"A Uniform Volume Gap at Equal Weights", Section 7: the lower multiplier of the middle range as a pair of functions of `u` and `d`,
its exterior signs, its coefficient bound and its weight.
-/
import UniformGap.MiddleFacts
import UniformGap.MiddleWeight

namespace UniformGap

open VolumeGap Finset

/-- `α₋`: `-α₋(u) = F(t) + 10⁻⁶ f(t)` for `σ = 1` and `t + 10⁻⁶ f(t)` for `σ = -1`, with `t = u - J + 1`. -/
noncomputable def midAlpha (c : Spins) (u : ℝ) : ℝ :=
  open Classical in
  -((if c.h ≤ c.Q then midF c.A |c.Q - c.h| (u - c.J + 1) else u - c.J + 1) + midAdd c.A c.h (u - c.J + 1))

/-- `β₋`: `-β₋(d) = t` for `σ = 1` and `F(t)` for `σ = -1`, with `t = d + J + 1`. -/
noncomputable def midBeta (c : Spins) (d : ℝ) : ℝ :=
  open Classical in
  -(if c.h ≤ c.Q then d + c.J + 1 else midF c.A |c.Q - c.h| (d + c.J + 1))

variable {c : Spins}

lemma mid_signs (hc : c.Pairing) (hmid : |c.Q - c.h| ≤ c.A) : c.TgtSigns (midAlpha c) (midBeta c) := by
  have hc0 := abs_nonneg (c.Q - c.h)
  have hh := one_le_h hc
  have hA : 0 < c.A := by
    have := (cut_position hc).1; have := (pairing_basic hc).2.1; unfold Spins.A; linarith
  refine ⟨?_, ?_, fun u hu => ?_, fun d hd _ => ?_⟩
  · unfold midAlpha
    have : c.J - 1 - c.J + 1 = 0 := by ring
    rw [this, midF_zero, midAdd_zero]; split_ifs <;> norm_num
  · unfold midBeta
    have : -c.J - 1 + c.J + 1 = 0 := by ring
    rw [this, midF_zero]; split_ifs <;> norm_num
  · unfold midAlpha
    have h0 : 0 ≤ u - c.J + 1 := by linarith
    have h1 := midF_nonneg hA hc0 hmid h0
    have h2 := midAdd_nonneg (A := c.A) (by linarith : 0 < c.h) h0
    split_ifs <;> linarith
  · unfold midBeta
    have h0 : 0 ≤ d + c.J + 1 := by linarith
    have h1 := midF_nonneg hA hc0 hmid h0
    split_ifs <;> linarith

variable {i : ℤ × ℤ} {e R et r s a ds Cy X₂ Y₂ E T z P p q c₁ c₂ : ℝ}

/-- The coefficient bound with `b_i = 5 min(x, T_i)`. -/
lemma mid_coeff (H : MidSite c.A c.h c.Q (ex i) (ew i) (midSign c) |c.Q - c.h| c.M (c.X i) (c.Y i) (c.DD i) e R (c.del i) et r s
    a ds Cy X₂ Y₂ (c.V i) E T z P p q c₁ c₂) : CoeffBound (midAlpha c) (midBeta c) i (5 * min (ex i) T) := by
  have hr := H.hr; have hs := H.hs; have hr1 := H.r1; have hs1 := H.s1; have ht1 := H.t1
  have hA : 0 < c.A := by linarith [H.A2]
  have hh : 0 < c.h := by linarith [H.h1]
  have key : ∀ ε ε' : ℝ, -1 ≤ ε → ε ≤ 1 → -1 ≤ ε' → ε' ≤ 1 →
      |midAlpha c (eu i + ε)| + |midBeta c (ed i + ε')| ≤ 5 * min (ex i) T := by
    intro ε ε' h1 h2 h3 h4
    have hu : eu i + ε - c.J + 1 = ex i + ew i - c.h + ε := by unfold eu ex ew Spins.h; ring
    have hd : ed i + ε' + c.J + 1 = ex i - ew i + c.h + ε' := by unfold ed ex ew Spins.h; ring
    unfold midAlpha midBeta
    rw [hu, hd, abs_neg, abs_neg]
    have g0 := midAdd_nonneg (A := c.A) hh (by linarith : 0 ≤ ex i + ew i - c.h + ε)
    rcases midSign_cases c with ⟨hσ, hhQ⟩ | ⟨hσ, hhQ⟩ <;> rw [hσ] at hr hs
    · rw [ite_eq_left hhQ, ite_eq_left hhQ]
      have f0 := midF_nonneg hA H.c0 H.cA (by linarith : 0 ≤ ex i + ew i - c.h + ε)
      rw [abs_of_nonneg (by linarith : 0 ≤ midF c.A |c.Q - c.h| (ex i + ew i - c.h + ε) + midAdd c.A c.h (ex i + ew i - c.h + ε)),
        abs_of_nonneg (by linarith : 0 ≤ ex i - ew i + c.h + ε')]
      have := H.coeff (v := ex i + ew i - c.h + ε) (t := ex i + ew i - c.h + ε) (s' := ex i - ew i + c.h + ε')
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    · rw [ite_eq_right (not_le.2 hhQ), ite_eq_right (not_le.2 hhQ)]
      have f0 := midF_nonneg hA H.c0 H.cA (by linarith : 0 ≤ ex i - ew i + c.h + ε')
      rw [abs_of_nonneg (by linarith : 0 ≤ ex i + ew i - c.h + ε + midAdd c.A c.h (ex i + ew i - c.h + ε)), abs_of_nonneg f0]
      have := H.coeff (v := ex i - ew i + c.h + ε') (t := ex i + ew i - c.h + ε) (s' := ex i + ew i - c.h + ε)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
  refine ⟨key 1 1 ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩ <;> try norm_num
  · exact key 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact key (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Equation (39) for the weight itself. -/
theorem mid_weight (H : MidSite c.A c.h c.Q (ex i) (ew i) (midSign c) |c.Q - c.h| c.M (c.X i) (c.Y i) (c.DD i) e R (c.del i) et
    r s a ds Cy X₂ Y₂ (c.V i) E T z P p q c₁ c₂) :
    E / 20 + 3 / 10 ^ 7 * c.M ≤ c.W (midAlpha c) (midBeta c) i ∧
      (c.h ≤ c.A / 100 → 10 * c.h < ex i → ex i + ew i - c.h ≤ c.A / 2 - 1 →
        2 / 10 ^ 7 * (ex i * (max (P - c.Q) 0 / c.A * c.X i) / c.h) ≤ c.W (midAlpha c) (midBeta c) i) := by
  have hr := H.hr; have hs := H.hs
  have h2 := H.weight (t := ex i + ew i - c.h) (W2 := 2 * c.W (midAlpha c) (midBeta c) i) rfl ?_
  · refine ⟨by linarith [h2.1], fun a1 a2 a3 => ?_⟩
    linarith [h2.2 a1 a2 a3]
  rw [two_W]
  have u1 : eu i + 1 - c.J + 1 = ex i + ew i - c.h + 1 := by unfold eu ex ew Spins.h; ring
  have u2 : eu i - 1 - c.J + 1 = ex i + ew i - c.h - 1 := by unfold eu ex ew Spins.h; ring
  have d1 : ed i + 1 + c.J + 1 = ex i - ew i + c.h + 1 := by unfold ed ex ew Spins.h; ring
  have d2 : ed i - 1 + c.J + 1 = ex i - ew i + c.h - 1 := by unfold ed ex ew Spins.h; ring
  unfold midAlpha midBeta
  rw [u1, u2, d1, d2]
  rcases midSign_cases c with ⟨hσ, hhQ⟩ | ⟨hσ, hhQ⟩ <;> rw [hσ] at hr hs ⊢
  · simp only [ite_eq_left hhQ]
    have e1 : ex i + ew i - c.h = r := by linarith
    have e2 : ex i - ew i + c.h = s := by linarith
    rw [e1, e2]; ring
  · simp only [ite_eq_right (not_le.2 hhQ)]
    have e1 : ex i + ew i - c.h = s := by linarith
    have e2 : ex i - ew i + c.h = r := by linarith
    rw [e1, e2]; ring

end UniformGap

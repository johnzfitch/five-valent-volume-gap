/-
"A Uniform Volume Gap at Equal Weights", Section 6.2: the correction `F_c` of the proof of Lemma 6.2 (small `w` near
the cut), as a function of `d`: `F_c = √R₀ [√R₀ - √(J - d)]₊` with `R₀ = √B / 32`.
-/
import UniformGap.CornerGain
import UniformGap.CornerNear

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-- `F(b) = q [q - √b]₊`, `q = √R₀`, `b = J - d`. -/
noncomputable def cutF (q b : ℝ) : ℝ := q * max 0 (q - √b)

lemma cutF_nonneg {q : ℝ} (hq : 0 ≤ q) (b : ℝ) : 0 ≤ cutF q b := mul_nonneg hq (le_max_left _ _)

lemma cutF_le {q : ℝ} (hq : 0 ≤ q) (b : ℝ) : cutF q b ≤ q ^ 2 := by
  have : max 0 (q - √b) ≤ q := max_le hq (by linarith [Real.sqrt_nonneg b])
  unfold cutF; nlinarith

lemma cutF_anti {q : ℝ} (hq : 0 ≤ q) {b b' : ℝ} (h : b ≤ b') : cutF q b' ≤ cutF q b := by
  unfold cutF
  have := Real.sqrt_le_sqrt h
  gcongr

lemma cutF_eq_zero {q b : ℝ} (h : q ^ 2 ≤ b) : cutF q b = 0 := by
  have : q ≤ √b := Real.le_sqrt_of_sq_le h
  unfold cutF
  rw [max_eq_left (by linarith), mul_zero]

/-- `f ≤ 2 R₀ f'` for the centred average and slope at `b ≥ 1`. -/
lemma cutF_avg {q b : ℝ} (hq : 1 ≤ q) (hb : 1 ≤ b) :
    (cutF q (b - 1) + cutF q (b + 1)) / 2 ≤
      2 * q ^ 2 * ((cutF q (b - 1) - cutF q (b + 1)) / 2) := by
  have h0 := cutF_nonneg (by linarith : 0 ≤ q) (b - 1)
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  rcases le_or_gt (q ^ 2) (b + 1) with h | h
  · rw [cutF_eq_zero h]; nlinarith
  · have h3 := cutF_le (by linarith : 0 ≤ q) (b - 1)
    have h4 := cutF_le (by linarith : 0 ≤ q) (b + 1)
    have e1 : √(b - 1) ^ 2 = b - 1 := Real.sq_sqrt (by linarith)
    have e2 : √(b + 1) ^ 2 = b + 1 := Real.sq_sqrt (by linarith)
    have p1 : 0 ≤ √(b - 1) := Real.sqrt_nonneg _
    have p2 : 0 ≤ √(b + 1) := Real.sqrt_nonneg _
    have h12 : √(b - 1) ≤ √(b + 1) := Real.sqrt_le_sqrt (by linarith)
    have h2q : √(b + 1) ≤ q := le_of_sq_le_sq (by linarith) (by linarith)
    have h5 : 1 ≤ cutF q (b - 1) - cutF q (b + 1) := by
      unfold cutF
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 h2q),
        mul_nonneg (sub_nonneg.2 h12) (sub_nonneg.2 (h12.trans h2q))]
    nlinarith

/-- `f' √w ≥ √R₀ / 3` for `w ≤ R₀ / 4`. -/
lemma cutF_slope {q b w : ℝ} (hq : 0 < q) (hb : 1 ≤ b) (hw : b ≤ 2 * w - 1) (hwq : w ≤ q ^ 2 / 4) :
    q / 3 ≤ (cutF q (b - 1) - cutF q (b + 1)) / 2 * √w := by
  have hw0 : 0 ≤ w := by linarith
  set s1 := √(b - 1) with h1
  set s2 := √(b + 1) with h2
  have e1 : s1 ^ 2 = b - 1 := Real.sq_sqrt (by linarith)
  have e2 : s2 ^ 2 = b + 1 := Real.sq_sqrt (by linarith)
  have e3 : √w ^ 2 = w := Real.sq_sqrt hw0
  have p1 : 0 ≤ s1 := Real.sqrt_nonneg _
  have p2 : 0 ≤ s2 := Real.sqrt_nonneg _
  have p3 : 0 ≤ √w := Real.sqrt_nonneg _
  have h12 : s1 ≤ s2 := Real.sqrt_le_sqrt (by linarith)
  have h2q : s2 ≤ q := le_of_sq_le_sq (by linarith) hq.le
  have h3 : s1 + s2 ≤ 3 * √w := le_of_sq_le_sq (by nlinarith) (by linarith)
  have h4 : 2 ≤ (s2 - s1) * (3 * √w) := by
    calc (2 : ℝ) = (s2 - s1) * (s1 + s2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by linarith)
  unfold cutF
  rw [← h1, ← h2, max_eq_right (by linarith), max_eq_right (by linarith)]
  nlinarith

/-! ### The active set -/

/-- `V_* = (w - Q²/w)²`. -/
noncomputable def Vst (c : Spins) (i : ℤ × ℤ) : ℝ := (ew i - c.Q ^ 2 / ew i) ^ 2

/-- The numbers of the case `|h - A| ≤ R₀/4`, `R₀ > 4`, with `q² = R₀ = √B / 32`. -/
structure CutScale (c : Spins) (q : ℝ) : Prop where
  two_lt : 2 < q
  sq : q ^ 2 = √c.B / 32
  near : |c.h - c.A| ≤ q ^ 2 / 4

lemma CutScale.facts (hc : c.Pairing) {q : ℝ} (hq : CutScale c q) :
    c.B = 1024 * (q ^ 2) ^ 2 ∧ 4 < q ^ 2 ∧ 27 * q ^ 2 ≤ c.A ∧ c.A - q ^ 2 / 4 ≤ c.h ∧
      c.h ≤ c.A + q ^ 2 / 4 := by
  have hB := (pairing_basic hc).1
  obtain ⟨hA, hBA, -⟩ := scale_facts hc
  have h1 : c.B = 1024 * (q ^ 2) ^ 2 := by
    rw [hq.sq, div_pow, Real.sq_sqrt (by linarith)]; ring
  have h2 := abs_le.1 hq.near
  refine ⟨h1, by nlinarith [hq.two_lt], ?_, by linarith, by linarith⟩
  refine le_of_sq_le_sq ?_ (by linarith)
  nlinarith

/-- On the active set the point is near the corner. -/
lemma active_facts (hc : c.Pairing) {q : ℝ} (hq : CutScale c q) {i : ℤ × ℤ} (hi : i ∈ c.low)
    (hact : c.J - ed i < q ^ 2 + 1) :
    c.del i + ew i ≤ 3 / 2 * q ^ 2 ∧ c.del i ≤ ez i / 10 ∧ c.A / 2 ≤ ex i := by
  obtain ⟨hB, h4, h27, h5, h6⟩ := hq.facts hc
  obtain ⟨-, -, hδ, hδx, -, -, hw1, -, -, hdx, -⟩ := low_facts hc hi
  have hhJ : c.h = c.J + 1 / 2 := rfl
  have hz := ez_eq i
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `𝒟 ≥ B + V_*` on the active set. -/
lemma DD_active (hc : c.Pairing) {q : ℝ} (hq : CutScale c q) {i : ℤ × ℤ} (hi : i ∈ c.low)
    (hact : c.J - ed i < q ^ 2 + 1) : c.B + Vst c i ≤ c.DD i := by
  obtain ⟨h1, h2, h3⟩ := active_facts hc hq hi hact
  obtain ⟨hB, h4, -⟩ := hq.facts hc
  obtain ⟨hs, -, hδ, -, -, -, hw1, -⟩ := low_facts hc hi
  have hz := three_half_le_ez hc hs
  have hM := (scales hc).2.2.2.2.2.2.2.2.1
  have hδP : c.del i = c.P - ez i := rfl
  have h5 := first_le (U := c.P) (t := ez i) (κ := 11 / 10) (D := c.del i) (by linarith) hz
    (by linarith) (by norm_num) (by linarith) (by linarith)
  have h6 : c.del i / ez i ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h7 := second_coord_ge hc hs
  rw [(DD_profile hc hs).1, X_eq_profile hc hs]
  have h8 : c.del i ^ 2 ≤ (3 / 2 * q ^ 2) ^ 2 := pow_le_pow_left₀ hδ (by linarith) 2
  have h9 : 16 ≤ (q ^ 2) ^ 2 := by nlinarith
  unfold Vst
  nlinarith

/-- The neighbour cost on the active set. -/
lemma N₀_active (hc : c.Pairing) {q : ℝ} (hq : CutScale c q) {i : ℤ × ℤ} (hi : i ∈ c.low)
    (hact : c.J - ed i < q ^ 2 + 1) : c.N₀ i ≤ 5 * 10 ^ 4 * (c.B + Vst c i) := by
  obtain ⟨h1, h2, h3⟩ := active_facts hc hq hi hact
  obtain ⟨hB, h4, -⟩ := hq.facts hc
  obtain ⟨hs, -, hδ, -, -, -, hw1, -⟩ := low_facts hc hi
  refine (near_cost_aux hc hi (Or.inl h3)).trans ?_
  have hQ := one_le_Q hc
  have hw0 : 0 < ew i := by linarith
  have hU : c.U i ≤ ew i := min_le_right _ _
  have hV0 : 0 ≤ c.V i := by unfold Spins.V; positivity
  have h5 : min (c.U i) (c.del i + 1) * c.V i ≤ Vst c i := by
    calc _ ≤ ew i * c.V i := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hU) hV0
      _ = (c.Q - ew i) ^ 2 * (1 + (c.Q / ew i) ^ 2) := by unfold Spins.V; field_simp
      _ ≤ (c.Q - ew i) ^ 2 * (1 + c.Q / ew i) ^ 2 := by
          have : 0 ≤ c.Q / ew i := by positivity
          gcongr; nlinarith
      _ = Vst c i := by unfold Vst; rw [sq_sub_factor hw0]
  have h6 : c.U i * (c.del i + 1) ≤ ew i * (c.del i + 1) := by gcongr
  have h7 : (c.del i + ew i) ^ 2 ≤ (3 / 2 * q ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have h8 : 4 * q ^ 2 ≤ (q ^ 2) ^ 2 := by nlinarith
  have h9 : 0 ≤ c.del i * ew i := by positivity
  have h10 : 1 + c.del i ^ 2 + c.U i * (c.del i + 1) ≤ c.B := by nlinarith
  linarith

/-- `W` grows by at least `f' (B + V_*) / 4` on the active set, and not at all elsewhere. Here `F` is
`cutF q (J - d)`. -/
lemma gain_active (hc : c.Pairing) {q : ℝ} (hq : CutScale c q) {i : ℤ × ℤ} (hi : i ∈ c.low)
    (hact : c.J - ed i < q ^ 2 + 1) (α β : ℝ → ℝ) :
    c.W α β i + (cutF q (c.J - ed i - 1) - cutF q (c.J - ed i + 1)) / 2 * (c.B + Vst c i) / 4 ≤
      c.W α (fun d => β d - cutF q (c.J - d)) i := by
  obtain ⟨h1, h2, h3⟩ := active_facts hc hq hi hact
  obtain ⟨hB, h4, -⟩ := hq.facts hc
  obtain ⟨hs, -, hδ, -, -, -, hw1, -, hd, -⟩ := low_facts hc hi
  have hq0 : 0 < q := by linarith [hq.two_lt]
  rw [W_sub_beta α β (fun d => cutF q (c.J - d))]
  have e1 : c.J - (ed i + 1) = c.J - ed i - 1 := by ring
  have e2 : c.J - (ed i - 1) = c.J - ed i + 1 := by ring
  simp only [e1, e2]
  have h5 := cutF_avg (q := q) (b := c.J - ed i) (by linarith [hq.two_lt]) (by linarith)
  have h6 := cutF_nonneg hq0.le (c.J - ed i - 1)
  have h7 := cutF_nonneg hq0.le (c.J - ed i + 1)
  have h8 := cutF_anti hq0.le (by linarith : c.J - ed i - 1 ≤ c.J - ed i + 1)
  have hf : 0 ≤ (cutF q (c.J - ed i - 1) + cutF q (c.J - ed i + 1)) / 2 := by linarith
  have hf' : 0 ≤ (cutF q (c.J - ed i - 1) - cutF q (c.J - ed i + 1)) / 2 := by linarith
  generalize (cutF q (c.J - ed i - 1) + cutF q (c.J - ed i + 1)) / 2 = f at *
  generalize (cutF q (c.J - ed i - 1) - cutF q (c.J - ed i + 1)) / 2 = f' at *
  have hX := X_nonneg hc hi
  have hY := neg_ew_le_Y hc hs
  have hD := mul_le_mul_of_nonneg_left (DD_active hc hq hi hact) hf'
  have hV : 0 ≤ Vst c i := sq_nonneg _
  have h9 : f * -ew i ≤ f * (c.X i + c.Y i) := mul_le_mul_of_nonneg_left (by linarith) hf
  have h10 : f * ew i ≤ 2 * q ^ 2 * f' * (3 / 2 * q ^ 2) :=
    mul_le_mul h5 (by linarith) (by linarith) (by positivity)
  have h11 : 2 * q ^ 2 * f' * (3 / 2 * q ^ 2) ≤ f' * c.B / 2 := by
    rw [hB]; nlinarith [mul_nonneg hf' (sq_nonneg (q ^ 2))]
  have h12 : 0 ≤ f' * Vst c i := by positivity
  linarith

lemma cut_inactive {q : ℝ} {i : ℤ × ℤ} (hact : q ^ 2 + 1 ≤ c.J - ed i) :
    cutF q (c.J - (ed i + 1)) = 0 ∧ cutF q (c.J - (ed i - 1)) = 0 :=
  ⟨cutF_eq_zero (by linarith), cutF_eq_zero (by linarith)⟩

lemma W_inactive {q : ℝ} {i : ℤ × ℤ} (hact : q ^ 2 + 1 ≤ c.J - ed i) (α β : ℝ → ℝ) :
    c.W α (fun d => β d - cutF q (c.J - d)) i = c.W α β i := by
  rw [W_sub_beta α β (fun d => cutF q (c.J - d))]
  simp only [(cut_inactive hact).1, (cut_inactive hact).2]
  ring

/-- The correction does not decrease the weight. -/
lemma W_le_cut (hc : c.Pairing) {q : ℝ} (hq : CutScale c q) {i : ℤ × ℤ} (hi : i ∈ c.low)
    (α β : ℝ → ℝ) : c.W α β i ≤ c.W α (fun d => β d - cutF q (c.J - d)) i := by
  rcases lt_or_ge (c.J - ed i) (q ^ 2 + 1) with h | h
  · refine le_trans ?_ (gain_active hc hq hi h α β)
    have hq0 : 0 ≤ q := by linarith [hq.two_lt]
    have h8 := cutF_anti hq0 (by linarith : c.J - ed i - 1 ≤ c.J - ed i + 1)
    have hB := (pairing_basic hc).1
    have hV : 0 ≤ Vst c i := sq_nonneg _
    have : 0 ≤ (cutF q (c.J - ed i - 1) - cutF q (c.J - ed i + 1)) / 2 * (c.B + Vst c i) / 4 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  · rw [W_inactive h]

end UniformGap

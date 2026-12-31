/-
"A Uniform Volume Gap at Equal Weights", Section 8.2: the transposed multiplier of the outer range, its signs, its coefficient bound
`b_i` of equation (out-size), and its weight through the function `F` of equation (out-F).
-/
import UniformGap.OuterLattice

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-- The function `F` of (out-F) for the rounded stopping point `L`; it vanishes for `L = 0`. -/
noncomputable def oF (L r : ℝ) : ℝ := open Classical in if 0 ≤ r ∧ r ≤ 2 * L then cubF (1 / (2 * L)) r else 0

lemma oF_zero (L : ℝ) : oF L 0 = 0 := by unfold oF cubF; simp

lemma oF_inside {L r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 2 * L) : oF L r = cubF (1 / (2 * L)) r := by
  unfold oF; rw [ite_eq_left ⟨h0, h1⟩]

lemma oF_beyond {L r : ℝ} (hL : 0 ≤ L) (h : 2 * L ≤ r) : oF L r = 0 := by
  unfold oF
  split_ifs with h1
  · have h2 : r = 2 * L := le_antisymm h1.2 h
    rcases hL.eq_or_lt with h3 | h3
    · rw [h2, ← h3]; unfold cubF; simp
    · unfold cubF; rw [h2]; field_simp; ring
  · rfl

lemma oF_nonneg {L : ℝ} (hL : 0 ≤ L) (r : ℝ) : 0 ≤ oF L r := by
  rcases hL.eq_or_lt with h | h
  · rcases le_or_gt 0 r with h1 | h1
    · rw [oF_beyond hL (by linarith)]
    · unfold oF; rw [ite_eq_right (by intro h2; linarith [h2.1])]
  · unfold oF
    split_ifs with h1
    · exact (cubF_bounds (κ := 1 / (2 * L)) (L := L) (by positivity) (by field_simp) h1.1 h1.2).1
    · exact le_rfl

/-- The coefficient `α` of the outer range. -/
noncomputable def oAlpha (c : Spins) (L u : ℝ) : ℝ :=
  open Classical in if oSig c = 1 then -oF L (u - c.J + 1) else -(u - c.J + 1)

/-- The coefficient `β` of the outer range. -/
noncomputable def oBeta (c : Spins) (L d : ℝ) : ℝ :=
  open Classical in if oSig c = 1 then -(d + c.J + 1) else -oF L (d + c.J + 1)

/-- The coefficient bound `b_i`, equation (out-size). -/
noncomputable def oB (c : Spins) (L : ℝ) (i : ℤ × ℤ) : ℝ :=
  open Classical in if oT c i < L then 2 * oV c i + 2 + 2 * min (oT c i) (L - oT c i) else 2 * oV c i + 1

theorem out_signs {L : ℝ} (hL : 0 ≤ L) : c.TgtSigns (oAlpha c L) (oBeta c L) := by
  unfold Spins.TgtSigns oAlpha oBeta
  by_cases h : oSig c = 1
  · simp only [h, ite_true]
    refine ⟨?_, by ring, fun u _ => by linarith [oF_nonneg hL (u - c.J + 1)], fun d hd _ => by linarith⟩
    rw [show c.J - 1 - c.J + 1 = 0 by ring, oF_zero, neg_zero]
  · simp only [h, ite_false]
    refine ⟨by ring, ?_, fun u hu => by linarith, fun d _ _ => by linarith [oF_nonneg hL (d + c.J + 1)]⟩
    rw [show -c.J - 1 + c.J + 1 = 0 by ring, oF_zero, neg_zero]

/-- The arguments of the two functions at a site are `2t ± 1` and `2v ± 1`. -/
lemma out_args (c : Spins) (i : ℤ × ℤ) :
    (oSig c = 1 → eu i - c.J + 1 = 2 * oT c i ∧ ed i + c.J + 1 = 2 * oV c i) ∧
      (oSig c = -1 → eu i - c.J + 1 = 2 * oV c i ∧ ed i + c.J + 1 = 2 * oT c i) := by
  constructor <;> intro h <;> unfold oT oV <;> rw [h] <;> unfold ex ew eu ed Spins.h <;>
    constructor <;> ring

lemma oSig_cases' (c : Spins) : oSig c = 1 ∨ oSig c = -1 := by
  rcases oSig_cases c with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- The weight through `F`, equation (lower). -/
theorem out_weight (L : ℝ) (i : ℤ × ℤ) :
    2 * c.W (oAlpha c L) (oBeta c L) i =
      (1 + (oF L (2 * oT c i + 1) - oF L (2 * oT c i - 1)) / 2) * c.DD i +
        ((oF L (2 * oT c i + 1) + oF L (2 * oT c i - 1)) / 2 + 2 * oV c i) * c.X i +
        (2 * oV c i - (oF L (2 * oT c i + 1) + oF L (2 * oT c i - 1)) / 2) * (oSig c * c.Y i) := by
  rw [two_W]
  rcases oSig_cases' c with h | h
  · obtain ⟨h1, h2⟩ := (out_args c i).1 h
    unfold oAlpha oBeta
    simp only [h, ite_true]
    rw [show eu i + 1 - c.J + 1 = 2 * oT c i + 1 by linarith, show eu i - 1 - c.J + 1 = 2 * oT c i - 1 by linarith,
      show ed i + 1 + c.J + 1 = 2 * oV c i + 1 by linarith, show ed i - 1 + c.J + 1 = 2 * oV c i - 1 by linarith]
    ring
  · obtain ⟨h1, h2⟩ := (out_args c i).2 h
    have h' : ¬ oSig c = 1 := by rw [h]; norm_num
    unfold oAlpha oBeta
    simp only [h', ite_false]
    rw [show eu i + 1 - c.J + 1 = 2 * oV c i + 1 by linarith, show eu i - 1 - c.J + 1 = 2 * oV c i - 1 by linarith,
      show ed i + 1 + c.J + 1 = 2 * oT c i + 1 by linarith, show ed i - 1 + c.J + 1 = 2 * oT c i - 1 by linarith, h]
    ring

/-- The coefficient bound. -/
theorem out_coeff {L : ℝ} (hL : 0 ≤ L) {i : ℤ × ℤ} (ht : 1 / 2 ≤ oT c i) (hv : 1 / 2 ≤ oV c i)
    (hLt : oT c i ≤ L - 1 / 2 ∨ L + 1 / 2 ≤ oT c i) :
    CoeffBound (oAlpha c L) (oBeta c L) i (oB c L i) := by
  -- the values of `F`
  have hF : ∀ r, r = 2 * oT c i + 1 ∨ r = 2 * oT c i - 1 → |oF L r| + (2 * oV c i + 1) ≤ oB c L i := by
    intro r hr
    rw [abs_of_nonneg (oF_nonneg hL r)]
    unfold oB
    rcases hLt with h | h
    · rw [ite_eq_left (by linarith)]
      have h0 : 0 ≤ r := by rcases hr with h' | h' <;> linarith
      have h1 : r ≤ 2 * L := by rcases hr with h' | h' <;> linarith
      have hL0 : 0 < L := by linarith
      rw [oF_inside h0 h1]
      obtain ⟨-, h2, h3⟩ := cubF_bounds (κ := 1 / (2 * L)) (L := L) (by positivity) (by field_simp) h0 h1
      have : (cubF (1 / (2 * L)) r - 1) / 2 ≤ min (oT c i) (L - oT c i) := by
        refine le_min ?_ ?_ <;> rcases hr with h' | h' <;> linarith
      linarith
    · rw [ite_eq_right (by linarith), oF_beyond hL (by rcases hr with h' | h' <;> linarith)]
      linarith
  have hG : ∀ r, r = 2 * oV c i + 1 ∨ r = 2 * oV c i - 1 → |-r| ≤ 2 * oV c i + 1 := by
    intro r hr
    rw [abs_neg, abs_of_nonneg (by rcases hr with h | h <;> linarith)]
    rcases hr with h | h <;> linarith
  unfold CoeffBound
  rcases oSig_cases' c with h | h
  · obtain ⟨h1, h2⟩ := (out_args c i).1 h
    unfold oAlpha oBeta
    simp only [h, ite_true]
    have f1 := hF (eu i + 1 - c.J + 1) (Or.inl (by linarith))
    have f2 := hF (eu i - 1 - c.J + 1) (Or.inr (by linarith))
    have g1 := hG (ed i + 1 + c.J + 1) (Or.inl (by linarith))
    have g2 := hG (ed i - 1 + c.J + 1) (Or.inr (by linarith))
    rw [abs_neg (oF L _), abs_neg (oF L _)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · obtain ⟨h1, h2⟩ := (out_args c i).2 h
    have h' : ¬ oSig c = 1 := by rw [h]; norm_num
    unfold oAlpha oBeta
    simp only [h', ite_false]
    have f1 := hF (ed i + 1 + c.J + 1) (Or.inl (by linarith))
    have f2 := hF (ed i - 1 + c.J + 1) (Or.inr (by linarith))
    have g1 := hG (eu i + 1 - c.J + 1) (Or.inl (by linarith))
    have g2 := hG (eu i - 1 - c.J + 1) (Or.inr (by linarith))
    rw [abs_neg (oF L _), abs_neg (oF L _)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
end UniformGap

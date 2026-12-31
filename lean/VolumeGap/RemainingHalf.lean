/-
"The Volume Gap at Five-Valent Vertices", the chain at `j₁ = 1/2`: the types of its links, for Lemma C.1
(shape of the chain, `appA_chains.tex`) and Lemma 6.9 (inner and outer pairs, `sec6_tone.tex`).
The final statements are in `Remaining.lean`.
-/
import VolumeGap.HalfChain

namespace VolumeGap

open Matrix Finset

/-- The link of the chain at the label `l` is of type `X`: it joins the sites number `l - 1` and `l` and
raises the label `2b` of the first pair by two. -/
def IsXLink (a₂ a₃ l : ℕ) : Prop := halfSite a₂ a₃ l = halfSite a₂ a₃ (l - 1) + (2, 0)

/-- The link of the chain at the label `l` is of type `D`: it raises the label `2c` of the second pair. -/
def IsDLink (a₂ a₃ l : ℕ) : Prop := halfSite a₂ a₃ l = halfSite a₂ a₃ (l - 1) + (0, 2)

lemma isXLink_iff {a₂ a₃ l : ℕ} (hl : 1 ≤ l) : IsXLink a₂ a₃ l ↔ (l + a₂ + a₃) % 2 = 0 := by
  unfold IsXLink halfSite
  split_ifs <;> simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] <;> omega

lemma isDLink_iff {a₂ a₃ l : ℕ} (hl : 1 ≤ l) : IsDLink a₂ a₃ l ↔ (l + a₂ + a₃) % 2 = 1 := by
  unfold IsDLink halfSite
  split_ifs <;> simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add] <;> omega

lemma halfPairLink_sq {a b l : ℕ} (h1 : pairLow a b ≤ l) (h2 : l ≤ pairHigh a b) :
    halfPairLink a b l ^ 2 =
      ((pairHigh a b : ℝ) ^ 2 - (l : ℝ) ^ 2) * ((l : ℝ) ^ 2 - (pairLow a b : ℝ) ^ 2) / 16 := by
  have e1 : (pairHigh a b : ℝ) = (a : ℝ) + b + 2 := by unfold pairHigh; push_cast; ring
  have e2 : (pairLow a b : ℝ) ^ 2 = ((a : ℝ) - b) ^ 2 := by
    unfold pairLow
    rcases Nat.le_total a b with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]
  have h1' : (pairLow a b : ℝ) ≤ l := by exact_mod_cast h1
  have h2' : (l : ℝ) ≤ pairHigh a b := by exact_mod_cast h2
  have h3 : 0 ≤ ((pairHigh a b : ℝ) ^ 2 - (l : ℝ) ^ 2) * ((l : ℝ) ^ 2 - (pairLow a b : ℝ) ^ 2) :=
    mul_nonneg (sub_nonneg.2 (pow_le_pow_left₀ (Nat.cast_nonneg _) h2' 2))
      (sub_nonneg.2 (pow_le_pow_left₀ (Nat.cast_nonneg _) h1' 2))
  unfold halfPairLink
  rw [← e1, ← e2, div_pow, Real.sq_sqrt h3]
  norm_num

lemma halfPairLink_pos {a b l : ℕ} (h1 : pairLow a b < l) (h2 : l < pairHigh a b) :
    0 < halfPairLink a b l := by
  have h1' : (pairLow a b : ℝ) < l := by exact_mod_cast h1
  have h2' : (l : ℝ) < pairHigh a b := by exact_mod_cast h2
  refine lt_of_le_of_ne (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) fun h => ?_
  have h3 := halfPairLink_sq h1.le h2.le
  rw [← h] at h3
  have : 0 < ((pairHigh a b : ℝ) ^ 2 - (l : ℝ) ^ 2) * ((l : ℝ) ^ 2 - (pairLow a b : ℝ) ^ 2) :=
    mul_pos (sub_pos.2 (pow_lt_pow_left₀ h2' (Nat.cast_nonneg _) (by norm_num)))
      (sub_pos.2 (pow_lt_pow_left₀ h1' (Nat.cast_nonneg _) (by norm_num)))
  linarith

/-- What `omega` needs about the four labels: their parities, and the definitions of `m` and `n`. -/
lemma half_labels (a₂ a₃ a₄ a₅ : ℕ) :
    pairLow a₂ a₃ % 2 = (a₂ + a₃) % 2 ∧ pairHigh a₂ a₃ % 2 = (a₂ + a₃) % 2 ∧
    pairLow a₄ a₅ % 2 = (a₄ + a₅) % 2 ∧ pairHigh a₄ a₅ % 2 = (a₄ + a₅) % 2 ∧
    (halfLow a₂ a₃ a₄ a₅ = pairLow a₂ a₃ ∧ pairLow a₄ a₅ ≤ pairLow a₂ a₃ ∨
      halfLow a₂ a₃ a₄ a₅ = pairLow a₄ a₅ ∧ pairLow a₂ a₃ ≤ pairLow a₄ a₅) ∧
    (halfHigh a₂ a₃ a₄ a₅ = pairHigh a₂ a₃ ∧ pairHigh a₂ a₃ ≤ pairHigh a₄ a₅ ∨
      halfHigh a₂ a₃ a₄ a₅ = pairHigh a₄ a₅ ∧ pairHigh a₄ a₅ ≤ pairHigh a₂ a₃) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pairLow; omega
  · unfold pairHigh; omega
  · unfold pairLow; omega
  · unfold pairHigh; omega
  · unfold halfLow; omega
  · unfold halfHigh; omega

/-- Who owns `m` and `n`, read at the first link. -/
lemma own_first {a₂ a₃ a₄ a₅ : ℕ} (hpar : (1 + a₂ + a₃ + a₄ + a₅) % 2 = 0) :
    ((halfLow a₂ a₃ a₄ a₅ + 1 + a₂ + a₃) % 2 = 0 ∧ pairLow a₂ a₃ < halfLow a₂ a₃ a₄ a₅ ∧
      pairLow a₄ a₅ = halfLow a₂ a₃ a₄ a₅) ∨
    ((halfLow a₂ a₃ a₄ a₅ + 1 + a₂ + a₃) % 2 = 1 ∧ pairLow a₄ a₅ < halfLow a₂ a₃ a₄ a₅ ∧
      pairLow a₂ a₃ = halfLow a₂ a₃ a₄ a₅) := by
  obtain ⟨p1, -, p3, -, hl, -⟩ := half_labels a₂ a₃ a₄ a₅
  generalize halfLow a₂ a₃ a₄ a₅ = m at *
  generalize pairLow a₂ a₃ = x at *
  generalize pairLow a₄ a₅ = y at *
  rcases hl with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · right; refine ⟨?_, ?_, rfl⟩ <;> omega
  · left; refine ⟨?_, ?_, rfl⟩ <;> omega

lemma own_last {a₂ a₃ a₄ a₅ : ℕ} (hpar : (1 + a₂ + a₃ + a₄ + a₅) % 2 = 0) :
    ((halfHigh a₂ a₃ a₄ a₅ + 1 + a₂ + a₃) % 2 = 0 ∧ halfHigh a₂ a₃ a₄ a₅ < pairHigh a₂ a₃ ∧
      pairHigh a₄ a₅ = halfHigh a₂ a₃ a₄ a₅) ∨
    ((halfHigh a₂ a₃ a₄ a₅ + 1 + a₂ + a₃) % 2 = 1 ∧ halfHigh a₂ a₃ a₄ a₅ < pairHigh a₄ a₅ ∧
      pairHigh a₂ a₃ = halfHigh a₂ a₃ a₄ a₅) := by
  obtain ⟨-, p2, -, p4, -, hh⟩ := half_labels a₂ a₃ a₄ a₅
  generalize halfHigh a₂ a₃ a₄ a₅ = n at *
  generalize pairHigh a₂ a₃ = x at *
  generalize pairHigh a₄ a₅ = y at *
  rcases hh with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · right; refine ⟨?_, ?_, rfl⟩ <;> omega
  · left; refine ⟨?_, ?_, rfl⟩ <;> omega

/-- The ratio of an inner link at `L` to the outer link at `L + 1`. -/
lemma inner_outer_ratio {a b a' b' L m n : ℕ} (hm : pairLow a b = m) (hn : pairHigh a b = n)
    (hm' : pairLow a' b' + 1 ≤ m) (hn' : n + 1 ≤ pairHigh a' b') (h1 : m < L) (h2 : L + 1 < n) :
    0 < halfPairLink a' b' (L + 1) ∧
    (2 * halfPairLink a b L) ^ 2 / (2 * halfPairLink a' b' (L + 1)) ^ 2 ≤
      ((n : ℝ) + L) / (n + L + 2) * (((L : ℝ) - m) / (L - m + 2)) := by
  have hpos := halfPairLink_pos (a := a') (b := b') (l := L + 1) (by omega) (by omega)
  refine ⟨hpos, ?_⟩
  have r1 : (m : ℝ) + 1 ≤ L := by exact_mod_cast h1
  have r2 : (L : ℝ) + 2 ≤ n := by exact_mod_cast h2
  have r3 : (pairLow a' b' : ℝ) + 1 ≤ m := by exact_mod_cast hm'
  have r4 : (n : ℝ) + 1 ≤ pairHigh a' b' := by exact_mod_cast hn'
  have r5 : (0 : ℝ) ≤ pairLow a' b' := Nat.cast_nonneg _
  have e1 := halfPairLink_sq (a := a) (b := b) (l := L) (by omega) (by omega)
  have e2 := halfPairLink_sq (a := a') (b := b') (l := L + 1) (by omega) (by omega)
  rw [hm, hn] at e1
  have lb : ((n : ℝ) - L) * (n + L + 2) * ((L - m + 2) * (L + m)) / 16 ≤ halfPairLink a' b' (L + 1) ^ 2 := by
    rw [e2]
    push_cast
    refine div_le_div_of_nonneg_right (mul_le_mul ?_ ?_ ?_ ?_) (by norm_num)
    · nlinarith
    · nlinarith
    · exact mul_nonneg (by linarith) (by linarith)
    · nlinarith
  have p1 : (0 : ℝ) < n - L := by linarith
  have p2 : (0 : ℝ) < n + L + 2 := by linarith
  have p3 : (0 : ℝ) < L - m + 2 := by linarith
  have p4 : (0 : ℝ) < L + m := by linarith
  have p5 : 0 < ((n : ℝ) - L) * (n + L + 2) * ((L - m + 2) * (L + m)) / 16 := by positivity
  rw [mul_pow, mul_pow, mul_div_mul_left _ _ (by norm_num), e1]
  refine (div_le_div_of_nonneg_left ?_ p5 lb).trans (le_of_eq ?_)
  · have : (0 : ℝ) ≤ L - m := by linarith
    have : ((n : ℝ) ^ 2 - L ^ 2) * ((L : ℝ) ^ 2 - m ^ 2) = (n - L) * (n + L) * ((L - m) * (L + m)) := by ring
    rw [this]; positivity
  · field_simp
    ring

end VolumeGap

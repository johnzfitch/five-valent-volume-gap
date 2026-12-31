/-
The slices `j₁ = 3/2` and `j₁ = 2`, small legs: the gap for all legs of a block.
-/
import VolumeGap.EqualWeightsSweepSecond
import VolumeGap.EqualWeightsMid

namespace VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The gap from a successful block. -/
theorem gap_of_blk (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607) {ex : Bool}
    {G G' m N0 N1 M M' B0 B1 : ℤ} {ths : List (ℤ × ℤ)}
    (hG3 : S = 3 → G = 1141 ∧ G' = 1141) (hG4 : S = 4 → G = 1299 ∧ G' = 866)
    (hm : (a₂ : ℤ) - a₃ = m ∨ (a₃ : ℤ) - a₂ = m) (hM' : (a₄ : ℤ) - a₅ = M' ∨ (a₅ : ℤ) - a₄ = M')
    (hm0 : 0 ≤ m) (hN0 : 0 ≤ N0) (hN : N0 ≤ a₄ + a₅ + 2) (hN1 : (a₄ : ℤ) + a₅ + 2 ≤ N1) (hM0 : 0 ≤ M) (hM : M ≤ M')
    (hB0 : 2 ≤ B0 ∨ B0 = 1 ∧ m = 1) (hMB : M ≤ B0 + S - 2) (hmB : m ≤ B0)
    (hB1 : 3 ≤ B1) (hMB1 : M ≤ B1 + S - 4) (hmB1 : m ≤ B1)
    (hcol : ∀ B, ColA S a₂ a₃ a₄ a₅ B → B0 ≤ B ∧ (B - B0) % 2 = 0)
    (hcolX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → B1 ≤ B ∧ (B - B1) % 2 = 0)
    (hex : ex = false ∧ 2 ≤ B0 ∨ N0 = a₄ + a₅ + 2 ∧ N1 = a₄ + a₅ + 2 ∧ M = M' ∧
      (∀ i : ℕ, ColA S a₂ a₃ a₄ a₅ (B0 + 2 * i + 2) → ColA S a₂ a₃ a₄ a₅ (B0 + 2 * i)) ∧
      ∀ i : ℕ, ColX S a₂ a₃ a₄ a₅ (B1 + 2 * i + 2) → ColX S a₂ a₃ a₄ a₅ (B1 + 2 * i))
    (hc : blk ex S G G' (a₂ + a₃ + 2) m N0 N1 M B0 B1 ths = true) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  unfold blk at hc
  rw [List.any_eq_true] at hc
  obtain ⟨e, -, hc⟩ := hc
  simp only [fI_eq, Bool.and_eq_true, posB_iff] at hc
  obtain ⟨⟨p1, p2⟩, hX, hA⟩ := hc
  obtain ⟨hg0, hg1, hg2⟩ := scale_mid hS h3 h4 (G0 := G) (G1 := G')
    (fun h => by obtain ⟨h5, h6⟩ := hG3 h; rw [h5, h6]; norm_num)
    (fun h => by obtain ⟨h5, h6⟩ := hG4 h; rw [h5, h6]; norm_num)
  have q1 : 0 < 2 * e.1 := by omega
  have q1' : (0 : ℝ) < ((2 * e.1 : ℤ) : ℝ) := by exact_mod_cast q1
  have q2' : (0 : ℝ) < ((e.2 * (a₂ + a₃ + 2) : ℤ) : ℝ) := by exact_mod_cast p2
  have hd : 0 < e.2 * (a₂ + a₃ + 2) * (S : ℤ) - 2 * (2 * e.1) * (S - 1) := by
    have := hA
    simp only [swA, fI_eq, Bool.and_eq_true, posB_iff] at this
    exact this.1
  refine gap_of_chains hS hg0 (div_pos q1' q2') ?_
    (first_sweep hS hg1 hm hM' hm0 hN0 hN hN1 hM0 hM q1 p2 hB0 hMB hmB hcol
      (hex.imp id fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) hA)
    (second_sweep hS hg2 hm hM' hm0 hN1 hM0 hM q1 p2 hB1 hMB1 hmB1 hcolX
      (hex.imp And.left fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩) hX)
  have hS0 : (0 : ℝ) < S := by rcases hS with rfl | rfl <;> norm_num
  have hd' : (0 : ℝ) < ((e.2 * (a₂ + a₃ + 2) : ℤ) : ℝ) * S - 2 * ((2 * e.1 : ℤ) : ℝ) * (S - 1) := by exact_mod_cast hd
  generalize ((e.2 * (a₂ + a₃ + 2) : ℤ) : ℝ) = x at *
  generalize ((2 * e.1 : ℤ) : ℝ) = y at *
  rw [show 1 - y / x * (((S : ℝ) - 1) / (S / 2)) = (x * S - 2 * y * (S - 1)) / (x * S) by field_simp]
  positivity

/-- The two differences: equal legs in the first pair, or `S` or more apart. -/
def Apart (S m M' : ℤ) : Prop := m = 0 ∧ 0 ≤ M' ∧ (S = 3 → 1 ≤ M') ∨ 1 ≤ m ∧ m + S ≤ M'

/-- The first columns of the two chains. -/
lemma cols_apart (hS : S = 3 ∨ S = 4) {m M' : ℤ}
    (hm : (a₂ : ℤ) - a₃ = m ∨ (a₃ : ℤ) - a₂ = m) (hM' : (a₄ : ℤ) - a₅ = M' ∨ (a₅ : ℤ) - a₄ = M')
    (h : Apart S m M') :
    (∀ B, ColA S a₂ a₃ a₄ a₅ B → m + 2 ≤ B ∧ (B - (m + 2)) % 2 = 0) ∧
      ∀ B, ColX S a₂ a₃ a₄ a₅ B → (if m = 0 then 4 else m + 6) ≤ B ∧ (B - (if m = 0 then 4 else m + 6)) % 2 = 0 := by
  constructor <;> intro B hB <;> have hB := mem_gridSite.1 hB <;> dsimp only at hB <;> unfold Apart at h
  · rcases hS with rfl | rfl <;> omega
  · split_ifs <;> rcases hS with rfl | rfl <;> omega

/-- A block of the families. -/
theorem gap_of_fam (hS : S = 3 ∨ S = 4) {g : ℝ} (h3 : S = 3 → g = 3.7) (h4 : S = 4 → g = 4.5579607)
    {G G' m N0 N1 M M' B1 : ℤ} {ths : List (ℤ × ℤ)}
    (hG3 : S = 3 → G = 1141 ∧ G' = 1141) (hG4 : S = 4 → G = 1299 ∧ G' = 866)
    (hm : (a₂ : ℤ) - a₃ = m ∨ (a₃ : ℤ) - a₂ = m) (hM' : (a₄ : ℤ) - a₅ = M' ∨ (a₅ : ℤ) - a₄ = M')
    (h : Apart S m M') (hN0 : 0 ≤ N0) (hN : N0 ≤ a₄ + a₅ + 2) (hN1 : (a₄ : ℤ) + a₅ + 2 ≤ N1)
    (hM : m = 0 ∧ 0 ≤ M ∧ M ≤ M' ∧ M ≤ 2 ∨ 1 ≤ m ∧ M = m + S) (hB1 : B1 = if m = 0 then 4 else m + 6)
    (hc : blk false S G G' (a₂ + a₃ + 2) m N0 N1 M (m + 2) B1 ths = true) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  obtain ⟨c1, c2⟩ := cols_apart hS hm hM' h
  rw [← hB1] at c2
  have hS1 : (S : ℤ) = 3 ∨ (S : ℤ) = 4 := by rcases hS with rfl | rfl <;> simp
  unfold Apart at h
  have b1 : m = 0 ∧ B1 = 4 ∨ 1 ≤ m ∧ B1 = m + 6 := by rw [hB1]; split_ifs <;> omega
  exact gap_of_blk hS h3 h4 hG3 hG4 hm hM' (by omega) hN0 hN hN1 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) c1 c2 (Or.inl ⟨rfl, by omega⟩) hc

end VolumeGap

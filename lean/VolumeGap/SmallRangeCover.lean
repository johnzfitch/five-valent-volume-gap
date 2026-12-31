/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: a list of blocks that covers the pairs of
smallest legs proves the claim for one common spin.
-/
import VolumeGap.SmallRangeBlock
import VolumeGap.SmallRangeFree
import VolumeGap.SmallRangeList

namespace VolumeGap.SmallRange

lemma cov_spec {t : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (h : cov t L = true) {a u : ℕ} (ha : 2 ≤ a) (hau : a ≤ u) (hu : u ≤ 38) :
    ∃ b ∈ L, b.1 = t ∧ b.2.1 ≤ a ∧ a < b.2.1 + b.2.2.1 ∧ b.2.2.2.1 ≤ u ∧ u < b.2.2.2.1 + b.2.2.2.2 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (ha.trans hau)
  have hlt : ∀ m n : ℕ, Nat.blt m n = true ↔ m < n := fun m n => ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
  have hle : ∀ m n : ℕ, Nat.ble m n = true ↔ m ≤ n := fun m n => ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h i (List.mem_range.2 (by omega))) j (List.mem_range.2 (by omega))
  rw [Bool.or_eq_true, hlt] at h1
  obtain ⟨b, hb, h2⟩ := List.any_eq_true.1 (h1.resolve_left (by omega))
  simp only [Bool.and_eq_true, hlt, hle] at h2
  obtain ⟨⟨⟨⟨h3, h4⟩, h5⟩, h6⟩, h7⟩ := h2
  exact ⟨b, hb, Nat.eq_of_beq_eq_true h3, h4, h5, h6, h7⟩

/-- The claim for `S` from its blocks. -/
theorem chk_of {S e : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (hL : Ok S e L) (hS : 6 ≤ S) (hS' : S ≤ 38) (he : 4 ≤ e) (he' : e ≤ 8)
    (h0 : cov 0 L = true) (h1 : S % 2 = 1 → cov 1 L = true) : Chk S := by
  intro a z u v ha haz hz hau huv hv hs hpar hn
  obtain ⟨t, ht, htS⟩ : ∃ t, (z - a) % 2 = t ∧ (t = 0 ∨ t = 1 ∧ S % 2 = 1) := ⟨_, rfl, by omega⟩
  have hc : cov t L = true := by
    rcases htS with rfl | ⟨rfl, h⟩
    · exact h0
    · exact h1 h
  obtain ⟨b, hb, b1, b2, b3, b4, b5⟩ := cov_spec hc ha hau (huv.trans hv)
  have hk := hL.mem hb
  rw [b1] at hk
  exact block_sound hk hS hS' he he' htS b2 b3 haz hz ht b4 b5 huv hv (by omega) hn

end VolumeGap.SmallRange

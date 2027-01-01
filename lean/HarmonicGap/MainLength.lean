/-
The effective length of the first level of the half-step family for each odd shift.
-/
import PhaseRule.IntegralSorted
import HalfStrip.Main

namespace HarmonicGap.MainLength

open HalfStrip FreeEnd PhaseRule PhaseRule.IntegralLength PhaseRule.IntegralSorted Filter Topology

theorem family_length {lam : ℤ} (hl : Odd lam) : HasLength (fun c => familySigma lam c 0) (if 0 < lam then Real.pi / 2 else Real.pi)
    (base - harmonic ((lam.natAbs - 1) / 2)) := by
  classical
  have hpar : (lam - (1 : ℕ)) % 2 = 0 := by obtain ⟨k, rfl⟩ := hl; push_cast; omega
  have h := half_sigma (m := 0) (dn := 1) hpar odd_one
  rw [show (2 * 0 + 1 - 1) / 2 = 0 by rfl, show ((2 * ((0 : ℕ) : ℤ) - (1 : ℕ)).natAbs - 1) / 2 = 0 by rfl, harmonic_zero, Rat.cast_zero, zero_add,
    zero_add] at h
  have h1 : (if Xor (1 < 2 * 0) (0 < lam) then Real.pi / 2 else Real.pi) = if 0 < lam then Real.pi / 2 else Real.pi :=
    if_congr (by simp [Xor]) rfl rfl
  rw [h1] at h
  exact h.congr fun c hc => (familySigma_eq hl hc 0).symm

/-- The shift `2k + 1` with `k ≥ 0`. -/
theorem nat_length (k : ℕ) : HasLength (fun c => familySigma (2 * k + 1) c 0) (Real.pi / 2) (base - harmonic k) := by
  have h := family_length (lam := 2 * k + 1) ⟨k, rfl⟩
  rw [ite_eq_left (by omega), show ((2 * (k : ℤ) + 1).natAbs - 1) / 2 = k by omega] at h
  push_cast at h
  exact h

theorem one_length : HasLength (fun c => familySigma 1 c 0) (Real.pi / 2) base := by
  simpa using nat_length 0

end HarmonicGap.MainLength

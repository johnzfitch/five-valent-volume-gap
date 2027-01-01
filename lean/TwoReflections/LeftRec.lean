/-
"Two Reflections at Fixed Common Spin", the left problem: the regular solution of the three-term equation of the moments.

With `t = T + k`, `k ≥ 0`, and the three numbers `T`, `K`, `L` (in the paper `J`, `J ± m`, `n` in some order; the row `t = T` is the first one)
the equation is the recurrence of the Wilson polynomials with the parameters `(1 + T ± K ± L) / 2` in `(y / 2)²`. Its solution is a convolution of
two hypergeometric sequences, the coefficients of the product of two Gauss series. The recurrence is proved with a telescoping certificate.
-/
import PhaseRule.ConnectionGauss
import TwoReflections.LeftCert

namespace TwoReflections.Left

open Finset PhaseRule PhaseRule.Connection

/-- The two sequences. -/
noncomputable def seqA (T K L z : ℂ) : ℕ → ℂ := gaussCoeff ((1 + T + K + L) / 2 + z) ((1 + T + K - L) / 2 + z) (1 + T + K)
noncomputable def seqB (T K L z : ℂ) : ℕ → ℂ := gaussCoeff ((1 + T - K + L) / 2 - z) ((1 + T - K - L) / 2 - z) (1 + T - K)

/-- The solution: the convolution of the two sequences. -/
noncomputable def conv (T K L z : ℂ) (k : ℕ) : ℂ := ∑ j ∈ range (k + 1), seqA T K L z j * seqB T K L z (k - j)

lemma seq_zero (T K L z : ℂ) : seqA T K L z 0 = 1 ∧ seqB T K L z 0 = 1 := by simp [seqA, seqB, gaussCoeff]

lemma conv_zero (T K L z : ℂ) : conv T K L z 0 = 1 := by simp [conv, seq_zero]

variable {T K L : ℂ} (z : ℂ)

lemma seqB_succ (L : ℂ) (i : ℕ) : seqB T K L z (i + 1) = ((1 + T - K + L) / 2 - z + i) * ((1 + T - K - L) / 2 - z + i) /
    ((1 + T - K + i) * (i + 1)) * seqB T K L z i := by
  rw [seqB, gaussCoeff_succ, div_mul_div_comm, add_comm (1 : ℂ) (i : ℂ)]

lemma seqA_succ (L : ℂ) (j : ℕ) : seqA T K L z (j + 1) = ((1 + T + K + L) / 2 + z + j) * ((1 + T + K - L) / 2 + z + j) /
    ((1 + T + K + j) * (j + 1)) * seqA T K L z j := by
  rw [seqA, gaussCoeff_succ, div_mul_div_comm, add_comm (1 : ℂ) (j : ℂ)]

/-- The telescoping quantity. -/
noncomputable def tele (T K L z : ℂ) (k j : ℕ) : ℂ :=
  j * (1 + T + K + (j - 1)) * seqA T K L z j * seqB T K L z (k - j) * cert T K L z k j / (((k - j : ℕ) + 1) * (1 + T - K + (k - j : ℕ)))

lemma tele_step (he : ∀ n : ℕ, 1 + T + K + n ≠ 0) (hf : ∀ n : ℕ, 1 + T - K + n ≠ 0) {k j : ℕ} (hj : j < k) :
    recUp T K k * (seqA T K L z j * seqB T K L z (k + 1 - j)) + recMid T K L z k * (seqA T K L z j * seqB T K L z (k - j)) +
      recDown T L k * (seqA T K L z j * seqB T K L z (k - 1 - j)) = tele T K L z k (j + 1) - tele T K L z k j := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 + j := ⟨k - 1 - j, by omega⟩
  rw [tele, tele, show i + 1 + j + 1 - j = i + 1 + 1 by omega, show i + 1 + j - j = i + 1 by omega, show i + 1 + j - 1 - j = i by omega,
    show i + 1 + j - (j + 1) = i by omega, seqB_succ z L (i + 1), seqB_succ z L i, seqA_succ z L j]
  have h1 : (i : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero i
  have h2 : (i : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (i + 1)
  have h3 : (j : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero j
  have h4 : 1 + T - K + ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast hf (i + 1)
  have h5 : 1 + T - K + ((i : ℂ) + 1 - 1) ≠ 0 := by rw [add_sub_cancel_right]; exact hf i
  have H := cert_step T K L z (i + 1) j (seqA T K L z j) (seqB T K L z i) h1 h2 h4 h5
  simp only [add_sub_cancel_right] at H
  push_cast
  simp only [add_sub_cancel_right]
  rw [H]
  have e : ((j : ℂ) + 1) * (1 + T + K + j) * (((1 + T + K + L) / 2 + z + j) * ((1 + T + K - L) / 2 + z + j) / ((1 + T + K + j) * (j + 1)) *
      seqA T K L z j) = ((1 + T + K + L) / 2 + z + j) * ((1 + T + K - L) / 2 + z + j) * seqA T K L z j := by
    have := he j
    field_simp
  rw [e]

/-- **The recurrence**, for the rows after the first one. -/
theorem conv_rec (he : ∀ n : ℕ, 1 + T + K + n ≠ 0) (hf : ∀ n : ℕ, 1 + T - K + n ≠ 0) (k : ℕ) :
    recUp T K k * conv T K L z (k + 1) + recMid T K L z k * conv T K L z k + (if k = 0 then 0 else recDown T L k * conv T K L z (k - 1)) = 0 := by
  have hd : (if k = 0 then 0 else recDown T L k * conv T K L z (k - 1)) =
      ∑ j ∈ range k, recDown T L k * (seqA T K L z j * seqB T K L z (k - 1 - j)) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [ite_eq_right hk.ne', conv, Nat.sub_add_cancel hk, mul_sum]
  have hs := sum_congr (s₁ := range k) rfl fun j hj => tele_step (L := L) z he hf (mem_range.1 hj)
  rw [sum_range_sub (tele T K L z k), sum_add_distrib, sum_add_distrib, ← hd, ← mul_sum, ← mul_sum] at hs
  have hk1 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have hend := cert_end T K L z k hk1 (he k) (by simpa using hf 0)
  have hB := seqB_succ (T := T) (K := K) z L 0
  have hA := seqA_succ (T := T) (K := K) z L k
  have t0 : tele T K L z k 0 = 0 := by simp [tele]
  have t1 : tele T K L z k k = k * (1 + T + K + (k - 1)) * seqA T K L z k * cert T K L z k k / (1 + T - K) := by
    simp [tele, seq_zero]
  rw [t0, t1] at hs
  rw [conv, conv, sum_range_succ, sum_range_succ, sum_range_succ (fun j => seqA T K L z j * seqB T K L z (k - j)), Nat.sub_self, Nat.sub_self,
    Nat.add_sub_cancel_left, hA, (seq_zero T K L z).2, hB, (seq_zero T K L z).2]
  simp only [Nat.cast_zero, add_zero, zero_add, mul_one]
  linear_combination hs + seqA T K L z k * hend

end TwoReflections.Left

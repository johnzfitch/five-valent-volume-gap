/-
"Two Reflections at Fixed Common Spin", the left problem: the telescoping certificate for the three-term equation of the moments.

With `t = T + k`, `k ≥ 0`, and the three numbers `T`, `K`, `L` (in the paper `J`, `J ± m`, `n` in some order; the row `t = T` is the first one)
the equation is the recurrence of the Wilson polynomials with the parameters `(1 + T ± K ± L) / 2` in `(y / 2)²`. Its solution is a convolution of
two hypergeometric sequences, the coefficients of the product of two Gauss series. The recurrence is proved in `LeftRec.lean`; here are its two
rational identities.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.Basic

namespace TwoReflections.Left

/-- The certificate. -/
noncomputable def cert (T K L z k j : ℂ) : ℂ :=
  (K^3*T + K^3*k/2 + K^3/2 - 3*K^2*T^2 - 11*K^2*T*k/2 - 7*K^2*T/2 - 3*K^2*k^2/2 - 2*K^2*k - K^2/2 - K*L^2*T - K*L^2*k/2 - K*L^2/2 + 3*K*T^3 +
      15*K*T^2*k/2 + 7*K*T^2/2 + 5*K*T*k^2 + 4*K*T*k - K*k^2 - 3*K*k/2 - K/2 + L^2*T^2 + 5*L^2*T*k/2 + 5*L^2*T/2 + 3*L^2*k^2/2 + 3*L^2*k +
      3*L^2/2 - T^4 - 5*T^3*k/2 - T^3/2 - 3*T^2*k^2/2 + 2*T^2*k + 5*T^2/2 + 5*T*k^2 + 15*T*k/2 + 5*T/2 + 2*k^3 + 9*k^2/2 + 3*k +
      z^2*(4*K*T + 2*K*k + 2*K - 4*T^2 - 10*T*k - 10*T - 6*k^2 - 12*k - 6) +
      z*(4*K^2*T + 2*K^2*k + 2*K^2 - 8*K*T^2 - 16*K*T*k - 12*K*T - 6*K*k^2 - 10*K*k - 4*K + 4*T^3 + 14*T^2*k + 10*T^2 + 18*T*k^2 + 26*T*k + 8*T +
        8*k^3 + 18*k^2 + 12*k + 2) + 1/2) +
    j * (3*K^2*T + K^2*k + K^2 - 4*K*T^2 - 6*K*T*k - 4*K*T - L^2*T - L^2*k - L^2 + T^3 + T^2*k - T^2 - 4*T*k - 3*T - 2*k^2 - 3*k +
      z^2*(4*T + 4*k + 4) + z*(8*K*T + 4*K*k + 4*K - 8*T^2 - 20*T*k - 16*T - 12*k^2 - 20*k - 8) - 1) +
    j^2 * (2*K*T + z*(4*T + 4*k + 4))

/-- The coefficients of the recurrence, multiplied by `(t + 1) (2 t + 1)`. -/
noncomputable def recUp (T K k : ℂ) : ℂ := 2 * (k + 1) * (2 * T + k + 1) * (T + k + 1 - K) * (T + k + 1 + K)
noncomputable def recMid (T K L z k : ℂ) : ℂ :=
  (T + k + 1) * (2 * (T + k) + 1) * (K ^ 2 + L ^ 2 + T ^ 2 - 2 * (T + k) * (T + k + 1) - 1 - 4 * z ^ 2)
noncomputable def recDown (T L k : ℂ) : ℂ := 2 * (T + k + 1) * (T + k) * (T + k - L) * (T + k + L)

/-- The step of the telescoping sum, in terms of `α = A_j`, `b = B_{i-1}`, `k = i + j`. -/
lemma cert_step (T K L z i j α b : ℂ) (hi : i ≠ 0) (hi1 : i + 1 ≠ 0) (hf : 1 + T - K + i ≠ 0) (hf' : 1 + T - K + (i - 1) ≠ 0) :
    recUp T K (i + j) * (α * (((1 + T - K + L) / 2 - z + i) * ((1 + T - K - L) / 2 - z + i) / ((1 + T - K + i) * (i + 1)) *
        (((1 + T - K + L) / 2 - z + (i - 1)) * ((1 + T - K - L) / 2 - z + (i - 1)) / ((1 + T - K + (i - 1)) * i) * b))) +
      recMid T K L z (i + j) * (α * (((1 + T - K + L) / 2 - z + (i - 1)) * ((1 + T - K - L) / 2 - z + (i - 1)) /
        ((1 + T - K + (i - 1)) * i) * b)) + recDown T L (i + j) * (α * b) =
      ((1 + T + K + L) / 2 + z + j) * ((1 + T + K - L) / 2 + z + j) * α * b * cert T K L z (i + j) (j + 1) / (i * (1 + T - K + (i - 1))) -
        j * (1 + T + K + (j - 1)) * α * (((1 + T - K + L) / 2 - z + (i - 1)) * ((1 + T - K - L) / 2 - z + (i - 1)) /
        ((1 + T - K + (i - 1)) * i) * b) * cert T K L z (i + j) j / ((i + 1) * (1 + T - K + i)) := by
  generalize hF : 1 + T - K + i = F at *
  generalize hG : 1 + T - K + (i - 1) = G at *
  generalize hI : i + 1 = I at *
  rw [recUp, recMid, recDown, cert, cert]
  field_simp
  subst hF hG hI
  ring

/-- The two last terms of the sum close the telescope. -/
lemma cert_end (T K L z k : ℂ) (hk : k + 1 ≠ 0) (he : 1 + T + K + k ≠ 0) (hf : 1 + T - K ≠ 0) :
    recUp T K k * (((1 + T - K + L) / 2 - z) * ((1 + T - K - L) / 2 - z) / (1 + T - K)) + recMid T K L z k +
      recUp T K k * (((1 + T + K + L) / 2 + z + k) * ((1 + T + K - L) / 2 + z + k) / ((1 + T + K + k) * (k + 1))) +
      k * (1 + T + K + (k - 1)) * cert T K L z k k / (1 + T - K) = 0 := by
  generalize hF : 1 + T - K = F at *
  generalize hG : 1 + T + K + k = G at *
  generalize hI : k + 1 = I at *
  rw [recUp, recMid, cert]
  field_simp
  subst hF hG hI
  ring

end TwoReflections.Left

/-
Generated: the gain of a column, by a polynomial with nonnegative coefficients.
-/
import VolumeGap.EqualWeightsTailDefs

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace VolumeGap

set_option maxHeartbeats 800000 in
private lemma vI1_DG_frac {y m n N2 M2 : ℝ} (hy : 0 ≤ y) :
    tV1 2 (n^2) (m^2) N2 M2 (2 + y) - (N2 - n^2) / 2 =
      (8*M2*N2*y^5 + 96*M2*N2*y^4 + 428*M2*N2*y^3 + 860*M2*N2*y^2 + 732*M2*N2*y + 180*M2*N2 + 8*M2*y^7 + 112*M2*y^6 +
      656*M2*y^5 + 2080*M2*y^4 + 3848*M2*y^3 + 4144*M2*y^2 + 2400*M2*y + 576*M2 + 8*N2*y^7 + 108*N2*y^6 + 608*N2*y^5 +
      1849*N2*y^4 + 3280*N2*y^3 + 3394*N2*y^2 + 1896*N2*y + 441*N2 - 8*m^2*n^2*y^5 - 64*m^2*n^2*y^4 - 172*m^2*n^2*y^3
      - 180*m^2*n^2*y^2 - 60*m^2*n^2*y + 4*m^2*n^2 - 8*m^2*y^7 - 112*m^2*y^6 - 656*m^2*y^5 - 2080*m^2*y^4 -
      3848*m^2*y^3 - 4144*m^2*y^2 - 2400*m^2*y - 576*m^2 - 8*n^2*y^7 - 108*n^2*y^6 - 608*n^2*y^5 - 1849*n^2*y^4 -
      3280*n^2*y^3 - 3394*n^2*y^2 - 1896*n^2*y - 441*n^2 + 32*y^8 + 512*y^7 + 3496*y^6 + 13280*y^5 + 30640*y^4 +
      43904*y^3 + 38120*y^2 + 18336*y + 3744) / (2*(2*y + 3)*(2*y + 5)*(y + 1)^2*(y + 3)^2) := by
  simp only [tV1, tU, tR1, tE1_two, tP]
  try rw [show 2 * (2 + y - 1) + 3 = 2*y + 5 by ring]
  try rw [show 2 * (2 + y - 1) + 1 = 2*y + 3 by ring]
  try rw [show 2 + y - 1 + (2 - 2) = y + 1 by ring]
  try rw [show 2 * (2 + y) - 1 = 2*y + 3 by ring]
  try rw [show 2 * (2 + y) + 1 = 2*y + 5 by ring]
  try rw [show 2 + y + (2 - 2) = y + 2 by ring]
  try rw [show 2 + y - 1 + 1 = y + 2 by ring]
  field_simp
  ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private lemma vI1_DG_poly {k i j ga mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hga : 0 ≤ ga) (hmu : 0 ≤ mu) :
    0 ≤ 8*((5/2 + k)^2 + mu)*((13/2 + k + i + j)^2 + ga)*(3/2 + k + i)^5 + 96*((5/2 + k)^2 + mu)*((13/2 + k + i + j)^2
      + ga)*(3/2 + k + i)^4 + 428*((5/2 + k)^2 + mu)*((13/2 + k + i + j)^2 + ga)*(3/2 + k + i)^3 + 860*((5/2 + k)^2 +
      mu)*((13/2 + k + i + j)^2 + ga)*(3/2 + k + i)^2 + 732*((5/2 + k)^2 + mu)*((13/2 + k + i + j)^2 + ga)*(3/2 + k +
      i) + 180*((5/2 + k)^2 + mu)*((13/2 + k + i + j)^2 + ga) + 8*((5/2 + k)^2 + mu)*(3/2 + k + i)^7 + 112*((5/2 +
      k)^2 + mu)*(3/2 + k + i)^6 + 656*((5/2 + k)^2 + mu)*(3/2 + k + i)^5 + 2080*((5/2 + k)^2 + mu)*(3/2 + k + i)^4 +
      3848*((5/2 + k)^2 + mu)*(3/2 + k + i)^3 + 4144*((5/2 + k)^2 + mu)*(3/2 + k + i)^2 + 2400*((5/2 + k)^2 + mu)*(3/2
      + k + i) + 576*((5/2 + k)^2 + mu) + 8*((13/2 + k + i + j)^2 + ga)*(3/2 + k + i)^7 + 108*((13/2 + k + i + j)^2 +
      ga)*(3/2 + k + i)^6 + 608*((13/2 + k + i + j)^2 + ga)*(3/2 + k + i)^5 + 1849*((13/2 + k + i + j)^2 + ga)*(3/2 +
      k + i)^4 + 3280*((13/2 + k + i + j)^2 + ga)*(3/2 + k + i)^3 + 3394*((13/2 + k + i + j)^2 + ga)*(3/2 + k + i)^2 +
      1896*((13/2 + k + i + j)^2 + ga)*(3/2 + k + i) + 441*((13/2 + k + i + j)^2 + ga) - 8*(1/2 + k)^2*(9/2 + k + i +
      j)^2*(3/2 + k + i)^5 - 64*(1/2 + k)^2*(9/2 + k + i + j)^2*(3/2 + k + i)^4 - 172*(1/2 + k)^2*(9/2 + k + i +
      j)^2*(3/2 + k + i)^3 - 180*(1/2 + k)^2*(9/2 + k + i + j)^2*(3/2 + k + i)^2 - 60*(1/2 + k)^2*(9/2 + k + i +
      j)^2*(3/2 + k + i) + 4*(1/2 + k)^2*(9/2 + k + i + j)^2 - 8*(1/2 + k)^2*(3/2 + k + i)^7 - 112*(1/2 + k)^2*(3/2 +
      k + i)^6 - 656*(1/2 + k)^2*(3/2 + k + i)^5 - 2080*(1/2 + k)^2*(3/2 + k + i)^4 - 3848*(1/2 + k)^2*(3/2 + k + i)^3
      - 4144*(1/2 + k)^2*(3/2 + k + i)^2 - 2400*(1/2 + k)^2*(3/2 + k + i) - 576*(1/2 + k)^2 - 8*(9/2 + k + i +
      j)^2*(3/2 + k + i)^7 - 108*(9/2 + k + i + j)^2*(3/2 + k + i)^6 - 608*(9/2 + k + i + j)^2*(3/2 + k + i)^5 -
      1849*(9/2 + k + i + j)^2*(3/2 + k + i)^4 - 3280*(9/2 + k + i + j)^2*(3/2 + k + i)^3 - 3394*(9/2 + k + i +
      j)^2*(3/2 + k + i)^2 - 1896*(9/2 + k + i + j)^2*(3/2 + k + i) - 441*(9/2 + k + i + j)^2 + 32*(3/2 + k + i)^8 +
      512*(3/2 + k + i)^7 + 3496*(3/2 + k + i)^6 + 13280*(3/2 + k + i)^5 + 30640*(3/2 + k + i)^4 + 43904*(3/2 + k +
      i)^3 + 38120*(3/2 + k + i)^2 + 18336*(3/2 + k + i) + 3744 := by
  ring_nf
  positivity

theorem vI1_DG {m c n N2 M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 3 ≤ c) (hn : c + 1 ≤ n) (hN : (n + 2)^2 ≤ N2)
    (hM : (m + 2)^2 ≤ M2) : (N2 - n^2) / 2 ≤ tV1 2 (n^2) (m^2) N2 M2 c := by
  have h := vI1_DG_poly (k := m - 1/2) (i := c - m - 3) (j := n - c - 1) (ga := N2 - (n + 2)^2)
    (mu := M2 - (m + 2)^2) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have e := vI1_DG_frac (y := c - 2) (m := m) (n := n) (N2 := N2) (M2 := M2) (by linarith)
  rw [add_sub_cancel] at e
  rw [← sub_nonneg, e]
  have hc1 : 0 ≤ c - 2 := by linarith
  refine div_nonneg ?_ (by positivity)
  rw [show 3/2 + (m - 1/2) + (c - m - 3) = c - 2 by ring, show 1/2 + (m - 1/2) = m by ring,
    show 9/2 + (m - 1/2) + (c - m - 3) + (n - c - 1) = n by ring,
    show (13/2 + (m - 1/2) + (c - m - 3) + (n - c - 1))^2 + (N2 - (n + 2)^2) = N2 by ring,
    show (5/2 + (m - 1/2))^2 + (M2 - (m + 2)^2) = M2 by ring] at h
  exact h

end VolumeGap

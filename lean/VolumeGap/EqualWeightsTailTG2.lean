/-
Generated: the gain of a column, by a polynomial with nonnegative coefficients.
-/
import VolumeGap.EqualWeightsTailDefs

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace VolumeGap

set_option maxHeartbeats 800000 in
private lemma vI0_TG_frac {y m n N2 M2 : ℝ} (hy : 0 ≤ y) :
    tV0 (3/2) (n^2) (m^2) N2 M2 (1 + y) - (N2 - n^2) / 2 =
      (128*M2*N2*y^5 + 992*M2*N2*y^4 + 2992*M2*N2*y^3 + 4368*M2*N2*y^2 + 3072*M2*N2*y + 832*M2*N2 + 128*M2*y^7 +
      1568*M2*y^6 + 8144*M2*y^5 + 23240*M2*y^4 + 39332*M2*y^3 + 39452*M2*y^2 + 21696*M2*y + 5040*M2 + 128*N2*y^7 +
      1504*N2*y^6 + 7472*N2*y^5 + 20312*N2*y^4 + 32556*N2*y^3 + 30668*N2*y^2 + 15648*N2*y + 3312*N2 - 128*m^2*n^2*y^5
      - 1248*m^2*n^2*y^4 - 4784*m^2*n^2*y^3 - 9016*m^2*n^2*y^2 - 8364*m^2*n^2*y - 3060*m^2*n^2 - 128*m^2*y^7 -
      1568*m^2*y^6 - 8144*m^2*y^5 - 23240*m^2*y^4 - 39332*m^2*y^3 - 39452*m^2*y^2 - 21696*m^2*y - 5040*m^2 -
      128*n^2*y^7 - 1504*n^2*y^6 - 7472*n^2*y^5 - 20312*n^2*y^4 - 32556*n^2*y^3 - 30668*n^2*y^2 - 15648*n^2*y -
      3312*n^2 - 256*y^8 - 3584*y^7 - 21752*y^6 - 74732*y^5 - 158918*y^4 - 214109*y^3 - 178399*y^2 - 84000*y - 17100)
      / (16*(y + 2)^3*(2*y + 3)^3) := by
  simp only [tV0, tU, tR0, tE0, tP]
  try rw [show 2 * (1 + y - 1) + 2 * (3/2) - 1 = 2*y + 2 by ring]
  try rw [show 2 * (1 + y) + 2 * (3/2) - 1 = 2*y + 4 by ring]
  try rw [show 2 * (1 + y - 1) + 3 = 2*y + 3 by ring]
  try rw [show 1 + y - 1 + (3/2) = y + 3/2 by ring]
  try rw [show 1 + y - 1 + 1 = y + 1 by ring]
  field_simp
  ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
private lemma vI0_TG_poly {k i j ga mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hga : 0 ≤ ga) (hmu : 0 ≤ mu) :
    0 ≤ 128*((2 + k)^2 + mu)*((4 + k + i + j)^2 + ga)*(1/2 + k + i)^5 + 992*((2 + k)^2 + mu)*((4 + k + i + j)^2 +
      ga)*(1/2 + k + i)^4 + 2992*((2 + k)^2 + mu)*((4 + k + i + j)^2 + ga)*(1/2 + k + i)^3 + 4368*((2 + k)^2 + mu)*((4
      + k + i + j)^2 + ga)*(1/2 + k + i)^2 + 3072*((2 + k)^2 + mu)*((4 + k + i + j)^2 + ga)*(1/2 + k + i) + 832*((2 +
      k)^2 + mu)*((4 + k + i + j)^2 + ga) + 128*((2 + k)^2 + mu)*(1/2 + k + i)^7 + 1568*((2 + k)^2 + mu)*(1/2 + k +
      i)^6 + 8144*((2 + k)^2 + mu)*(1/2 + k + i)^5 + 23240*((2 + k)^2 + mu)*(1/2 + k + i)^4 + 39332*((2 + k)^2 +
      mu)*(1/2 + k + i)^3 + 39452*((2 + k)^2 + mu)*(1/2 + k + i)^2 + 21696*((2 + k)^2 + mu)*(1/2 + k + i) + 5040*((2 +
      k)^2 + mu) + 128*((4 + k + i + j)^2 + ga)*(1/2 + k + i)^7 + 1504*((4 + k + i + j)^2 + ga)*(1/2 + k + i)^6 +
      7472*((4 + k + i + j)^2 + ga)*(1/2 + k + i)^5 + 20312*((4 + k + i + j)^2 + ga)*(1/2 + k + i)^4 + 32556*((4 + k +
      i + j)^2 + ga)*(1/2 + k + i)^3 + 30668*((4 + k + i + j)^2 + ga)*(1/2 + k + i)^2 + 15648*((4 + k + i + j)^2 +
      ga)*(1/2 + k + i) + 3312*((4 + k + i + j)^2 + ga) - 128*(1/2 + k)^2*(5/2 + k + i + j)^2*(1/2 + k + i)^5 -
      1248*(1/2 + k)^2*(5/2 + k + i + j)^2*(1/2 + k + i)^4 - 4784*(1/2 + k)^2*(5/2 + k + i + j)^2*(1/2 + k + i)^3 -
      9016*(1/2 + k)^2*(5/2 + k + i + j)^2*(1/2 + k + i)^2 - 8364*(1/2 + k)^2*(5/2 + k + i + j)^2*(1/2 + k + i) -
      3060*(1/2 + k)^2*(5/2 + k + i + j)^2 - 128*(1/2 + k)^2*(1/2 + k + i)^7 - 1568*(1/2 + k)^2*(1/2 + k + i)^6 -
      8144*(1/2 + k)^2*(1/2 + k + i)^5 - 23240*(1/2 + k)^2*(1/2 + k + i)^4 - 39332*(1/2 + k)^2*(1/2 + k + i)^3 -
      39452*(1/2 + k)^2*(1/2 + k + i)^2 - 21696*(1/2 + k)^2*(1/2 + k + i) - 5040*(1/2 + k)^2 - 128*(5/2 + k + i +
      j)^2*(1/2 + k + i)^7 - 1504*(5/2 + k + i + j)^2*(1/2 + k + i)^6 - 7472*(5/2 + k + i + j)^2*(1/2 + k + i)^5 -
      20312*(5/2 + k + i + j)^2*(1/2 + k + i)^4 - 32556*(5/2 + k + i + j)^2*(1/2 + k + i)^3 - 30668*(5/2 + k + i +
      j)^2*(1/2 + k + i)^2 - 15648*(5/2 + k + i + j)^2*(1/2 + k + i) - 3312*(5/2 + k + i + j)^2 - 256*(1/2 + k + i)^8
      - 3584*(1/2 + k + i)^7 - 21752*(1/2 + k + i)^6 - 74732*(1/2 + k + i)^5 - 158918*(1/2 + k + i)^4 - 214109*(1/2 +
      k + i)^3 - 178399*(1/2 + k + i)^2 - 84000*(1/2 + k + i) - 17100 := by
  ring_nf
  positivity

theorem vI0_TG {m c n N2 M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hn : c + 1 ≤ n) (hN : (n + (3/2))^2 ≤ N2)
    (hM : (m + (3/2))^2 ≤ M2) : (N2 - n^2) / 2 ≤ tV0 (3/2) (n^2) (m^2) N2 M2 c := by
  have h := vI0_TG_poly (k := m - 1/2) (i := c - m - 1) (j := n - c - 1) (ga := N2 - (n + (3/2))^2)
    (mu := M2 - (m + (3/2))^2) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have e := vI0_TG_frac (y := c - 1) (m := m) (n := n) (N2 := N2) (M2 := M2) (by linarith)
  rw [add_sub_cancel] at e
  rw [← sub_nonneg, e]
  have hc1 : 0 ≤ c - 1 := by linarith
  refine div_nonneg ?_ (by positivity)
  rw [show 1/2 + (m - 1/2) + (c - m - 1) = c - 1 by ring, show 1/2 + (m - 1/2) = m by ring,
    show 5/2 + (m - 1/2) + (c - m - 1) + (n - c - 1) = n by ring,
    show (4 + (m - 1/2) + (c - m - 1) + (n - c - 1))^2 + (N2 - (n + (3/2))^2) = N2 by ring,
    show (2 + (m - 1/2))^2 + (M2 - (m + (3/2))^2) = M2 by ring] at h
  exact h

end VolumeGap

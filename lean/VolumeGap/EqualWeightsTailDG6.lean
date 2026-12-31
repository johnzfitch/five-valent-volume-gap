/-
Generated: the gain of a column, by a polynomial with nonnegative coefficients.
-/
import VolumeGap.EqualWeightsTailDefs

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace VolumeGap

set_option maxHeartbeats 800000 in
private lemma vP_DG_frac {y m n M2 : ℝ} (hy : 0 ≤ y) :
    tV1 2 (n^2) (m^2) ((n + 2 - 1)^2) M2 (2 + y) - ((2 + y) * n / 2 + n^2 / (2 + y) / 4) =
      (16*M2*n^2*y^6 + 224*M2*n^2*y^5 + 1240*M2*n^2*y^4 + 3432*M2*n^2*y^3 + 4904*M2*n^2*y^2 + 3288*M2*n^2*y +
      720*M2*n^2 + 32*M2*n*y^6 + 448*M2*n*y^5 + 2480*M2*n*y^4 + 6864*M2*n*y^3 + 9808*M2*n*y^2 + 6576*M2*n*y +
      1440*M2*n + 16*M2*y^8 + 256*M2*y^7 + 1776*M2*y^6 + 7008*M2*y^5 + 17256*M2*y^4 + 27112*M2*y^3 + 26280*M2*y^2 +
      14040*M2*y + 3024*M2 - 16*m^2*n^2*y^6 - 160*m^2*n^2*y^5 - 600*m^2*n^2*y^4 - 1048*m^2*n^2*y^3 - 840*m^2*n^2*y^2 -
      232*m^2*n^2*y + 16*m^2*n^2 - 16*m^2*y^8 - 256*m^2*y^7 - 1760*m^2*y^6 - 6784*m^2*y^5 - 16016*m^2*y^4 -
      23680*m^2*y^3 - 21376*m^2*y^2 - 10752*m^2*y - 2304*m^2 - 4*n^2*y^6 - 48*n^2*y^5 - 231*n^2*y^4 - 568*n^2*y^3 -
      750*n^2*y^2 - 504*n^2*y - 135*n^2 + 24*n*y^8 + 384*n*y^7 + 2642*n*y^6 + 10200*n*y^5 + 24140*n*y^4 + 35808*n*y^3
      + 32450*n*y^2 + 16392*n*y + 3528*n + 64*y^9 + 1168*y^8 + 9296*y^7 + 42304*y^6 + 121184*y^5 + 226384*y^4 +
      275536*y^3 + 210528*y^2 + 91584*y + 17280) / (4*(y + 2)*(2*y + 3)*(2*y + 5)*(y + 1)^2*(y + 3)^2) := by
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
private lemma vP_DG_poly {k i j mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hmu : 0 ≤ mu) :
    0 ≤ 16*((5/2 + k)^2 + mu)*(9/2 + k + i + j)^2*(3/2 + k + i)^6 + 224*((5/2 + k)^2 + mu)*(9/2 + k + i + j)^2*(3/2 +
      k + i)^5 + 1240*((5/2 + k)^2 + mu)*(9/2 + k + i + j)^2*(3/2 + k + i)^4 + 3432*((5/2 + k)^2 + mu)*(9/2 + k + i +
      j)^2*(3/2 + k + i)^3 + 4904*((5/2 + k)^2 + mu)*(9/2 + k + i + j)^2*(3/2 + k + i)^2 + 3288*((5/2 + k)^2 +
      mu)*(9/2 + k + i + j)^2*(3/2 + k + i) + 720*((5/2 + k)^2 + mu)*(9/2 + k + i + j)^2 + 32*((5/2 + k)^2 + mu)*(9/2
      + k + i + j)*(3/2 + k + i)^6 + 448*((5/2 + k)^2 + mu)*(9/2 + k + i + j)*(3/2 + k + i)^5 + 2480*((5/2 + k)^2 +
      mu)*(9/2 + k + i + j)*(3/2 + k + i)^4 + 6864*((5/2 + k)^2 + mu)*(9/2 + k + i + j)*(3/2 + k + i)^3 + 9808*((5/2 +
      k)^2 + mu)*(9/2 + k + i + j)*(3/2 + k + i)^2 + 6576*((5/2 + k)^2 + mu)*(9/2 + k + i + j)*(3/2 + k + i) +
      1440*((5/2 + k)^2 + mu)*(9/2 + k + i + j) + 16*((5/2 + k)^2 + mu)*(3/2 + k + i)^8 + 256*((5/2 + k)^2 + mu)*(3/2
      + k + i)^7 + 1776*((5/2 + k)^2 + mu)*(3/2 + k + i)^6 + 7008*((5/2 + k)^2 + mu)*(3/2 + k + i)^5 + 17256*((5/2 +
      k)^2 + mu)*(3/2 + k + i)^4 + 27112*((5/2 + k)^2 + mu)*(3/2 + k + i)^3 + 26280*((5/2 + k)^2 + mu)*(3/2 + k + i)^2
      + 14040*((5/2 + k)^2 + mu)*(3/2 + k + i) + 3024*((5/2 + k)^2 + mu) - 16*(1/2 + k)^2*(9/2 + k + i + j)^2*(3/2 + k
      + i)^6 - 160*(1/2 + k)^2*(9/2 + k + i + j)^2*(3/2 + k + i)^5 - 600*(1/2 + k)^2*(9/2 + k + i + j)^2*(3/2 + k +
      i)^4 - 1048*(1/2 + k)^2*(9/2 + k + i + j)^2*(3/2 + k + i)^3 - 840*(1/2 + k)^2*(9/2 + k + i + j)^2*(3/2 + k +
      i)^2 - 232*(1/2 + k)^2*(9/2 + k + i + j)^2*(3/2 + k + i) + 16*(1/2 + k)^2*(9/2 + k + i + j)^2 - 16*(1/2 +
      k)^2*(3/2 + k + i)^8 - 256*(1/2 + k)^2*(3/2 + k + i)^7 - 1760*(1/2 + k)^2*(3/2 + k + i)^6 - 6784*(1/2 +
      k)^2*(3/2 + k + i)^5 - 16016*(1/2 + k)^2*(3/2 + k + i)^4 - 23680*(1/2 + k)^2*(3/2 + k + i)^3 - 21376*(1/2 +
      k)^2*(3/2 + k + i)^2 - 10752*(1/2 + k)^2*(3/2 + k + i) - 2304*(1/2 + k)^2 - 4*(9/2 + k + i + j)^2*(3/2 + k +
      i)^6 - 48*(9/2 + k + i + j)^2*(3/2 + k + i)^5 - 231*(9/2 + k + i + j)^2*(3/2 + k + i)^4 - 568*(9/2 + k + i +
      j)^2*(3/2 + k + i)^3 - 750*(9/2 + k + i + j)^2*(3/2 + k + i)^2 - 504*(9/2 + k + i + j)^2*(3/2 + k + i) -
      135*(9/2 + k + i + j)^2 + 24*(9/2 + k + i + j)*(3/2 + k + i)^8 + 384*(9/2 + k + i + j)*(3/2 + k + i)^7 +
      2642*(9/2 + k + i + j)*(3/2 + k + i)^6 + 10200*(9/2 + k + i + j)*(3/2 + k + i)^5 + 24140*(9/2 + k + i + j)*(3/2
      + k + i)^4 + 35808*(9/2 + k + i + j)*(3/2 + k + i)^3 + 32450*(9/2 + k + i + j)*(3/2 + k + i)^2 + 16392*(9/2 + k
      + i + j)*(3/2 + k + i) + 3528*(9/2 + k + i + j) + 64*(3/2 + k + i)^9 + 1168*(3/2 + k + i)^8 + 9296*(3/2 + k +
      i)^7 + 42304*(3/2 + k + i)^6 + 121184*(3/2 + k + i)^5 + 226384*(3/2 + k + i)^4 + 275536*(3/2 + k + i)^3 +
      210528*(3/2 + k + i)^2 + 91584*(3/2 + k + i) + 17280 := by
  ring_nf
  positivity

theorem vP_DG {m c n M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 3 ≤ c) (hn : c + 1 ≤ n)
    (hM : (m + 2)^2 ≤ M2) : (c * n / 2 + n^2 / c / 4) ≤ tV1 2 (n^2) (m^2) ((n + 2 - 1)^2) M2 c := by
  have h := vP_DG_poly (k := m - 1/2) (i := c - m - 3) (j := n - c - 1)
    (mu := M2 - (m + 2)^2) (by linarith) (by linarith) (by linarith) (by linarith)
  have e := vP_DG_frac (y := c - 2) (m := m) (n := n) (M2 := M2) (by linarith)
  rw [add_sub_cancel] at e
  rw [← sub_nonneg, e]
  have hc1 : 0 ≤ c - 2 := by linarith
  refine div_nonneg ?_ (by positivity)
  rw [show 3/2 + (m - 1/2) + (c - m - 3) = c - 2 by ring, show 1/2 + (m - 1/2) = m by ring,
    show 9/2 + (m - 1/2) + (c - m - 3) + (n - c - 1) = n by ring,
    show (5/2 + (m - 1/2))^2 + (M2 - (m + 2)^2) = M2 by ring] at h
  exact h

end VolumeGap

/-
Generated: signs of the coefficients of the two chains, by polynomials with nonnegative coefficients.
-/
import VolumeGap.EqualWeightsTailDefs

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace VolumeGap

set_option maxHeartbeats 800000 in
private lemma vP_TG_id {k i j mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hmu : 0 ≤ mu) :
    tV1 (3/2) (((1/2 + k + 3 + i) + 1 + j)^2) ((1/2 + k)^2) ((((1/2 + k + 3 + i) + 1 + j) + (3/2) - 1)^2) ((1/2 + k +
      (3/2))^2 + mu) (1/2 + k + 3 + i) - ((1/2 + k + 3 + i) * ((1/2 + k + 3 + i) + 1 + j) / 2 + ((1/2 + k + 3 + i) + 1
      + j)^2 / (1/2 + k + 3 + i) / 4) =
    (104*i^6 + 8*i^5*j + 720*i^5*k + 32*i^5*mu + 2156*i^5 + 136*i^4*j*k + 32*i^4*j*mu + 240*i^4*j + 2152*i^4*k^2 +
      160*i^4*k*mu + 12764*i^4*k + 624*i^4*mu + 18794*i^4 + 48*i^3*j^2*k + 16*i^3*j^2*mu + 56*i^3*j^2 + 672*i^3*j*k^2
      + 128*i^3*j*k*mu + 2872*i^3*j*k + 568*i^3*j*mu + 2884*i^3*j + 3488*i^3*k^3 + 320*i^3*k^2*mu + 31264*i^3*k^2 +
      2496*i^3*k*mu + 91824*i^3*k + 4960*i^3*mu + 88925*i^3 + 240*i^2*j^2*k^2 + 48*i^2*j^2*k*mu + 876*i^2*j^2*k +
      204*i^2*j^2*mu + 751*i^2*j^2 + 1280*i^2*j*k^3 + 192*i^2*j*k^2*mu + 9492*i^2*j*k^2 + 1704*i^2*j*k*mu +
      22176*i^2*j*k + 3736*i^2*j*mu + 16593*i^2*j + 3192*i^2*k^4 + 320*i^2*k^3*mu + 38768*i^2*k^3 + 3744*i^2*k^2*mu +
      173084*i^2*k^2 + 14880*i^2*k*mu + 337271*i^2*k + 20040*i^2*mu + 243013*i^2 + 336*i*j^2*k^3 + 48*i*j^2*k^2*mu +
      2208*i*j^2*k^2 + 408*i*j^2*k*mu + 4670*i*j^2*k + 848*i*j^2*mu + 3222*i*j^2 + 1048*i*j*k^4 + 128*i*j*k^3*mu +
      11328*i*j*k^3 + 1704*i*j*k^2*mu + 44162*i*j*k^2 + 7472*i*j*k*mu + 73946*i*j*k + 10766*i*j*mu + 45285*i*j +
      1552*i*k^5 + 160*i*k^4*mu + 24020*i*k^4 + 2496*i*k^3*mu + 145872*i*k^3 + 14880*i*k^2*mu + 434565*i*k^2 +
      40080*i*k*mu + 635746*i*k + 40974*i*mu + 366177*i + 144*j^2*k^4 + 16*j^2*k^3*mu + 1388*j^2*k^3 + 204*j^2*k^2*mu
      + 4918*j^2*k^2 + 848*j^2*k*mu + 7650*j^2*k + 1143*j^2*mu + 4428*j^2 + 312*j*k^5 + 32*j*k^4*mu + 4468*j*k^4 +
      568*j*k^3*mu + 24870*j*k^3 + 3736*j*k^2*mu + 67487*j*k^2 + 10766*j*k*mu + 89709*j*k + 11430*j*mu + 46926*j +
      312*k^6 + 32*k^5*mu + 5908*k^5 + 624*k^4*mu + 45818*k^4 + 4960*k^3*mu + 186219*k^3 + 20040*k^2*mu + 418392*k^2 +
      40974*k*mu + 493005*k + 33723*mu + 238194) / (4*(i + k + 2)*(i + k + 3)*(2*i + 2*k + 7)*(2*i + 2*k + 9)) := by
  simp only [tV1, tU, tR1, tE1_three, tP]
  try rw [show (1/2 + k + 3 + i) - 1 + ((3/2) - 2) = i + k + 2 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 3 = 2*i + 2*k + 8 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 1 = 2*i + 2*k + 6 by ring]
  try rw [show (1/2 + k + 3 + i) + ((3/2) - 2) = i + k + 3 by ring]
  try rw [show (1/2 + k + 3 + i) - 1 + 1 = i + k + 7/2 by ring]
  try rw [show (1/2 + k + 3 + i) - 1 = i + k + 5/2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem vP_TG {m c n M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 3 ≤ c) (hn : c + 1 ≤ n) (hM : (m + (3/2))^2 ≤ M2) :
    c * n / 2 + n^2 / c / 4 ≤ tV1 (3/2) (n^2) (m^2) ((n + (3/2) - 1)^2) M2 c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 3 + i := ⟨c - (1/2 + k) - 3, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1/2 + k + 3 + i) + 1 + j := ⟨n - (1/2 + k + 3 + i) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [vP_TG_id hk hi hj hmu]
  positivity

end VolumeGap

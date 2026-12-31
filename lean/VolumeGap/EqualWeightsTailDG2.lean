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
private lemma vI0_DG_id {k i j ga mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hga : 0 ≤ ga) (hmu : 0 ≤ mu) :
    tV0 2 (((1/2 + k + 1 + i) + 1 + j)^2) ((1/2 + k)^2) ((((1/2 + k + 1 + i) + 1 + j) + 2)^2 + ga) ((1/2 + k + 2)^2 +
      mu) (1/2 + k + 1 + i) - ((((((1/2 + k + 1 + i) + 1 + j) + 2)^2 + ga) - ((1/2 + k + 1 + i) + 1 + j)^2) / 2) =
    (8*ga*i^5 + 40*ga*i^4*k + 96*ga*i^4 + 88*ga*i^3*k^2 + 424*ga*i^3*k + 8*ga*i^3*mu + 502*ga*i^3 + 104*ga*i^2*k^3 +
      740*ga*i^2*k^2 + 24*ga*i^2*k*mu + 1726*ga*i^2*k + 44*ga*i^2*mu + 1316*ga*i^2 + 64*ga*i*k^4 + 592*ga*i*k^3 +
      24*ga*i*k^2*mu + 2020*ga*i*k^2 + 88*ga*i*k*mu + 3002*ga*i*k + 74*ga*i*mu + 1630*ga*i + 16*ga*k^5 + 180*ga*k^4 +
      8*ga*k^3*mu + 796*ga*k^3 + 44*ga*k^2*mu + 1725*ga*k^2 + 74*ga*k*mu + 1825*ga*k + 39*ga*mu + 750*ga + 32*i^5*j +
      64*i^5*k + 16*i^5*mu + 112*i^5 + 224*i^4*j*k + 16*i^4*j*mu + 480*i^4*j + 320*i^4*k^2 + 80*i^4*k*mu + 1424*i^4*k
      + 216*i^4*mu + 1488*i^4 + 32*i^3*j^2*k + 8*i^3*j^2*mu + 48*i^3*j^2 + 544*i^3*j*k^2 + 64*i^3*j*k*mu +
      2528*i^3*j*k + 160*i^3*j*mu + 2760*i^3*j + 640*i^3*k^3 + 160*i^3*k^2*mu + 4544*i^3*k^2 + 864*i^3*k*mu +
      10416*i^3*k + 1124*i^3*mu + 7628*i^3 + 64*i^2*j^2*k^2 + 24*i^2*j^2*k*mu + 288*i^2*j^2*k + 44*i^2*j^2*mu +
      256*i^2*j^2 + 608*i^2*j*k^3 + 96*i^2*j*k^2*mu + 4400*i^2*j*k^2 + 480*i^2*j*k*mu + 10152*i^2*j*k + 544*i^2*j*mu +
      7352*i^2*j + 640*i^2*k^4 + 160*i^2*k^3*mu + 6208*i^2*k^3 + 1296*i^2*k^2*mu + 22040*i^2*k^2 + 3372*i^2*k*mu +
      33748*i^2*k + 2786*i^2*mu + 18632*i^2 + 32*i*j^2*k^3 + 24*i*j^2*k^2*mu + 272*i*j^2*k^2 + 88*i*j^2*k*mu +
      648*i*j^2*k + 74*i*j^2*mu + 404*i*j^2 + 320*i*j*k^4 + 64*i*j*k^3*mu + 3136*i*j*k^3 + 480*i*j*k^2*mu +
      11136*i*j*k^2 + 1088*i*j*k*mu + 16792*i*j*k + 744*i*j*mu + 8912*i*j + 320*i*k^5 + 80*i*k^4*mu + 3920*i*k^4 +
      864*i*k^3*mu + 18784*i*k^3 + 3372*i*k^2*mu + 43844*i*k^2 + 5572*i*k*mu + 49544*i*k + 3262*i*mu + 21460*i +
      8*j^2*k^3*mu + 32*j^2*k^3 + 44*j^2*k^2*mu + 200*j^2*k^2 + 74*j^2*k*mu + 368*j^2*k + 39*j^2*mu + 186*j^2 +
      64*j*k^5 + 16*j*k^4*mu + 784*j*k^4 + 160*j*k^3*mu + 3744*j*k^3 + 544*j*k^2*mu + 8636*j*k^2 + 744*j*k*mu +
      9512*j*k + 351*j*mu + 3930*j + 64*k^6 + 16*k^5*mu + 944*k^5 + 216*k^4*mu + 5672*k^4 + 1124*k^3*mu + 17724*k^3 +
      2786*k^2*mu + 30258*k^2 + 3262*k*mu + 26590*k + 1446*mu + 9300) / (2*(i + k + 2)*(i + k + 3)*(2*i + 2*k + 5)^2)
      := by
  simp only [tV0, tU, tR0, tE0, tP]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 2 * 2 - 1 = 2*i + 2*k + 4 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 3 = 2*i + 2*k + 4 by ring]
  try rw [show (1/2 + k + 1 + i) - 1 + 1 = i + k + 3/2 by ring]
  try rw [show (1/2 + k + 1 + i) - 1 + 2 = i + k + 5/2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem vI0_DG {m c n N2 M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hn : c + 1 ≤ n) (hN : (n + 2)^2 ≤ N2) (hM : (m + 2)^2 ≤ M2) :
    (N2 - n^2) / 2 ≤ tV0 2 (n^2) (m^2) N2 M2 c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1/2 + k + 1 + i) + 1 + j := ⟨n - (1/2 + k + 1 + i) - 1, by linarith, by ring⟩
  obtain ⟨ga, hga, rfl⟩ : ∃ ga : ℝ, 0 ≤ ga ∧ N2 = (((1/2 + k + 1 + i) + 1 + j) + 2)^2 + ga := ⟨N2 - (((1/2 + k + 1 +
      i) + 1 + j) + 2)^2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [vI0_DG_id hk hi hj hga hmu]
  positivity

end VolumeGap

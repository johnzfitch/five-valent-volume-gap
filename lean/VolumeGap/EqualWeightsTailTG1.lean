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
private lemma lamI_TG_id {k i j ga mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hga : 0 ≤ ga) (hmu : 0 ≤ mu) :
    0 - (tLam (3/2) (((1/2 + k + 1 + i) + 1 + j)^2) ((1/2 + k)^2) ((((1/2 + k + 1 + i) + 1 + j) + (3/2))^2 + ga) ((1/2
      + k + (3/2))^2 + mu) (1/2 + k + 1 + i)) =
    (16*ga*i^5 + 80*ga*i^4*k + 180*ga*i^4 + 176*ga*i^3*k^2 + 784*ga*i^3*k + 16*ga*i^3*mu + 860*ga*i^3 + 208*ga*i^2*k^3
      + 1364*ga*i^2*k^2 + 48*ga*i^2*k*mu + 2948*ga*i^2*k + 92*ga*i^2*mu + 2100*ga*i^2 + 128*ga*i*k^4 + 1096*ga*i*k^3 +
      48*ga*i*k^2*mu + 3472*ga*i*k^2 + 184*ga*i*k*mu + 4824*ga*i*k + 156*ga*i*mu + 2484*ga*i + 32*ga*k^5 + 336*ga*k^4
      + 16*ga*k^3*mu + 1384*ga*k^3 + 92*ga*k^2*mu + 2796*ga*k^2 + 156*ga*k*mu + 2772*ga*k + 72*ga*mu + 1080*ga +
      16*i^6 + 48*i^5*j + 192*i^5*k + 32*i^5*mu + 384*i^5 + 336*i^4*j*k + 32*i^4*j*mu + 660*i^4*j + 736*i^4*k^2 +
      160*i^4*k*mu + 3136*i^4*k + 400*i^4*mu + 3260*i^4 + 48*i^3*j^2*k + 16*i^3*j^2*mu + 60*i^3*j^2 + 848*i^3*j*k^2 +
      128*i^3*j*k*mu + 3560*i^3*j*k + 312*i^3*j*mu + 3570*i^3*j + 1344*i^3*k^3 + 320*i^3*k^2*mu + 8832*i^3*k^2 +
      1600*i^3*k*mu + 19000*i^3*k + 1944*i^3*mu + 13380*i^3 + 112*i^2*j^2*k^2 + 48*i^2*j^2*k*mu + 424*i^2*j^2*k +
      92*i^2*j^2*mu + 345*i^2*j^2 + 1008*i^2*j*k^3 + 192*i^2*j*k^2*mu + 6548*i^2*j*k^2 + 936*i^2*j*k*mu +
      13682*i^2*j*k + 1048*i^2*j*mu + 9195*i^2*j + 1296*i^2*k^4 + 320*i^2*k^3*mu + 11520*i^2*k^3 + 2400*i^2*k^2*mu +
      37740*i^2*k^2 + 5832*i^2*k*mu + 54012*i^2*k + 4524*i^2*mu + 28524*i^2 + 80*i*j^2*k^3 + 48*i*j^2*k^2*mu +
      524*i*j^2*k^2 + 184*i*j^2*k*mu + 1014*i*j^2*k + 156*i*j^2*mu + 585*i*j^2 + 576*i*j*k^4 + 128*i*j*k^3*mu +
      5056*i*j*k^3 + 936*i*j*k^2*mu + 16096*i*j*k^2 + 2096*i*j*k*mu + 22008*i*j*k + 1392*i*j*mu + 10917*i*j +
      640*i*k^5 + 160*i*k^4*mu + 7168*i*k^4 + 1600*i*k^3*mu + 31520*i*k^3 + 5832*i*k^2*mu + 67992*i*k^2 + 9048*i*k*mu
      + 71952*i*k + 4932*i*mu + 29916*i + 16*j^2*k^4 + 16*j^2*k^3*mu + 160*j^2*k^3 + 92*j^2*k^2*mu + 516*j^2*k^2 +
      156*j^2*k*mu + 648*j^2*k + 72*j^2*mu + 270*j^2 + 128*j*k^5 + 32*j*k^4*mu + 1408*j*k^4 + 312*j*k^3*mu +
      5984*j*k^3 + 1048*j*k^2*mu + 12264*j*k^2 + 1392*j*k*mu + 12096*j*k + 576*j*mu + 4590*j + 128*k^6 + 32*k^5*mu +
      1728*k^5 + 400*k^4*mu + 9520*k^4 + 1944*k^3*mu + 27360*k^3 + 4524*k^2*mu + 43212*k^2 + 4932*k*mu + 35532*k +
      1944*mu + 11880) / (3*(i + k + 2)*(i + k + 3)*(2*i + 2*k + 3)*(2*i + 2*k + 5)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * (3/2) - 1 = 2*i + 2*k + 5 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * (3/2) - 3 = 2*i + 2*k + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamI_TG {m c n N2 M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hn : c + 1 ≤ n) (hN : (n + (3/2))^2 ≤ N2) (hM : (m + (3/2))^2 ≤ M2) :
    tLam (3/2) (n^2) (m^2) N2 M2 c ≤ 0 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1/2 + k + 1 + i) + 1 + j := ⟨n - (1/2 + k + 1 + i) - 1, by linarith, by ring⟩
  obtain ⟨ga, hga, rfl⟩ : ∃ ga : ℝ, 0 ≤ ga ∧ N2 = (((1/2 + k + 1 + i) + 1 + j) + (3/2))^2 + ga := ⟨N2 - (((1/2 + k + 1
      + i) + 1 + j) + (3/2))^2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamI_TG_id hk hi hj hga hmu]
  positivity

end VolumeGap

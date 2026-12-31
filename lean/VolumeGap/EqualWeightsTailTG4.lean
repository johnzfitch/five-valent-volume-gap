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
private lemma vI1_TG_id {k i j ga mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hga : 0 ≤ ga) (hmu : 0 ≤ mu) :
    tV1 (3/2) (((1/2 + k + 3 + i) + 1 + j)^2) ((1/2 + k)^2) ((((1/2 + k + 3 + i) + 1 + j) + (3/2))^2 + ga) ((1/2 + k +
      (3/2))^2 + mu) (1/2 + k + 3 + i) - ((((((1/2 + k + 3 + i) + 1 + j) + (3/2))^2 + ga) - ((1/2 + k + 3 + i) + 1 +
      j)^2) / 2) =
    (32*ga*i^5 + 160*ga*i^4*k + 504*ga*i^4 + 352*ga*i^3*k^2 + 2144*ga*i^3*k + 32*ga*i^3*mu + 3264*ga*i^3 +
      416*ga*i^2*k^3 + 3816*ga*i^2*k^2 + 96*ga*i^2*k*mu + 11424*ga*i^2*k + 408*ga*i^2*mu + 11278*ga*i^2 + 256*ga*i*k^4
      + 3216*ga*i*k^3 + 96*ga*i*k^2*mu + 14752*ga*i*k^2 + 816*ga*i*k*mu + 29340*ga*i*k + 1696*ga*i*mu + 21444*ga*i +
      64*ga*k^5 + 1040*ga*k^4 + 32*ga*k^3*mu + 6592*ga*k^3 + 408*ga*k^2*mu + 20348*ga*k^2 + 1696*ga*k*mu + 30588*ga*k
      + 2286*ga*mu + 17928*ga + 288*i^6 + 96*i^5*j + 1920*i^5*k + 64*i^5*mu + 6000*i^5 + 672*i^4*j*k + 64*i^4*j*mu +
      1752*i^4*j + 5568*i^4*k^2 + 320*i^4*k*mu + 34224*i^4*k + 1312*i^4*mu + 52428*i^4 + 96*i^3*j^2*k + 32*i^3*j^2*mu
      + 120*i^3*j^2 + 2208*i^3*j*k^2 + 256*i^3*j*k*mu + 11088*i^3*j*k + 1200*i^3*j*mu + 14028*i^3*j + 8832*i^3*k^3 +
      640*i^3*k^2*mu + 81600*i^3*k^2 + 5248*i^3*k*mu + 247680*i^3*k + 11088*i^3*mu + 248616*i^3 + 480*i^2*j^2*k^2 +
      96*i^2*j^2*k*mu + 1776*i^2*j^2*k + 408*i^2*j^2*mu + 1578*i^2*j^2 + 3552*i^2*j*k^3 + 384*i^2*j*k^2*mu +
      28200*i^2*j*k^2 + 3600*i^2*j*k*mu + 72396*i^2*j*k + 8288*i^2*j*mu + 61380*i^2*j + 7968*i^2*k^4 + 640*i^2*k^3*mu
      + 99456*i^2*k^3 + 7872*i^2*k^2*mu + 457104*i^2*k^2 + 33264*i^2*k*mu + 918360*i^2*k + 47960*i^2*mu + 683355*i^2 +
      672*i*j^2*k^3 + 96*i*j^2*k^2*mu + 4440*i*j^2*k^2 + 816*i*j^2*k*mu + 9492*i*j^2*k + 1696*i*j^2*mu + 6672*i*j^2 +
      2688*i*j*k^4 + 256*i*j*k^3*mu + 30144*i*j*k^3 + 3600*i*j*k^2*mu + 123024*i*j*k^2 + 16576*i*j*k*mu + 217848*i*j*k
      + 24924*i*j*mu + 142524*i*j + 3840*i*k^5 + 320*i*k^4*mu + 61008*i*k^4 + 5248*i*k^3*mu + 380880*i*k^3 +
      33264*i*k^2*mu + 1167696*i*k^2 + 95920*i*k*mu + 1759062*i*k + 105176*i*mu + 1043547*i + 288*j^2*k^4 +
      32*j^2*k^3*mu + 2784*j^2*k^3 + 408*j^2*k^2*mu + 9912*j^2*k^2 + 1696*j^2*k*mu + 15528*j^2*k + 2286*j^2*mu +
      9072*j^2 + 768*j*k^5 + 64*j*k^4*mu + 11280*j*k^4 + 1200*j*k^3*mu + 64656*j*k^3 + 8288*j*k^2*mu + 181308*j*k^2 +
      24924*j*k*mu + 249660*j*k + 27432*j*mu + 135432*j + 768*k^6 + 64*k^5*mu + 14928*k^5 + 1312*k^4*mu + 119028*k^4 +
      11088*k^3*mu + 497952*k^3 + 47960*k^2*mu + 1152171*k^2 + 105176*k*mu + 1397787*k + 92592*mu + 694602) / (8*(i +
      k + 2)*(i + k + 3)*(2*i + 2*k + 7)*(2*i + 2*k + 9)) := by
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
theorem vI1_TG {m c n N2 M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 3 ≤ c) (hn : c + 1 ≤ n) (hN : (n + (3/2))^2 ≤ N2) (hM : (m + (3/2))^2 ≤ M2) :
    (N2 - n^2) / 2 ≤ tV1 (3/2) (n^2) (m^2) N2 M2 c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 3 + i := ⟨c - (1/2 + k) - 3, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1/2 + k + 3 + i) + 1 + j := ⟨n - (1/2 + k + 3 + i) - 1, by linarith, by ring⟩
  obtain ⟨ga, hga, rfl⟩ : ∃ ga : ℝ, 0 ≤ ga ∧ N2 = (((1/2 + k + 3 + i) + 1 + j) + (3/2))^2 + ga := ⟨N2 - (((1/2 + k + 3
      + i) + 1 + j) + (3/2))^2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [vI1_TG_id hk hi hj hga hmu]
  positivity

end VolumeGap

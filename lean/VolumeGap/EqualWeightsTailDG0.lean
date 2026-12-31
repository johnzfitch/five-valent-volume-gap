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
private lemma lamM_DG_id {k i nu t mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hnu : 0 ≤ nu) (ht : 0 ≤ t) (hmu : 0 ≤ mu) :
    4 * ((((1/2 + k + 1 + i) + 2)^2 + nu + t) - (((1/2 + k + 1 + i) + 2)^2 + nu)) * (1/2 + k + 1 + i) + 10 * (1/2 + k
      + 1 + i)^2 + 8 * (((1/2 + k + 1 + i) + 2)^2 + nu + t) / (1/2 + k + 1 + i) - (tLam 2 (((1/2 + k + 1 + i) + 2)^2 +
      nu + t) ((1/2 + k)^2) (((1/2 + k + 1 + i) + 2)^2 + nu) ((1/2 + k + 2)^2 + mu) (1/2 + k + 1 + i)) =
    (32*i^5 + 256*i^4*k + 24*i^4*mu + 20*i^4*t + 416*i^4 + 656*i^3*k^2 + 96*i^3*k*mu + 80*i^3*k*t + 2480*i^3*k +
      216*i^3*mu + 148*i^3*t + 2412*i^3 + 752*i^2*k^3 + 144*i^2*k^2*mu + 108*i^2*k^2*t + 4536*i^2*k^2 + 648*i^2*k*mu +
      48*i^2*k*nu + 432*i^2*k*t + 9540*i^2*k + 12*i^2*mu*nu + 678*i^2*mu + 136*i^2*nu + 451*i^2*t + 7218*i^2 +
      400*i*k^4 + 96*i*k^3*mu + 56*i*k^3*t + 3296*i*k^3 + 648*i*k^2*mu + 48*i*k^2*nu + 348*i*k^2*t + 10764*i*k^2 +
      24*i*k*mu*nu + 1356*i*k*mu + 320*i*k*nu + 830*i*k*t + 16812*i*k + 24*i*mu*nu + 864*i*mu + 464*i*nu + 743*i*t +
      10658*i + 80*k^5 + 24*k^4*mu + 8*k^4*t + 824*k^4 + 216*k^3*mu + 64*k^3*t + 3636*k^3 + 12*k^2*mu*nu + 678*k^2*mu
      + 112*k^2*nu + 298*k^2*t + 8730*k^2 + 24*k*mu*nu + 864*k*mu + 428*k*nu + 662*k*t + 11306*k + 9*mu*nu + 378*mu +
      438*nu + 546*t + 6216) / (4*(i + k + 2)*(i + k + 3)*(2*i + 2*k + 3)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 3 = 2*i + 2*k + 4 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamM_DG {m c n2 N2 M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hN : (c + 2)^2 ≤ N2) (hnn : N2 ≤ n2) (hM : (m + 2)^2 ≤ M2) :
    tLam 2 n2 (m^2) N2 M2 c ≤ 4 * (n2 - N2) * c + 10 * c^2 + 8 * n2 / c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨nu, hnu, rfl⟩ : ∃ nu : ℝ, 0 ≤ nu ∧ N2 = ((1/2 + k + 1 + i) + 2)^2 + nu := ⟨N2 - ((1/2 + k + 1 + i) + 2)^2,
      by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ n2 = ((1/2 + k + 1 + i) + 2)^2 + nu + t := ⟨n2 - (((1/2 + k + 1 + i) + 2)^2 +
      nu), by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamM_DG_id hk hi hnu ht hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma lamP_DG_id {k i j mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hmu : 0 ≤ mu) :
    6 * (1/2 + k + 1 + i)^2 - (tLam 2 (((1/2 + k + 1 + i) + 1 + j)^2) ((1/2 + k)^2) ((((1/2 + k + 1 + i) + 1 + j) + 2
      - 1)^2) ((1/2 + k + 2)^2 + mu) (1/2 + k + 1 + i)) =
    (12*i^4 + 12*i^3*j + 96*i^3*k + 12*i^3*mu + 150*i^3 + 84*i^2*j*k + 12*i^2*j*mu + 162*i^2*j + 204*i^2*k^2 +
      36*i^2*k*mu + 798*i^2*k + 90*i^2*mu + 714*i^2 + 24*i*j^2*k + 6*i*j^2*mu + 36*i*j^2 + 96*i*j*k^2 + 24*i*j*k*mu +
      480*i*j*k + 48*i*j*mu + 510*i*j + 168*i*k^3 + 36*i*k^2*mu + 1068*i*k^2 + 180*i*k*mu + 2166*i*k + 204*i*mu +
      1392*i + 6*j^2*k*mu + 24*j^2*k + 3*j^2*mu + 18*j^2 + 24*j*k^3 + 12*j*k^2*mu + 204*j*k^2 + 48*j*k*mu + 480*j*k +
      21*j*mu + 306*j + 48*k^4 + 12*k^3*mu + 420*k^3 + 90*k^2*mu + 1326*k^2 + 204*k*mu + 1770*k + 126*mu + 828) /
      (4*(i + k + 2)*(i + k + 3)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 3 = 2*i + 2*k + 4 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamP_DG {m c n M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hn : c + 1 ≤ n) (hM : (m + 2)^2 ≤ M2) :
    tLam 2 (n^2) (m^2) ((n + 2 - 1)^2) M2 c ≤ 6 * c^2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1/2 + k + 1 + i) + 1 + j := ⟨n - (1/2 + k + 1 + i) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamP_DG_id hk hi hj hmu]
  positivity

end VolumeGap

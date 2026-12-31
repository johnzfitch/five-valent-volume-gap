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
private lemma lamI_DG_id {k i j ga mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hga : 0 ≤ ga) (hmu : 0 ≤ mu) :
    0 - (tLam 2 (((1/2 + k + 1 + i) + 1 + j)^2) ((1/2 + k)^2) ((((1/2 + k + 1 + i) + 1 + j) + 2)^2 + ga) ((1/2 + k +
      2)^2 + mu) (1/2 + k + 1 + i)) =
    (6*ga*i^3 + 18*ga*i^2*k + 45*ga*i^2 + 24*ga*i*k^2 + 120*ga*i*k + 6*ga*i*mu + 147*ga*i + 12*ga*k^3 + 78*ga*k^2 +
      6*ga*k*mu + 162*ga*k + 3*ga*mu + 108*ga + 24*i^3*j + 48*i^3*k + 12*i^3*mu + 96*i^3 + 120*i^2*j*k + 12*i^2*j*mu +
      252*i^2*j + 144*i^2*k^2 + 36*i^2*k*mu + 696*i^2*k + 102*i^2*mu + 810*i^2 + 24*i*j^2*k + 6*i*j^2*mu + 36*i*j^2 +
      144*i*j*k^2 + 24*i*j*k*mu + 720*i*j*k + 60*i*j*mu + 804*i*j + 144*i*k^3 + 36*i*k^2*mu + 1080*i*k^2 + 204*i*k*mu
      + 2628*i*k + 258*i*mu + 2082*i + 6*j^2*k*mu + 24*j^2*k + 3*j^2*mu + 18*j^2 + 48*j*k^3 + 12*j*k^2*mu + 360*j*k^2
      + 60*j*k*mu + 804*j*k + 27*j*mu + 522*j + 48*k^4 + 12*k^3*mu + 480*k^3 + 102*k^2*mu + 1716*k^2 + 258*k*mu +
      2580*k + 150*mu + 1368) / (4*(i + k + 2)*(i + k + 3)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 3 = 2*i + 2*k + 4 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamI_DG {m c n N2 M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hn : c + 1 ≤ n) (hN : (n + 2)^2 ≤ N2) (hM : (m + 2)^2 ≤ M2) :
    tLam 2 (n^2) (m^2) N2 M2 c ≤ 0 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1/2 + k + 1 + i) + 1 + j := ⟨n - (1/2 + k + 1 + i) - 1, by linarith, by ring⟩
  obtain ⟨ga, hga, rfl⟩ : ∃ ga : ℝ, 0 ≤ ga ∧ N2 = (((1/2 + k + 1 + i) + 1 + j) + 2)^2 + ga := ⟨N2 - (((1/2 + k + 1 +
      i) + 1 + j) + 2)^2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamI_DG_id hk hi hj hga hmu]
  positivity

end VolumeGap

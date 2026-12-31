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
private lemma lamL_DG_id {k i nu t mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hnu : 0 ≤ nu) (ht : 0 ≤ t) (hmu : 0 ≤ mu) :
    4 * ((((1/2 + k + 1 + i) + 2)^2 + nu + t) - (((1/2 + k + 1 + i) + 2)^2 + nu)) * (1/2 + k + 1 + i) + 6 * (1/2 + k +
      1 + i)^2 + 12 * (1/2 + k + 1 + i) - (tLam 2 (((1/2 + k + 1 + i) + 2)^2 + nu + t) ((1/2 + k)^2) (((1/2 + k + 1 +
      i) + 2)^2 + nu) ((1/2 + k + 2)^2 + mu) (1/2 + k + 1 + i)) =
    (48*i^3*k + 12*i^3*mu + 10*i^3*t + 72*i^3 + 120*i^2*k^2 + 36*i^2*k*mu + 30*i^2*k*t + 552*i^2*k + 90*i^2*mu +
      59*i^2*t + 534*i^2 + 96*i*k^3 + 36*i*k^2*mu + 24*i*k^2*t + 720*i*k^2 + 180*i*k*mu + 24*i*k*nu + 112*i*k*t +
      1716*i*k + 6*i*mu*nu + 204*i*mu + 36*i*nu + 105*i*t + 1194*i + 24*k^4 + 12*k^3*mu + 4*k^3*t + 240*k^3 +
      90*k^2*mu + 26*k^2*t + 894*k^2 + 6*k*mu*nu + 204*k*mu + 24*k*nu + 78*k*t + 1410*k + 3*mu*nu + 126*mu + 18*nu +
      54*t + 720) / (4*(i + k + 2)*(i + k + 3)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 3 = 2*i + 2*k + 4 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamL_DG {m c n2 N2 M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hN : (c + 2)^2 ≤ N2) (hnn : N2 ≤ n2) (hM : (m + 2)^2 ≤ M2) :
    tLam 2 n2 (m^2) N2 M2 c ≤ 4 * (n2 - N2) * c + 6 * c^2 + 12 * c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨nu, hnu, rfl⟩ : ∃ nu : ℝ, 0 ≤ nu ∧ N2 = ((1/2 + k + 1 + i) + 2)^2 + nu := ⟨N2 - ((1/2 + k + 1 + i) + 2)^2,
      by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ n2 = ((1/2 + k + 1 + i) + 2)^2 + nu + t := ⟨n2 - (((1/2 + k + 1 + i) + 2)^2 +
      nu), by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamL_DG_id hk hi hnu ht hmu]
  positivity

end VolumeGap

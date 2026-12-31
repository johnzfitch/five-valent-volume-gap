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
private lemma lamL_DZ_id {i nu t mu : ℝ} (hi : 0 ≤ i) (hnu : 0 ≤ nu) (ht : 0 ≤ t) (hmu : 0 ≤ mu) :
    4 * ((((1 + i) + 2)^2 + nu + t) - (((1 + i) + 2)^2 + nu)) * (1 + i) + 6 * (1 + i)^2 + 12 * (1 + i) - (tLam 2 (((1
      + i) + 2)^2 + nu + t) (0) (((1 + i) + 2)^2 + nu) (0 + mu) (1 + i)) =
    (12*i^3*mu + 10*i^3*t + 72*i^2*mu + 44*i^2*t + 6*i*mu*nu + 123*i*mu + 55*i*t + 12*i + 45*mu + 6*nu + 21*t + 30) /
      (1*(2*i + 3)*(2*i + 5)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1 + i) + 2 * 2 - 1 = 2*i + 5 by ring]
  try rw [show 2 * (1 + i) + 2 * 2 - 3 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamL_DZ {c n2 N2 M2 : ℝ} (hc : 1 ≤ c) (hN : (c + 2)^2 ≤ N2) (hnn : N2 ≤ n2) (hM : 0 ≤ M2) :
    tLam 2 n2 (0) N2 M2 c ≤ 4 * (n2 - N2) * c + 6 * c^2 + 12 * c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨nu, hnu, rfl⟩ : ∃ nu : ℝ, 0 ≤ nu ∧ N2 = ((1 + i) + 2)^2 + nu := ⟨N2 - ((1 + i) + 2)^2, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ n2 = ((1 + i) + 2)^2 + nu + t := ⟨n2 - (((1 + i) + 2)^2 + nu), by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 0 + mu := ⟨M2 - 0, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamL_DZ_id hi hnu ht hmu]
  positivity

end VolumeGap

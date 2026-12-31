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
private lemma lamL_TZ_id {i nu t mu : ℝ} (hi : 0 ≤ i) (hnu : 0 ≤ nu) (ht : 0 ≤ t) (hmu : 0 ≤ mu) :
    4 * ((((1 + i) + (3/2))^2 + nu + t) - (((1 + i) + (3/2))^2 + nu)) * (1 + i) + 4 * (1 + i)^2 + 1 * (1 + i) - (tLam
      (3/2) (((1 + i) + (3/2))^2 + nu + t) (0) (((1 + i) + (3/2))^2 + nu) (1/4 + mu) (1 + i)) =
    (16*i^6 + 32*i^5*mu + 32*i^5*t + 116*i^5 + 288*i^4*mu + 244*i^4*t + 313*i^4 + 16*i^3*mu*nu + 992*i^3*mu + 4*i^3*nu
      + 712*i^3*t + 392*i^3 + 68*i^2*mu*nu + 1608*i^2*mu + 25*i^2*nu + 996*i^2*t + 247*i^2 + 76*i*mu*nu + 1190*i*mu +
      47*i*nu + 672*i*t + 104*i + 15*mu*nu + 300*mu + 26*nu + 176*t + 36) / (3*(i + 1)*(i + 2)*(2*i + 3)*(2*i + 5)) :=
      by
  simp only [tLam, tP]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 1 = 2*i + 4 by ring]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 3 = 2*i + 2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamL_TZ {c n2 N2 M2 : ℝ} (hc : 1 ≤ c) (hN : (c + (3/2))^2 ≤ N2) (hnn : N2 ≤ n2) (hM : 1/4 ≤ M2) :
    tLam (3/2) n2 (0) N2 M2 c ≤ 4 * (n2 - N2) * c + 4 * c^2 + 1 * c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨nu, hnu, rfl⟩ : ∃ nu : ℝ, 0 ≤ nu ∧ N2 = ((1 + i) + (3/2))^2 + nu := ⟨N2 - ((1 + i) + (3/2))^2, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ n2 = ((1 + i) + (3/2))^2 + nu + t := ⟨n2 - (((1 + i) + (3/2))^2 + nu), by
      linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamL_TZ_id hi hnu ht hmu]
  positivity

end VolumeGap

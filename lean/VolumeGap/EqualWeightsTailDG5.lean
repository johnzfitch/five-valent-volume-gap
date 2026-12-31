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
private lemma hA1_DG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    (1/2 + k + 3 + i) * tPi1 2 ((1/2 + k)^2) (1/2 + k + 3 + i) - (((1/2 + k + 3 + i) + 1) * tK1 2 ((1/2 + k + 2)^2 +
      mu) (1/2 + k + 3 + i) + (1/2 + k) * (1/2 + k + 3 + i)) =
    (12*i^4*k + 4*i^4*mu + 26*i^4 + 56*i^3*k^2 + 16*i^3*k*mu + 286*i^3*k + 56*i^3*mu + 365*i^3 + 96*i^2*k^3 +
      24*i^2*k^2*mu + 778*i^2*k^2 + 168*i^2*k*mu + 2073*i^2*k + 283*i^2*mu + 1849*i^2 + 72*i*k^4 + 16*i*k^3*mu +
      802*i*k^3 + 168*i*k^2*mu + 3271*i*k^2 + 566*i*k*mu + 5858*i*k + 600*i*mu + 3934*i + 20*k^5 + 4*k^4*mu + 284*k^4
      + 56*k^3*mu + 1563*k^3 + 283*k^2*mu + 4189*k^2 + 600*k*mu + 5506*k + 432*mu + 2856) / (4*(i + k + 2)*(i + k +
      3)*(i + k + 4)) := by
  simp only [tPi1, tK1, tR1, tE1_two]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 3 = 2*i + 2*k + 8 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) - 1 = 2*i + 2*k + 4 by ring]
  try rw [show 2 * (1/2 + k + 3 + i) - 1 = 2*i + 2*k + 6 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hA1_DG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 3 ≤ c) (hM : (m + 2)^2 ≤ M2) :
    (c + 1) * tK1 2 M2 c + m * c ≤ c * tPi1 2 (m^2) c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 3 + i := ⟨c - (1/2 + k) - 3, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hA1_DG_id hk hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hB1_DG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    tPi1 2 ((1/2 + k)^2) (1/2 + k + 3 + i) - (tK1 2 ((1/2 + k + 2)^2 + mu) (1/2 + k + 3 + i) + 2/3 * (1/2 + k + 3 + i)) =
    (2*i^4 + 32*i^3*k + 6*i^3*mu + 58*i^3 + 90*i^2*k^2 + 18*i^2*k*mu + 408*i^2*k + 57*i^2*mu + 430*i^2 + 92*i*k^3 +
      18*i*k^2*mu + 678*i*k^2 + 114*i*k*mu + 1568*i*k + 168*i*mu + 1160*i + 32*k^4 + 6*k^3*mu + 328*k^3 + 57*k^2*mu +
      1174*k^2 + 168*k*mu + 1772*k + 144*mu + 960) / (6*(i + k + 2)*(i + k + 3)*(i + k + 4)) := by
  simp only [tPi1, tK1, tR1, tE1_two]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 3 = 2*i + 2*k + 8 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) - 1 = 2*i + 2*k + 4 by ring]
  try rw [show 2 * (1/2 + k + 3 + i) - 1 = 2*i + 2*k + 6 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hB1_DG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 3 ≤ c) (hM : (m + 2)^2 ≤ M2) :
    tK1 2 M2 c + 2/3 * c ≤ tPi1 2 (m^2) c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 3 + i := ⟨c - (1/2 + k) - 3, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hB1_DG_id hk hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hC1_DG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    (1/2 + k + 3 + i)^2 - (tK1 2 ((1/2 + k + 2)^2 + mu) (1/2 + k + 3 + i)) =
    (6*i^3 + 4*i^2*k^2 + 38*i^2*k + 4*i^2*mu + 79*i^2 + 8*i*k^3 + 80*i*k^2 + 8*i*k*mu + 268*i*k + 22*i*mu + 293*i +
      4*k^4 + 48*k^3 + 4*k^2*mu + 213*k^2 + 22*k*mu + 413*k + 24*mu + 294) / (4*(i + k + 2)*(i + k + 3)) := by
  simp only [tPi1, tK1, tR1, tE1_two]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 3 = 2*i + 2*k + 8 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) - 1 = 2*i + 2*k + 4 by ring]
  try rw [show 2 * (1/2 + k + 3 + i) - 1 = 2*i + 2*k + 6 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hC1_DG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 3 ≤ c) (hM : (m + 2)^2 ≤ M2) :
    tK1 2 M2 c ≤ c^2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 3 + i := ⟨c - (1/2 + k) - 3, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hC1_DG_id hk hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hE1_DG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    tPi1 2 ((1/2 + k)^2) (1/2 + k + 3 + i) - (tK1 2 ((1/2 + k + 2)^2 + mu) (1/2 + k + 3 + i) + ((1/2 + k + 3 + i) - 3)) =
    (8*i^3*k + 2*i^3*mu + 17*i^3 + 26*i^2*k^2 + 6*i^2*k*mu + 129*i^2*k + 19*i^2*mu + 159*i^2 + 28*i*k^3 + 6*i*k^2*mu +
      219*i*k^2 + 38*i*k*mu + 554*i*k + 56*i*mu + 466*i + 10*k^4 + 2*k^3*mu + 107*k^3 + 19*k^2*mu + 407*k^2 + 56*k*mu
      + 670*k + 48*mu + 408) / (2*(i + k + 2)*(i + k + 3)*(i + k + 4)) := by
  simp only [tPi1, tK1, tR1, tE1_two]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 3 = 2*i + 2*k + 8 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) - 1 = 2*i + 2*k + 4 by ring]
  try rw [show 2 * (1/2 + k + 3 + i) - 1 = 2*i + 2*k + 6 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hE1_DG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 3 ≤ c) (hM : (m + 2)^2 ≤ M2) :
    tK1 2 M2 c + (c - 3) ≤ tPi1 2 (m^2) c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 3 + i := ⟨c - (1/2 + k) - 3, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hE1_DG_id hk hi hmu]
  positivity

end VolumeGap

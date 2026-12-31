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
private lemma hA1_TG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    (1/2 + k + 3 + i) * tPi1 (3/2) ((1/2 + k)^2) (1/2 + k + 3 + i) - (((1/2 + k + 3 + i) + 1) * tK1 (3/2) ((1/2 + k +
      (3/2))^2 + mu) (1/2 + k + 3 + i) + (1/2 + k) * (1/2 + k + 3 + i)) =
    (16*i^3*k + 8*i^3*mu + 36*i^3 + 72*i^2*k^2 + 24*i^2*k*mu + 324*i^2*k + 88*i^2*mu + 384*i^2 + 96*i*k^3 +
      24*i*k^2*mu + 692*i*k^2 + 176*i*k*mu + 1660*i*k + 318*i*mu + 1353*i + 40*k^4 + 8*k^3*mu + 404*k^3 + 88*k^2*mu +
      1514*k^2 + 318*k*mu + 2515*k + 378*mu + 1575) / (4*(i + k + 3)*(2*i + 2*k + 5)) := by
  simp only [tPi1, tK1, tR1, tE1_three]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 3 = 2*i + 2*k + 8 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 1 = 2*i + 2*k + 6 by ring]
  try rw [show (1/2 + k + 3 + i) - 1 = i + k + 5/2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hA1_TG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 3 ≤ c) (hM : (m + (3/2))^2 ≤ M2) :
    (c + 1) * tK1 (3/2) M2 c + m * c ≤ c * tPi1 (3/2) (m^2) c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 3 + i := ⟨c - (1/2 + k) - 3, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hA1_TG_id hk hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hB1_TG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    tPi1 (3/2) ((1/2 + k)^2) (1/2 + k + 3 + i) - (tK1 (3/2) ((1/2 + k + (3/2))^2 + mu) (1/2 + k + 3 + i) + 2/3 * (1/2
      + k + 3 + i)) =
    (2*i^3 + 24*i^2*k + 6*i^2*mu + 36*i^2 + 54*i*k^2 + 12*i*k*mu + 201*i*k + 39*i*mu + 175*i + 32*k^3 + 6*k^2*mu +
      198*k^2 + 39*k*mu + 397*k + 63*mu + 255) / (3*(i + k + 3)*(2*i + 2*k + 5)) := by
  simp only [tPi1, tK1, tR1, tE1_three]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 3 = 2*i + 2*k + 8 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 1 = 2*i + 2*k + 6 by ring]
  try rw [show (1/2 + k + 3 + i) - 1 = i + k + 5/2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hB1_TG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 3 ≤ c) (hM : (m + (3/2))^2 ≤ M2) :
    tK1 (3/2) M2 c + 2/3 * c ≤ tPi1 (3/2) (m^2) c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 3 + i := ⟨c - (1/2 + k) - 3, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hB1_TG_id hk hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hC1_TG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    (1/2 + k + 3 + i)^2 - (tK1 (3/2) ((1/2 + k + (3/2))^2 + mu) (1/2 + k + 3 + i)) =
    (16*i^2 + 8*i*k^2 + 64*i*k + 8*i*mu + 126*i + 8*k^3 + 76*k^2 + 8*k*mu + 238*k + 28*mu + 245) / (4*(2*i + 2*k + 5)) := by
  simp only [tPi1, tK1, tR1, tE1_three]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 3 = 2*i + 2*k + 8 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 1 = 2*i + 2*k + 6 by ring]
  try rw [show (1/2 + k + 3 + i) - 1 = i + k + 5/2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hC1_TG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 3 ≤ c) (hM : (m + (3/2))^2 ≤ M2) :
    tK1 (3/2) M2 c ≤ c^2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 3 + i := ⟨c - (1/2 + k) - 3, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hC1_TG_id hk hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hE1_TG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    tPi1 (3/2) ((1/2 + k)^2) (1/2 + k + 3 + i) - (tK1 (3/2) ((1/2 + k + (3/2))^2 + mu) (1/2 + k + 3 + i) + ((1/2 + k +
      3 + i) - 3)) =
    (12*i^2*k + 4*i^2*mu + 24*i^2 + 32*i*k^2 + 8*i*k*mu + 134*i*k + 26*i*mu + 147*i + 20*k^3 + 4*k^2*mu + 132*k^2 +
      26*k*mu + 295*k + 42*mu + 225) / (2*(i + k + 3)*(2*i + 2*k + 5)) := by
  simp only [tPi1, tK1, tR1, tE1_three]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 3 = 2*i + 2*k + 8 by ring]
  try rw [show 2 * ((1/2 + k + 3 + i) - 1) + 1 = 2*i + 2*k + 6 by ring]
  try rw [show (1/2 + k + 3 + i) - 1 = i + k + 5/2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hE1_TG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 3 ≤ c) (hM : (m + (3/2))^2 ≤ M2) :
    tK1 (3/2) M2 c + (c - 3) ≤ tPi1 (3/2) (m^2) c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 3 + i := ⟨c - (1/2 + k) - 3, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hE1_TG_id hk hi hmu]
  positivity

end VolumeGap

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
private lemma hA0_DG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    (1/2 + k + 1 + i) * tPi0 2 ((1/2 + k)^2) (1/2 + k + 1 + i) - (((1/2 + k + 1 + i) + 1) * tK0 2 ((1/2 + k + 2)^2 +
      mu) (1/2 + k + 1 + i) + (1/2 + k) * (1/2 + k + 1 + i)) =
    (12*i^2*k + 4*i^2*mu + 22*i^2 + 16*i*k^2 + 8*i*k*mu + 70*i*k + 12*i*mu + 71*i + 4*k^3 + 4*k^2*mu + 32*k^2 +
      12*k*mu + 63*k + 5*mu + 36) / (4*(i + k + 2)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 2 * 2 - 1 = 2*i + 2*k + 4 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 3 = 2*i + 2*k + 4 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hA0_DG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hM : (m + 2)^2 ≤ M2) :
    (c + 1) * tK0 2 M2 c + m * c ≤ c * tPi0 2 (m^2) c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hA0_DG_id hk hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hB0_DG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    tPi0 2 ((1/2 + k)^2) (1/2 + k + 1 + i) - (tK0 2 ((1/2 + k + 2)^2 + mu) (1/2 + k + 1 + i) + (1/2 + k + 1 + i)) =
    (8*i*k + 2*i*mu + 13*i + 2*k^2 + 2*k*mu + 11*k + mu + 8) / (2*(i + k + 2)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 2 * 2 - 1 = 2*i + 2*k + 4 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 3 = 2*i + 2*k + 4 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hB0_DG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hM : (m + 2)^2 ≤ M2) :
    tK0 2 M2 c + c ≤ tPi0 2 (m^2) c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hB0_DG_id hk hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hC0_DG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    5/4 * (1/2 + k + 1 + i)^2 - (tK0 2 ((1/2 + k + 2)^2 + mu) (1/2 + k + 1 + i)) =
    (4*i^3 + 12*i^2*k + 12*i^2 + 28*i*k^2 + 104*i*k + 16*i*mu + 125*i + 20*k^3 + 100*k^2 + 16*k*mu + 165*k + 8*mu +
      90) / (16*(i + k + 2)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 2 * 2 - 1 = 2*i + 2*k + 4 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 3 = 2*i + 2*k + 4 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hC0_DG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hM : (m + 2)^2 ≤ M2) :
    tK0 2 M2 c ≤ 5/4 * c^2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hC0_DG_id hk hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hD_DG_id {k i j mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hmu : 0 ≤ mu) :
    (((1/2 + k + 1 + i) + 1 + j) + (1/2 + k + 1 + i)) * tPi0 2 ((1/2 + k)^2) (1/2 + k + 1 + i) - ((((1/2 + k + 1 + i)
      + 1 + j) + (1/2 + k + 1 + i) + 2 * 2 - 2) * tK0 2 ((1/2 + k + 2)^2 + mu) (1/2 + k + 1 + i) + ((1/2 + k + 1 + i)
      + 1 + j) / 4) =
    (8*i^2*j + 64*i^2*k + 16*i^2*mu + 102*i^2 + 48*i*j*k + 8*i*j*mu + 78*i*j + 96*i*k^2 + 32*i*k*mu + 396*i*k +
      56*i*mu + 383*i + 16*j*k^2 + 8*j*k*mu + 70*j*k + 4*j*mu + 52*j + 32*k^3 + 16*k^2*mu + 206*k^2 + 56*k*mu + 391*k
      + 24*mu + 214) / (8*(i + k + 2)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 2 * 2 - 1 = 2*i + 2*k + 4 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * 2 - 1 = 2*i + 2*k + 6 by ring]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 3 = 2*i + 2*k + 4 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hD_DG {m c n M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hn : c + 1 ≤ n) (hM : (m + 2)^2 ≤ M2) :
    (n + c + 2 * 2 - 2) * tK0 2 M2 c + n / 4 ≤ (n + c) * tPi0 2 (m^2) c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1/2 + k + 1 + i) + 1 + j := ⟨n - (1/2 + k + 1 + i) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + 2)^2 + mu := ⟨M2 - (1/2 + k + 2)^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hD_DG_id hk hi hj hmu]
  positivity

end VolumeGap

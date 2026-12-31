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
private lemma hA0_TG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    (1/2 + k + 1 + i) * tPi0 (3/2) ((1/2 + k)^2) (1/2 + k + 1 + i) - (((1/2 + k + 1 + i) + 1) * tK0 (3/2) ((1/2 + k +
      (3/2))^2 + mu) (1/2 + k + 1 + i) + (1/2 + k) * (1/2 + k + 1 + i)) =
    (16*i^3*k + 8*i^3*mu + 28*i^3 + 40*i^2*k^2 + 24*i^2*k*mu + 156*i^2*k + 40*i^2*mu + 148*i^2 + 32*i*k^3 +
      24*i*k^2*mu + 196*i*k^2 + 80*i*k*mu + 372*i*k + 58*i*mu + 229*i + 8*k^4 + 8*k^3*mu + 68*k^3 + 40*k^2*mu +
      190*k^2 + 58*k*mu + 219*k + 20*mu + 90) / (4*(i + k + 2)*(2*i + 2*k + 3)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 2 * (3/2) - 1 = 2*i + 2*k + 3 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * (3/2) - 1 = 2*i + 2*k + 5 by ring]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 3 = 2*i + 2*k + 4 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hA0_TG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hM : (m + (3/2))^2 ≤ M2) :
    (c + 1) * tK0 (3/2) M2 c + m * c ≤ c * tPi0 (3/2) (m^2) c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hA0_TG_id hk hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hB0_TG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    tPi0 (3/2) ((1/2 + k)^2) (1/2 + k + 1 + i) - (tK0 (3/2) ((1/2 + k + (3/2))^2 + mu) (1/2 + k + 1 + i) + (1/2 + k + 1 + i)) =
    (12*i^2*k + 4*i^2*mu + 16*i^2 + 16*i*k^2 + 8*i*k*mu + 54*i*k + 10*i*mu + 41*i + 4*k^3 + 4*k^2*mu + 24*k^2 +
      10*k*mu + 39*k + 4*mu + 18) / (2*(i + k + 2)*(2*i + 2*k + 3)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 2 * (3/2) - 1 = 2*i + 2*k + 3 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * (3/2) - 1 = 2*i + 2*k + 5 by ring]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 3 = 2*i + 2*k + 4 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hB0_TG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hM : (m + (3/2))^2 ≤ M2) :
    tK0 (3/2) M2 c + c ≤ tPi0 (3/2) (m^2) c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hB0_TG_id hk hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hC0_TG_id {k i mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    5/4 * (1/2 + k + 1 + i)^2 - (tK0 (3/2) ((1/2 + k + (3/2))^2 + mu) (1/2 + k + 1 + i)) =
    (8*i^3 + 24*i^2*k + 36*i^2 + 56*i*k^2 + 200*i*k + 32*i*mu + 206*i + 40*k^3 + 180*k^2 + 32*k*mu + 270*k + 16*mu +
      135) / (16*(2*i + 2*k + 3)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 2 * (3/2) - 1 = 2*i + 2*k + 3 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * (3/2) - 1 = 2*i + 2*k + 5 by ring]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 3 = 2*i + 2*k + 4 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hC0_TG {m c M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hM : (m + (3/2))^2 ≤ M2) :
    tK0 (3/2) M2 c ≤ 5/4 * c^2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hC0_TG_id hk hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hD_TG_id {k i j mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hmu : 0 ≤ mu) :
    (((1/2 + k + 1 + i) + 1 + j) + (1/2 + k + 1 + i)) * tPi0 (3/2) ((1/2 + k)^2) (1/2 + k + 1 + i) - ((((1/2 + k + 1 +
      i) + 1 + j) + (1/2 + k + 1 + i) + 2 * (3/2) - 2) * tK0 (3/2) ((1/2 + k + (3/2))^2 + mu) (1/2 + k + 1 + i) +
      ((1/2 + k + 1 + i) + 1 + j) / 4) =
    (16*i^4 + 16*i^3*j + 160*i^3*k + 32*i^3*mu + 244*i^3 + 96*i^2*j*k + 16*i^2*j*mu + 140*i^2*j + 336*i^2*k^2 +
      96*i^2*k*mu + 1164*i^2*k + 160*i^2*mu + 968*i^2 + 112*i*j*k^2 + 32*i*j*k*mu + 368*i*j*k + 40*i*j*mu + 282*i*j +
      256*i*k^3 + 96*i*k^2*mu + 1396*i*k^2 + 320*i*k*mu + 2432*i*k + 232*i*mu + 1361*i + 32*j*k^3 + 16*j*k^2*mu +
      172*j*k^2 + 40*j*k*mu + 274*j*k + 16*j*mu + 132*j + 64*k^4 + 32*k^3*mu + 476*k^3 + 160*k^2*mu + 1256*k^2 +
      232*k*mu + 1393*k + 80*mu + 546) / (8*(i + k + 2)*(2*i + 2*k + 3)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 2 * (3/2) - 1 = 2*i + 2*k + 3 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * (3/2) - 1 = 2*i + 2*k + 5 by ring]
  try rw [show 2 * ((1/2 + k + 1 + i) - 1) + 3 = 2*i + 2*k + 4 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hD_TG {m c n M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hn : c + 1 ≤ n) (hM : (m + (3/2))^2 ≤ M2) :
    (n + c + 2 * (3/2) - 2) * tK0 (3/2) M2 c + n / 4 ≤ (n + c) * tPi0 (3/2) (m^2) c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1/2 + k + 1 + i) + 1 + j := ⟨n - (1/2 + k + 1 + i) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hD_TG_id hk hi hj hmu]
  positivity

end VolumeGap

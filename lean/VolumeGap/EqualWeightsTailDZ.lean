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
private lemma lamM_DZ_id {i nu t mu : ℝ} (hi : 0 ≤ i) (hnu : 0 ≤ nu) (ht : 0 ≤ t) (hmu : 0 ≤ mu) :
    4 * ((((1 + i) + 2)^2 + nu + t) - (((1 + i) + 2)^2 + nu)) * (1 + i) + 10 * (1 + i)^2 + 8 * (((1 + i) + 2)^2 + nu +
      t) / (1 + i) - (tLam 2 (((1 + i) + 2)^2 + nu + t) (0) (((1 + i) + 2)^2 + nu) (0 + mu) (1 + i)) =
    (16*i^5 + 12*i^4*mu + 10*i^4*t + 96*i^4 + 84*i^3*mu + 54*i^3*t + 332*i^3 + 6*i^2*mu*nu + 195*i^2*mu + 32*i^2*nu +
      131*i^2*t + 964*i^2 + 6*i*mu*nu + 168*i*mu + 134*i*nu + 204*i*t + 1606*i + 45*mu + 126*nu + 141*t + 990) / (1*(i
      + 1)*(2*i + 3)*(2*i + 5)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1 + i) + 2 * 2 - 1 = 2*i + 5 by ring]
  try rw [show 2 * (1 + i) + 2 * 2 - 3 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamM_DZ {c n2 N2 M2 : ℝ} (hc : 1 ≤ c) (hN : (c + 2)^2 ≤ N2) (hnn : N2 ≤ n2) (hM : 0 ≤ M2) :
    tLam 2 n2 (0) N2 M2 c ≤ 4 * (n2 - N2) * c + 10 * c^2 + 8 * n2 / c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨nu, hnu, rfl⟩ : ∃ nu : ℝ, 0 ≤ nu ∧ N2 = ((1 + i) + 2)^2 + nu := ⟨N2 - ((1 + i) + 2)^2, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ n2 = ((1 + i) + 2)^2 + nu + t := ⟨n2 - (((1 + i) + 2)^2 + nu), by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 0 + mu := ⟨M2 - 0, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamM_DZ_id hi hnu ht hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma lamP_DZ_id {i j mu : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hmu : 0 ≤ mu) :
    6 * (1 + i)^2 - (tLam 2 (((1 + i) + 1 + j)^2) (0) ((((1 + i) + 1 + j) + 2 - 1)^2) (1 + mu) (1 + i)) =
    (12*i^4 + 12*i^3*j + 12*i^3*mu + 66*i^3 + 12*i^2*j*mu + 84*i^2*j + 72*i^2*mu + 150*i^2 + 6*i*j^2*mu + 6*i*j^2 +
      36*i*j*mu + 186*i*j + 123*i*mu + 186*i + 6*j^2 + 114*j + 45*mu + 90) / (1*(2*i + 3)*(2*i + 5)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1 + i) + 2 * 2 - 1 = 2*i + 5 by ring]
  try rw [show 2 * (1 + i) + 2 * 2 - 3 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamP_DZ {c n M2 : ℝ} (hc : 1 ≤ c) (hn : c + 1 ≤ n) (hM : 1 ≤ M2) :
    tLam 2 (n^2) (0) ((n + 2 - 1)^2) M2 c ≤ 6 * c^2 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1 + i) + 1 + j := ⟨n - (1 + i) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1 + mu := ⟨M2 - 1, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamP_DZ_id hi hj hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma lamI_DZ_id {i j ga mu : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hga : 0 ≤ ga) (hmu : 0 ≤ mu) :
    0 - (tLam 2 (((1 + i) + 1 + j)^2) (0) ((((1 + i) + 1 + j) + 2)^2 + ga) (0 + mu) (1 + i)) =
    (6*ga*i^3 + 36*ga*i^2 + 6*ga*i*mu + 69*ga*i + 45*ga + 24*i^3*j + 12*i^3*mu + 24*i^3 + 12*i^2*j*mu + 144*i^2*j +
      84*i^2*mu + 162*i^2 + 6*i*j^2*mu + 48*i*j*mu + 288*i*j + 165*i*mu + 360*i + 6*j^2 + 204*j + 45*mu + 270) /
      (1*(2*i + 3)*(2*i + 5)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1 + i) + 2 * 2 - 1 = 2*i + 5 by ring]
  try rw [show 2 * (1 + i) + 2 * 2 - 3 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamI_DZ {c n N2 M2 : ℝ} (hc : 1 ≤ c) (hn : c + 1 ≤ n) (hN : (n + 2)^2 ≤ N2) (hM : 0 ≤ M2) :
    tLam 2 (n^2) (0) N2 M2 c ≤ 0 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1 + i) + 1 + j := ⟨n - (1 + i) - 1, by linarith, by ring⟩
  obtain ⟨ga, hga, rfl⟩ : ∃ ga : ℝ, 0 ≤ ga ∧ N2 = (((1 + i) + 1 + j) + 2)^2 + ga := ⟨N2 - (((1 + i) + 1 + j) + 2)^2,
      by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 0 + mu := ⟨M2 - 0, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamI_DZ_id hi hj hga hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma vI0_DZ_id {i j ga mu : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hga : 0 ≤ ga) (hmu : 0 ≤ mu) :
    tV0 2 (((1 + i) + 1 + j)^2) (0) ((((1 + i) + 1 + j) + 2)^2 + ga) (0 + mu) (1 + i) - ((((((1 + i) + 1 + j) + 2)^2 +
      ga) - ((1 + i) + 1 + j)^2) / 2) =
    (8*ga*i^5 + 76*ga*i^4 + 8*ga*i^3*mu + 280*ga*i^3 + 32*ga*i^2*mu + 497*ga*i^2 + 36*ga*i*mu + 420*ga*i + 12*ga*mu +
      132*ga + 32*i^5*j + 16*i^5*mu + 16*i^5 + 16*i^4*j*mu + 304*i^4*j + 176*i^4*mu + 152*i^4 + 8*i^3*j^2*mu +
      128*i^3*j*mu + 1120*i^3*j + 732*i^3*mu + 548*i^3 + 32*i^2*j^2*mu + 328*i^2*j*mu + 1988*i^2*j + 1404*i^2*mu +
      916*i^2 + 36*i*j^2*mu + 312*i*j*mu + 1680*i*j + 1216*i*mu + 672*i + 12*j^2*mu + 96*j*mu + 528*j + 384*mu + 144)
      / (2*(2*i + 3)*(2*i + 5)*(i + 2)^2) := by
  simp only [tV0, tU, tR0, tE0, tP]
  try rw [show 2 * ((1 + i) - 1) + 2 * 2 - 1 = 2*i + 3 by ring]
  try rw [show 2 * (1 + i) + 2 * 2 - 1 = 2*i + 5 by ring]
  try rw [show 2 * ((1 + i) - 1) + 3 = 2*i + 3 by ring]
  try rw [show (1 + i) - 1 + 1 = i + 1 by ring]
  try rw [show (1 + i) - 1 + 2 = i + 2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem vI0_DZ {c n N2 M2 : ℝ} (hc : 1 ≤ c) (hn : c + 1 ≤ n) (hN : (n + 2)^2 ≤ N2) (hM : 0 ≤ M2) :
    (N2 - n^2) / 2 ≤ tV0 2 (n^2) (0) N2 M2 c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1 + i) + 1 + j := ⟨n - (1 + i) - 1, by linarith, by ring⟩
  obtain ⟨ga, hga, rfl⟩ : ∃ ga : ℝ, 0 ≤ ga ∧ N2 = (((1 + i) + 1 + j) + 2)^2 + ga := ⟨N2 - (((1 + i) + 1 + j) + 2)^2,
      by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 0 + mu := ⟨M2 - 0, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [vI0_DZ_id hi hj hga hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hA0_DZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    (1 + i) * tPi0 2 (0) (1 + i) - (((1 + i) + 1) * tK0 2 (0 + mu) (1 + i) + 0 * (1 + i)) =
    (2*i^2*mu + 4*i*mu + 4*i + 6) / (1*(2*i + 3)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1 + i) - 1) + 2 * 2 - 1 = 2*i + 3 by ring]
  try rw [show 2 * (1 + i) + 2 * 2 - 1 = 2*i + 5 by ring]
  try rw [show 2 * ((1 + i) - 1) + 3 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hA0_DZ {c M2 : ℝ} (hc : 1 ≤ c) (hM : 0 ≤ M2) :
    (c + 1) * tK0 2 M2 c + 0 * c ≤ c * tPi0 2 (0) c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 0 + mu := ⟨M2 - 0, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hA0_DZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hB0_DZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    tPi0 2 (0) (1 + i) - (tK0 2 (0 + mu) (1 + i) + (1 + i)) =
    (2*i*mu + i + 3) / (1*(2*i + 3)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1 + i) - 1) + 2 * 2 - 1 = 2*i + 3 by ring]
  try rw [show 2 * (1 + i) + 2 * 2 - 1 = 2*i + 5 by ring]
  try rw [show 2 * ((1 + i) - 1) + 3 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hB0_DZ {c M2 : ℝ} (hc : 1 ≤ c) (hM : 0 ≤ M2) :
    tK0 2 M2 c + c ≤ tPi0 2 (0) c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 0 + mu := ⟨M2 - 0, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hB0_DZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hC0_DZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    5/4 * (1 + i)^2 - (tK0 2 (0 + mu) (1 + i)) =
    (2*i^3 + 3*i^2 + 8*i*mu + 8*i + 15) / (4*(2*i + 3)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1 + i) - 1) + 2 * 2 - 1 = 2*i + 3 by ring]
  try rw [show 2 * (1 + i) + 2 * 2 - 1 = 2*i + 5 by ring]
  try rw [show 2 * ((1 + i) - 1) + 3 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hC0_DZ {c M2 : ℝ} (hc : 1 ≤ c) (hM : 0 ≤ M2) :
    tK0 2 M2 c ≤ 5/4 * c^2 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 0 + mu := ⟨M2 - 0, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hC0_DZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hD_DZ_id {i j mu : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hmu : 0 ≤ mu) :
    (((1 + i) + 1 + j) + (1 + i)) * tPi0 2 (0) (1 + i) - ((((1 + i) + 1 + j) + (1 + i) + 2 * 2 - 2) * tK0 2 (1 + mu)
      (1 + i) + ((1 + i) + 1 + j) / 4) =
    (8*i^2*j + 16*i^2*mu + 22*i^2 + 8*i*j*mu + 30*i*j + 40*i*mu + 89*i + 21*j + 66) / (4*(2*i + 3)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1 + i) - 1) + 2 * 2 - 1 = 2*i + 3 by ring]
  try rw [show 2 * (1 + i) + 2 * 2 - 1 = 2*i + 5 by ring]
  try rw [show 2 * ((1 + i) - 1) + 3 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hD_DZ {c n M2 : ℝ} (hc : 1 ≤ c) (hn : c + 1 ≤ n) (hM : 1 ≤ M2) :
    (n + c + 2 * 2 - 2) * tK0 2 M2 c + n / 4 ≤ (n + c) * tPi0 2 (0) c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1 + i) + 1 + j := ⟨n - (1 + i) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1 + mu := ⟨M2 - 1, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hD_DZ_id hi hj hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma vI1_DZ_id {i j ga mu : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hga : 0 ≤ ga) (hmu : 0 ≤ mu) :
    tV1 2 (((2 + i) + 1 + j)^2) (0) ((((2 + i) + 1 + j) + 2)^2 + ga) (0 + mu) (2 + i) - ((((((2 + i) + 1 + j) + 2)^2 +
      ga) - ((2 + i) + 1 + j)^2) / 2) =
    (8*ga*i^5 + 60*ga*i^4 + 8*ga*i^3*mu + 176*ga*i^3 + 48*ga*i^2*mu + 253*ga*i^2 + 68*ga*i*mu + 178*ga*i + 20*ga*mu +
      49*ga + 64*i^6 + 32*i^5*j + 16*i^5*mu + 688*i^5 + 16*i^4*j*mu + 240*i^4*j + 192*i^4*mu + 2952*i^4 + 8*i^3*j^2*mu
      + 176*i^3*j*mu + 704*i^3*j + 948*i^3*mu + 6500*i^3 + 48*i^2*j^2*mu + 616*i^2*j*mu + 1012*i^2*j + 2204*i^2*mu +
      7776*i^2 + 68*i*j^2*mu + 720*i*j*mu + 712*i*j + 2124*i*mu + 4804*i + 20*j^2*mu + 200*j*mu + 196*j + 564*mu +
      1200) / (2*(2*i + 3)*(2*i + 5)*(i + 1)^2) := by
  simp only [tV1, tU, tR1, tE1_two, tP]
  try rw [show 2 * ((2 + i) - 1) + 3 = 2*i + 5 by ring]
  try rw [show 2 * ((2 + i) - 1) + 1 = 2*i + 3 by ring]
  try rw [show 2 * ((2 + i) - 1) - 1 = 2*i + 1 by ring]
  try rw [show (2 + i) - 1 + (2 - 2) = i + 1 by ring]
  try rw [show (2 + i) + (2 - 2) = i + 2 by ring]
  try rw [show 2 * (2 + i) - 1 = 2*i + 3 by ring]
  try rw [show (2 + i) - 1 + 1 = i + 2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem vI1_DZ {c n N2 M2 : ℝ} (hc : 2 ≤ c) (hn : c + 1 ≤ n) (hN : (n + 2)^2 ≤ N2) (hM : 0 ≤ M2) :
    (N2 - n^2) / 2 ≤ tV1 2 (n^2) (0) N2 M2 c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 2 + i := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (2 + i) + 1 + j := ⟨n - (2 + i) - 1, by linarith, by ring⟩
  obtain ⟨ga, hga, rfl⟩ : ∃ ga : ℝ, 0 ≤ ga ∧ N2 = (((2 + i) + 1 + j) + 2)^2 + ga := ⟨N2 - (((2 + i) + 1 + j) + 2)^2,
      by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 0 + mu := ⟨M2 - 0, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [vI1_DZ_id hi hj hga hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hA1_DZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    (2 + i) * tPi1 2 (0) (2 + i) - (((2 + i) + 1) * tK1 2 (0 + mu) (2 + i) + 0 * (2 + i)) =
    (8*i^4*mu + 8*i^4 + 64*i^3*mu + 56*i^3 + 170*i^2*mu + 134*i^2 + 150*i*mu + 130*i + 48) / (1*(2*i + 1)*(2*i +
      3)*(2*i + 5)) := by
  simp only [tPi1, tK1, tR1, tE1_two]
  try rw [show 2 * ((2 + i) - 1) + 3 = 2*i + 5 by ring]
  try rw [show 2 * ((2 + i) - 1) + 1 = 2*i + 3 by ring]
  try rw [show 2 * ((2 + i) - 1) - 1 = 2*i + 1 by ring]
  try rw [show 2 * (2 + i) - 1 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hA1_DZ {c M2 : ℝ} (hc : 2 ≤ c) (hM : 0 ≤ M2) :
    (c + 1) * tK1 2 M2 c + 0 * c ≤ c * tPi1 2 (0) c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 2 + i := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 0 + mu := ⟨M2 - 0, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hA1_DZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hB1_DZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    tPi1 2 (0) (2 + i) - (tK1 2 (0 + mu) (2 + i) + 2/3 * (2 + i)) =
    (8*i^4 + 24*i^3*mu + 40*i^3 + 120*i^2*mu + 58*i^2 + 150*i*mu + 20*i + 12) / (3*(2*i + 1)*(2*i + 3)*(2*i + 5)) := by
  simp only [tPi1, tK1, tR1, tE1_two]
  try rw [show 2 * ((2 + i) - 1) + 3 = 2*i + 5 by ring]
  try rw [show 2 * ((2 + i) - 1) + 1 = 2*i + 3 by ring]
  try rw [show 2 * ((2 + i) - 1) - 1 = 2*i + 1 by ring]
  try rw [show 2 * (2 + i) - 1 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hB1_DZ {c M2 : ℝ} (hc : 2 ≤ c) (hM : 0 ≤ M2) :
    tK1 2 M2 c + 2/3 * c ≤ tPi1 2 (0) c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 2 + i := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 0 + mu := ⟨M2 - 0, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hB1_DZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hC1_DZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    (2 + i)^2 - (tK1 2 (0 + mu) (2 + i)) =
    (6*i^3 + 4*i^2*mu + 27*i^2 + 10*i*mu + 34*i + 12) / (1*(2*i + 1)*(2*i + 3)) := by
  simp only [tPi1, tK1, tR1, tE1_two]
  try rw [show 2 * ((2 + i) - 1) + 3 = 2*i + 5 by ring]
  try rw [show 2 * ((2 + i) - 1) + 1 = 2*i + 3 by ring]
  try rw [show 2 * ((2 + i) - 1) - 1 = 2*i + 1 by ring]
  try rw [show 2 * (2 + i) - 1 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hC1_DZ {c M2 : ℝ} (hc : 2 ≤ c) (hM : 0 ≤ M2) :
    tK1 2 M2 c ≤ c^2 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 2 + i := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 0 + mu := ⟨M2 - 0, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hC1_DZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hE1_DZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    tPi1 2 (0) (2 + i) - (tK1 2 (0 + mu) (2 + i) + ((2 + i) - 3)) =
    (8*i^3*mu + 20*i^3 + 40*i^2*mu + 88*i^2 + 50*i*mu + 109*i + 39) / (1*(2*i + 1)*(2*i + 3)*(2*i + 5)) := by
  simp only [tPi1, tK1, tR1, tE1_two]
  try rw [show 2 * ((2 + i) - 1) + 3 = 2*i + 5 by ring]
  try rw [show 2 * ((2 + i) - 1) + 1 = 2*i + 3 by ring]
  try rw [show 2 * ((2 + i) - 1) - 1 = 2*i + 1 by ring]
  try rw [show 2 * (2 + i) - 1 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hE1_DZ {c M2 : ℝ} (hc : 2 ≤ c) (hM : 0 ≤ M2) :
    tK1 2 M2 c + (c - 3) ≤ tPi1 2 (0) c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 2 + i := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 0 + mu := ⟨M2 - 0, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hE1_DZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma vP_DZ_id {i j mu : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hmu : 0 ≤ mu) :
    tV1 2 (((2 + i) + 1 + j)^2) (0) ((((2 + i) + 1 + j) + 2 - 1)^2) (1 + mu) (2 + i) - ((2 + i) * ((2 + i) + 1 + j) /
      2 + ((2 + i) + 1 + j)^2 / (2 + i) / 4) =
    (88*i^7 + 24*i^6*j + 32*i^6*mu + 1124*i^6 + 32*i^5*j*mu + 264*i^5*j + 416*i^5*mu + 6090*i^5 + 16*i^4*j^2*mu +
      12*i^4*j^2 + 384*i^4*j*mu + 1298*i^4*j + 2264*i^4*mu + 18267*i^4 + 128*i^3*j^2*mu + 104*i^3*j^2 + 1680*i^3*j*mu
      + 3558*i^3*j + 6392*i^3*mu + 32846*i^3 + 328*i^2*j^2*mu + 277*i^2*j^2 + 3248*i^2*j*mu + 5372*i^2*j + 9488*i^2*mu
      + 35112*i^2 + 312*i*j^2*mu + 266*i*j^2 + 2656*i*j*mu + 3910*i*j + 6656*i*mu + 20120*i + 80*j^2*mu + 65*j^2 +
      640*j*mu + 942*j + 1536*mu + 4497) / (4*(i + 2)*(2*i + 3)*(2*i + 5)*(i + 1)^2) := by
  simp only [tV1, tU, tR1, tE1_two, tP]
  try rw [show 2 * ((2 + i) - 1) + 3 = 2*i + 5 by ring]
  try rw [show 2 * ((2 + i) - 1) + 1 = 2*i + 3 by ring]
  try rw [show 2 * ((2 + i) - 1) - 1 = 2*i + 1 by ring]
  try rw [show (2 + i) - 1 + (2 - 2) = i + 1 by ring]
  try rw [show (2 + i) + (2 - 2) = i + 2 by ring]
  try rw [show 2 * (2 + i) - 1 = 2*i + 3 by ring]
  try rw [show (2 + i) - 1 + 1 = i + 2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem vP_DZ {c n M2 : ℝ} (hc : 2 ≤ c) (hn : c + 1 ≤ n) (hM : 1 ≤ M2) :
    c * n / 2 + n^2 / c / 4 ≤ tV1 2 (n^2) (0) ((n + 2 - 1)^2) M2 c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 2 + i := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (2 + i) + 1 + j := ⟨n - (2 + i) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1 + mu := ⟨M2 - 1, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [vP_DZ_id hi hj hmu]
  positivity

end VolumeGap

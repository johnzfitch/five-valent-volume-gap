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
private lemma lamM_TZ_id {i nu t mu : ℝ} (hi : 0 ≤ i) (hnu : 0 ≤ nu) (ht : 0 ≤ t) (hmu : 0 ≤ mu) :
    4 * ((((1 + i) + (3/2))^2 + nu + t) - (((1 + i) + (3/2))^2 + nu)) * (1 + i) + 10 * (1 + i)^2 + 8 * (((1 + i) +
      (3/2))^2 + nu + t) / (1 + i) - (tLam (3/2) (((1 + i) + (3/2))^2 + nu + t) (0) (((1 + i) + (3/2))^2 + nu) (1/4 +
      mu) (1 + i)) =
    (88*i^6 + 32*i^5*mu + 32*i^5*t + 848*i^5 + 288*i^4*mu + 244*i^4*t + 3631*i^4 + 16*i^3*mu*nu + 992*i^3*mu +
      100*i^3*nu + 808*i^3*t + 9149*i^3 + 68*i^2*mu*nu + 1608*i^2*mu + 601*i^2*nu + 1572*i^2*t + 14353*i^2 +
      76*i*mu*nu + 1190*i*mu + 1175*i*nu + 1800*i*t + 12899*i + 15*mu*nu + 300*mu + 746*nu + 896*t + 4986) / (3*(i +
      1)*(i + 2)*(2*i + 3)*(2*i + 5)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 1 = 2*i + 4 by ring]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 3 = 2*i + 2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamM_TZ {c n2 N2 M2 : ℝ} (hc : 1 ≤ c) (hN : (c + (3/2))^2 ≤ N2) (hnn : N2 ≤ n2) (hM : 1/4 ≤ M2) :
    tLam (3/2) n2 (0) N2 M2 c ≤ 4 * (n2 - N2) * c + 10 * c^2 + 8 * n2 / c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨nu, hnu, rfl⟩ : ∃ nu : ℝ, 0 ≤ nu ∧ N2 = ((1 + i) + (3/2))^2 + nu := ⟨N2 - ((1 + i) + (3/2))^2, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ n2 = ((1 + i) + (3/2))^2 + nu + t := ⟨n2 - (((1 + i) + (3/2))^2 + nu), by
      linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamM_TZ_id hi hnu ht hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma lamP_TZ_id {i j mu : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hmu : 0 ≤ mu) :
    6 * (1 + i)^2 - (tLam (3/2) (((1 + i) + 1 + j)^2) (0) ((((1 + i) + 1 + j) + (3/2) - 1)^2) (1/4 + mu) (1 + i)) =
    (56*i^6 + 16*i^5*j + 32*i^5*mu + 496*i^5 + 32*i^4*j*mu + 148*i^4*j + 288*i^4*mu + 1794*i^4 + 16*i^3*j^2*mu +
      4*i^3*j^2 + 216*i^3*j*mu + 546*i^3*j + 992*i^3*mu + 3428*i^3 + 68*i^2*j^2*mu + 25*i^2*j^2 + 492*i^2*j*mu +
      999*i^2*j + 1608*i^2*mu + 3700*i^2 + 76*i*j^2*mu + 47*i*j^2 + 410*i*j*mu + 899*i*j + 1190*i*mu + 2166*i +
      15*j^2*mu + 26*j^2 + 75*j*mu + 314*j + 300*mu + 540) / (3*(i + 1)*(i + 2)*(2*i + 3)*(2*i + 5)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 1 = 2*i + 4 by ring]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 3 = 2*i + 2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamP_TZ {c n M2 : ℝ} (hc : 1 ≤ c) (hn : c + 1 ≤ n) (hM : 1/4 ≤ M2) :
    tLam (3/2) (n^2) (0) ((n + (3/2) - 1)^2) M2 c ≤ 6 * c^2 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1 + i) + 1 + j := ⟨n - (1 + i) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamP_TZ_id hi hj hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma lamI_TZ_id {i j ga mu : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hga : 0 ≤ ga) (hmu : 0 ≤ mu) :
    0 - (tLam (3/2) (((1 + i) + 1 + j)^2) (0) ((((1 + i) + 1 + j) + (3/2))^2 + ga) (1/4 + mu) (1 + i)) =
    (16*ga*i^5 + 140*ga*i^4 + 16*ga*i^3*mu + 480*ga*i^3 + 68*ga*i^2*mu + 805*ga*i^2 + 76*ga*i*mu + 659*ga*i + 15*ga*mu
      + 210*ga + 16*i^6 + 48*i^5*j + 32*i^5*mu + 224*i^5 + 32*i^4*j*mu + 428*i^4*j + 320*i^4*mu + 1236*i^4 +
      16*i^3*j^2*mu + 4*i^3*j^2 + 248*i^3*j*mu + 1506*i^3*j + 1224*i^3*mu + 3472*i^3 + 68*i^2*j^2*mu + 25*i^2*j^2 +
      628*i^2*j*mu + 2609*i^2*j + 2168*i^2*mu + 5258*i^2 + 76*i*j^2*mu + 47*i*j^2 + 562*i*j*mu + 2217*i*j + 1676*i*mu
      + 4074*i + 15*j^2*mu + 26*j^2 + 105*j*mu + 734*j + 390*mu + 1260) / (3*(i + 1)*(i + 2)*(2*i + 3)*(2*i + 5)) :=
      by
  simp only [tLam, tP]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 1 = 2*i + 4 by ring]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 3 = 2*i + 2 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamI_TZ {c n N2 M2 : ℝ} (hc : 1 ≤ c) (hn : c + 1 ≤ n) (hN : (n + (3/2))^2 ≤ N2) (hM : 1/4 ≤ M2) :
    tLam (3/2) (n^2) (0) N2 M2 c ≤ 0 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1 + i) + 1 + j := ⟨n - (1 + i) - 1, by linarith, by ring⟩
  obtain ⟨ga, hga, rfl⟩ : ∃ ga : ℝ, 0 ≤ ga ∧ N2 = (((1 + i) + 1 + j) + (3/2))^2 + ga := ⟨N2 - (((1 + i) + 1 + j) +
      (3/2))^2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamI_TZ_id hi hj hga hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma vI0_TZ_id {i j ga mu : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hga : 0 ≤ ga) (hmu : 0 ≤ mu) :
    tV0 (3/2) (((1 + i) + 1 + j)^2) (0) ((((1 + i) + 1 + j) + (3/2))^2 + ga) (1/4 + mu) (1 + i) - ((((((1 + i) + 1 +
      j) + (3/2))^2 + ga) - ((1 + i) + 1 + j)^2) / 2) =
    (64*ga*i^5 + 496*ga*i^4 + 64*ga*i^3*mu + 1512*ga*i^3 + 240*ga*i^2*mu + 2248*ga*i^2 + 280*ga*i*mu + 1612*ga*i +
      104*ga*mu + 440*ga + 64*i^6 + 192*i^5*j + 128*i^5*mu + 768*i^5 + 128*i^4*j*mu + 1520*i^4*j + 1216*i^4*mu +
      3640*i^4 + 64*i^3*j^2*mu + 16*i^3*j^2 + 928*i^3*j*mu + 4720*i^3*j + 4448*i^3*mu + 8748*i^3 + 240*i^2*j^2*mu +
      60*i^2*j^2 + 2240*i^2*j*mu + 7124*i^2*j + 7696*i^2*mu + 11198*i^2 + 280*i*j^2*mu + 70*i*j^2 + 2168*i*j*mu +
      5168*i*j + 6240*i*mu + 7161*i + 104*j^2*mu + 26*j^2 + 728*j*mu + 1424*j + 1904*mu + 1754) / (8*(i + 2)*(2*i +
      3)^3) := by
  simp only [tV0, tU, tR0, tE0, tP]
  try rw [show 2 * ((1 + i) - 1) + 2 * (3/2) - 1 = 2*i + 2 by ring]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 1 = 2*i + 4 by ring]
  try rw [show 2 * ((1 + i) - 1) + 3 = 2*i + 3 by ring]
  try rw [show (1 + i) - 1 + (3/2) = i + 3/2 by ring]
  try rw [show (1 + i) - 1 + 1 = i + 1 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem vI0_TZ {c n N2 M2 : ℝ} (hc : 1 ≤ c) (hn : c + 1 ≤ n) (hN : (n + (3/2))^2 ≤ N2) (hM : 1/4 ≤ M2) :
    (N2 - n^2) / 2 ≤ tV0 (3/2) (n^2) (0) N2 M2 c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1 + i) + 1 + j := ⟨n - (1 + i) - 1, by linarith, by ring⟩
  obtain ⟨ga, hga, rfl⟩ : ∃ ga : ℝ, 0 ≤ ga ∧ N2 = (((1 + i) + 1 + j) + (3/2))^2 + ga := ⟨N2 - (((1 + i) + 1 + j) +
      (3/2))^2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [vI0_TZ_id hi hj hga hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hA0_TZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    (1 + i) * tPi0 (3/2) (0) (1 + i) - (((1 + i) + 1) * tK0 (3/2) (1/4 + mu) (1 + i) + 0 * (1 + i)) =
    (2*i^3*mu + i^3 + 7*i^2*mu + 6*i^2 + 6*i*mu + 10*i + 5) / (1*(i + 1)*(2*i + 3)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1 + i) - 1) + 2 * (3/2) - 1 = 2*i + 2 by ring]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 1 = 2*i + 4 by ring]
  try rw [show 2 * ((1 + i) - 1) + 3 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hA0_TZ {c M2 : ℝ} (hc : 1 ≤ c) (hM : 1/4 ≤ M2) :
    (c + 1) * tK0 (3/2) M2 c + 0 * c ≤ c * tPi0 (3/2) (0) c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hA0_TZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hB0_TZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    tPi0 (3/2) (0) (1 + i) - (tK0 (3/2) (1/4 + mu) (1 + i) + (1 + i)) =
    (2*i^2*mu + i^2 + 3*i*mu + 3*i + 2) / (1*(i + 1)*(2*i + 3)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1 + i) - 1) + 2 * (3/2) - 1 = 2*i + 2 by ring]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 1 = 2*i + 4 by ring]
  try rw [show 2 * ((1 + i) - 1) + 3 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hB0_TZ {c M2 : ℝ} (hc : 1 ≤ c) (hM : 1/4 ≤ M2) :
    tK0 (3/2) M2 c + c ≤ tPi0 (3/2) (0) c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hB0_TZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hC0_TZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    5/4 * (1 + i)^2 - (tK0 (3/2) (1/4 + mu) (1 + i)) =
    (i^3 + 3*i^2 + 4*i*mu + 7*i + 5) / (4*(i + 1)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1 + i) - 1) + 2 * (3/2) - 1 = 2*i + 2 by ring]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 1 = 2*i + 4 by ring]
  try rw [show 2 * ((1 + i) - 1) + 3 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hC0_TZ {c M2 : ℝ} (hc : 1 ≤ c) (hM : 1/4 ≤ M2) :
    tK0 (3/2) M2 c ≤ 5/4 * c^2 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hC0_TZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hD_TZ_id {i j mu : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hmu : 0 ≤ mu) :
    (((1 + i) + 1 + j) + (1 + i)) * tPi0 (3/2) (0) (1 + i) - ((((1 + i) + 1 + j) + (1 + i) + 2 * (3/2) - 2) * tK0
      (3/2) (1/4 + mu) (1 + i) + ((1 + i) + 1 + j) / 4) =
    (8*i^4 + 8*i^3*j + 16*i^3*mu + 50*i^3 + 8*i^2*j*mu + 30*i^2*j + 56*i^2*mu + 123*i^2 + 12*i*j*mu + 39*i*j + 48*i*mu
      + 135*i + 17*j + 54) / (4*(i + 1)*(2*i + 3)) := by
  simp only [tPi0, tK0, tR0, tE0]
  try rw [show 2 * ((1 + i) - 1) + 2 * (3/2) - 1 = 2*i + 2 by ring]
  try rw [show 2 * (1 + i) + 2 * (3/2) - 1 = 2*i + 4 by ring]
  try rw [show 2 * ((1 + i) - 1) + 3 = 2*i + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hD_TZ {c n M2 : ℝ} (hc : 1 ≤ c) (hn : c + 1 ≤ n) (hM : 1/4 ≤ M2) :
    (n + c + 2 * (3/2) - 2) * tK0 (3/2) M2 c + n / 4 ≤ (n + c) * tPi0 (3/2) (0) c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 + i := ⟨c - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1 + i) + 1 + j := ⟨n - (1 + i) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hD_TZ_id hi hj hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma vI1_TZ_id {i j ga mu : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hga : 0 ≤ ga) (hmu : 0 ≤ mu) :
    tV1 (3/2) (((2 + i) + 1 + j)^2) (0) ((((2 + i) + 1 + j) + (3/2))^2 + ga) (1/4 + mu) (2 + i) - ((((((2 + i) + 1 +
      j) + (3/2))^2 + ga) - ((2 + i) + 1 + j)^2) / 2) =
    (32*ga*i^4 + 168*ga*i^3 + 32*ga*i^2*mu + 336*ga*i^2 + 168*ga*i*mu + 316*ga*i + 184*ga*mu + 120*ga + 288*i^5 +
      96*i^4*j + 64*i^4*mu + 2320*i^4 + 64*i^3*j*mu + 520*i^3*j + 640*i^3*mu + 7204*i^3 + 32*i^2*j^2*mu + 8*i^2*j^2 +
      624*i^2*j*mu + 1140*i^2*j + 2736*i^2*mu + 10956*i^2 + 168*i*j^2*mu + 42*i*j^2 + 1880*i*j*mu + 1292*i*j +
      5408*i*mu + 8369*i + 184*j^2*mu + 46*j^2 + 1656*j*mu + 636*j + 3824*mu + 2642) / (8*(i + 2)*(2*i + 1)*(2*i + 3))
      := by
  simp only [tV1, tU, tR1, tE1_three, tP]
  try rw [show (2 + i) - 1 + ((3/2) - 2) = i + 1/2 by ring]
  try rw [show 2 * ((2 + i) - 1) + 3 = 2*i + 5 by ring]
  try rw [show 2 * ((2 + i) - 1) + 1 = 2*i + 3 by ring]
  try rw [show (2 + i) + ((3/2) - 2) = i + 3/2 by ring]
  try rw [show (2 + i) - 1 + 1 = i + 2 by ring]
  try rw [show (2 + i) - 1 = i + 1 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem vI1_TZ {c n N2 M2 : ℝ} (hc : 2 ≤ c) (hn : c + 1 ≤ n) (hN : (n + (3/2))^2 ≤ N2) (hM : 1/4 ≤ M2) :
    (N2 - n^2) / 2 ≤ tV1 (3/2) (n^2) (0) N2 M2 c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 2 + i := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (2 + i) + 1 + j := ⟨n - (2 + i) - 1, by linarith, by ring⟩
  obtain ⟨ga, hga, rfl⟩ : ∃ ga : ℝ, 0 ≤ ga ∧ N2 = (((2 + i) + 1 + j) + (3/2))^2 + ga := ⟨N2 - (((2 + i) + 1 + j) +
      (3/2))^2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [vI1_TZ_id hi hj hga hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hA1_TZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    (2 + i) * tPi1 (3/2) (0) (2 + i) - (((2 + i) + 1) * tK1 (3/2) (1/4 + mu) (2 + i) + 0 * (2 + i)) =
    (2*i^3*mu + 3*i^3 + 13*i^2*mu + 13*i^2 + 27*i*mu + 18*i + 18*mu + 8) / (1*(i + 1)*(2*i + 3)) := by
  simp only [tPi1, tK1, tR1, tE1_three]
  try rw [show 2 * ((2 + i) - 1) + 3 = 2*i + 5 by ring]
  try rw [show 2 * ((2 + i) - 1) + 1 = 2*i + 3 by ring]
  try rw [show (2 + i) - 1 = i + 1 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hA1_TZ {c M2 : ℝ} (hc : 2 ≤ c) (hM : 1/4 ≤ M2) :
    (c + 1) * tK1 (3/2) M2 c + 0 * c ≤ c * tPi1 (3/2) (0) c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 2 + i := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hA1_TZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hB1_TZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    tPi1 (3/2) (0) (2 + i) - (tK1 (3/2) (1/4 + mu) (2 + i) + 2/3 * (2 + i)) =
    (2*i^3 + 6*i^2*mu + 6*i^2 + 21*i*mu + 4*i + 18*mu) / (3*(i + 1)*(2*i + 3)) := by
  simp only [tPi1, tK1, tR1, tE1_three]
  try rw [show 2 * ((2 + i) - 1) + 3 = 2*i + 5 by ring]
  try rw [show 2 * ((2 + i) - 1) + 1 = 2*i + 3 by ring]
  try rw [show (2 + i) - 1 = i + 1 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hB1_TZ {c M2 : ℝ} (hc : 2 ≤ c) (hM : 1/4 ≤ M2) :
    tK1 (3/2) M2 c + 2/3 * c ≤ tPi1 (3/2) (0) c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 2 + i := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hB1_TZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hC1_TZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    (2 + i)^2 - (tK1 (3/2) (1/4 + mu) (2 + i)) =
    (2*i^2 + i*mu + 6*i + 2*mu + 4) / (1*(i + 1)) := by
  simp only [tPi1, tK1, tR1, tE1_three]
  try rw [show 2 * ((2 + i) - 1) + 3 = 2*i + 5 by ring]
  try rw [show 2 * ((2 + i) - 1) + 1 = 2*i + 3 by ring]
  try rw [show (2 + i) - 1 = i + 1 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hC1_TZ {c M2 : ℝ} (hc : 2 ≤ c) (hM : 1/4 ≤ M2) :
    tK1 (3/2) M2 c ≤ c^2 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 2 + i := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hC1_TZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma hE1_TZ_id {i mu : ℝ} (hi : 0 ≤ i) (hmu : 0 ≤ mu) :
    tPi1 (3/2) (0) (2 + i) - (tK1 (3/2) (1/4 + mu) (2 + i) + ((2 + i) - 3)) =
    (2*i^2*mu + 5*i^2 + 7*i*mu + 12*i + 6*mu + 7) / (1*(i + 1)*(2*i + 3)) := by
  simp only [tPi1, tK1, tR1, tE1_three]
  try rw [show 2 * ((2 + i) - 1) + 3 = 2*i + 5 by ring]
  try rw [show 2 * ((2 + i) - 1) + 1 = 2*i + 3 by ring]
  try rw [show (2 + i) - 1 = i + 1 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem hE1_TZ {c M2 : ℝ} (hc : 2 ≤ c) (hM : 1/4 ≤ M2) :
    tK1 (3/2) M2 c + (c - 3) ≤ tPi1 (3/2) (0) c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 2 + i := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [hE1_TZ_id hi hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma vP_TZ_id {i j mu : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hmu : 0 ≤ mu) :
    tV1 (3/2) (((2 + i) + 1 + j)^2) (0) ((((2 + i) + 1 + j) + (3/2) - 1)^2) (1/4 + mu) (2 + i) - ((2 + i) * ((2 + i) +
      1 + j) / 2 + ((2 + i) + 1 + j)^2 / (2 + i) / 4) =
    (104*i^5 + 8*i^4*j + 32*i^4*mu + 796*i^4 + 32*i^3*j*mu + 44*i^3*j + 288*i^3*mu + 2374*i^3 + 16*i^2*j^2*mu +
      280*i^2*j*mu + 124*i^2*j + 1072*i^2*mu + 3479*i^2 + 84*i*j^2*mu + 13*i*j^2 + 772*i*j*mu + 226*i*j + 1848*i*mu +
      2558*i + 92*j^2*mu + 20*j^2 + 644*j*mu + 168*j + 1176*mu + 781) / (4*(i + 2)*(2*i + 1)*(2*i + 3)) := by
  simp only [tV1, tU, tR1, tE1_three, tP]
  try rw [show (2 + i) - 1 + ((3/2) - 2) = i + 1/2 by ring]
  try rw [show 2 * ((2 + i) - 1) + 3 = 2*i + 5 by ring]
  try rw [show 2 * ((2 + i) - 1) + 1 = 2*i + 3 by ring]
  try rw [show (2 + i) + ((3/2) - 2) = i + 3/2 by ring]
  try rw [show (2 + i) - 1 + 1 = i + 2 by ring]
  try rw [show (2 + i) - 1 = i + 1 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem vP_TZ {c n M2 : ℝ} (hc : 2 ≤ c) (hn : c + 1 ≤ n) (hM : 1/4 ≤ M2) :
    c * n / 2 + n^2 / c / 4 ≤ tV1 (3/2) (n^2) (0) ((n + (3/2) - 1)^2) M2 c := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 2 + i := ⟨c - 2, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (2 + i) + 1 + j := ⟨n - (2 + i) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = 1/4 + mu := ⟨M2 - 1/4, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [vP_TZ_id hi hj hmu]
  positivity

end VolumeGap

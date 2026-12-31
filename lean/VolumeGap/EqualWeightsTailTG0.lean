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
private lemma lamM_TG_id {k i nu t mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hnu : 0 ≤ nu) (ht : 0 ≤ t) (hmu : 0 ≤ mu) :
    4 * ((((1/2 + k + 1 + i) + (3/2))^2 + nu + t) - (((1/2 + k + 1 + i) + (3/2))^2 + nu)) * (1/2 + k + 1 + i) + 10 *
      (1/2 + k + 1 + i)^2 + 8 * (((1/2 + k + 1 + i) + (3/2))^2 + nu + t) / (1/2 + k + 1 + i) - (tLam (3/2) (((1/2 + k
      + 1 + i) + (3/2))^2 + nu + t) ((1/2 + k)^2) (((1/2 + k + 1 + i) + (3/2))^2 + nu) ((1/2 + k + (3/2))^2 + mu) (1/2
      + k + 1 + i)) =
    (352*i^6 + 2496*i^5*k + 128*i^5*mu + 128*i^5*t + 4896*i^5 + 7072*i^4*k^2 + 640*i^4*k*mu + 640*i^4*k*t +
      28768*i^4*k + 1472*i^4*mu + 1296*i^4*t + 29444*i^4 + 10368*i^3*k^3 + 1280*i^3*k^2*mu + 1216*i^3*k^2*t +
      64768*i^3*k^2 + 5888*i^3*k*mu + 192*i^3*k*nu + 5120*i^3*k*t + 136208*i^3*k + 64*i^3*mu*nu + 6592*i^3*mu +
      624*i^3*nu + 5488*i^3*t + 97740*i^3 + 8352*i^2*k^4 + 1280*i^2*k^3*mu + 1088*i^2*k^3*t + 70656*i^2*k^3 +
      8832*i^2*k^2*mu + 448*i^2*k^2*nu + 7088*i^2*k^2*t + 226772*i^2*k^2 + 192*i^2*k*mu*nu + 19776*i^2*k*mu +
      2848*i^2*k*nu + 15968*i^2*k*t + 330848*i^2*k + 368*i^2*mu*nu + 14272*i^2*mu + 4260*i^2*nu + 12636*i^2*t +
      187317*i^2 + 3520*i*k^5 + 640*i*k^4*mu + 448*i*k^4*t + 37600*i*k^4 + 5888*i*k^3*mu + 320*i*k^3*nu + 4000*i*k^3*t
      + 162696*i*k^3 + 192*i*k^2*mu*nu + 19776*i*k^2*mu + 3248*i*k^2*nu + 14272*i*k^2*t + 359764*i*k^2 + 736*i*k*mu*nu
      + 28544*i*k*mu + 9816*i*k*nu + 24072*i*k*t + 410274*i*k + 624*i*mu*nu + 14784*i*mu + 9444*i*nu + 16140*i*t +
      194409*i + 608*k^6 + 128*k^5*mu + 64*k^5*t + 7840*k^5 + 1472*k^4*mu + 64*k^4*nu + 736*k^4*t + 42688*k^4 +
      64*k^3*mu*nu + 6592*k^3*mu + 1024*k^3*nu + 3792*k^3*t + 126656*k^3 + 368*k^2*mu*nu + 14272*k^2*mu + 4944*k^2*nu
      + 10536*k^2*t + 217602*k^2 + 624*k*mu*nu + 14784*k*mu + 9696*k*nu + 15240*k*t + 206334*k + 288*mu*nu + 5760*mu +
      6840*nu + 9000*t + 84510) / (12*(i + k + 2)*(i + k + 3)*(2*i + 2*k + 3)*(2*i + 2*k + 5)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * (3/2) - 1 = 2*i + 2*k + 5 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * (3/2) - 3 = 2*i + 2*k + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamM_TG {m c n2 N2 M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hN : (c + (3/2))^2 ≤ N2) (hnn : N2 ≤ n2) (hM : (m + (3/2))^2 ≤ M2) :
    tLam (3/2) n2 (m^2) N2 M2 c ≤ 4 * (n2 - N2) * c + 10 * c^2 + 8 * n2 / c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨nu, hnu, rfl⟩ : ∃ nu : ℝ, 0 ≤ nu ∧ N2 = ((1/2 + k + 1 + i) + (3/2))^2 + nu := ⟨N2 - ((1/2 + k + 1 + i) +
      (3/2))^2, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ n2 = ((1/2 + k + 1 + i) + (3/2))^2 + nu + t := ⟨n2 - (((1/2 + k + 1 + i) +
      (3/2))^2 + nu), by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamM_TG_id hk hi hnu ht hmu]
  positivity

set_option maxHeartbeats 800000 in
private lemma lamP_TG_id {k i j mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hj : 0 ≤ j) (hmu : 0 ≤ mu) :
    6 * (1/2 + k + 1 + i)^2 - (tLam (3/2) (((1/2 + k + 1 + i) + 1 + j)^2) ((1/2 + k)^2) ((((1/2 + k + 1 + i) + 1 + j)
      + (3/2) - 1)^2) ((1/2 + k + (3/2))^2 + mu) (1/2 + k + 1 + i)) =
    (112*i^6 + 32*i^5*j + 864*i^5*k + 64*i^5*mu + 1552*i^5 + 352*i^4*j*k + 64*i^4*j*mu + 600*i^4*j + 2608*i^4*k^2 +
      320*i^4*k*mu + 9936*i^4*k + 736*i^4*mu + 9056*i^4 + 96*i^3*j^2*k + 32*i^3*j^2*mu + 120*i^3*j^2 + 992*i^3*j*k^2 +
      256*i^3*j*k*mu + 3984*i^3*j*k + 560*i^3*j*mu + 3700*i^3*j + 4032*i^3*k^3 + 640*i^3*k^2*mu + 23888*i^3*k^2 +
      2944*i^3*k*mu + 45776*i^3*k + 3296*i^3*mu + 28244*i^3 + 224*i^2*j^2*k^2 + 96*i^2*j^2*k*mu + 848*i^2*j^2*k +
      184*i^2*j^2*mu + 690*i^2*j^2 + 1184*i^2*j*k^3 + 384*i^2*j*k^2*mu + 7640*i^2*j*k^2 + 1680*i^2*j*k*mu +
      15572*i^2*j*k + 1728*i^2*j*mu + 9990*i^2*j + 3408*i^2*k^4 + 640*i^2*k^3*mu + 27568*i^2*k^3 + 4416*i^2*k^2*mu +
      81680*i^2*k^2 + 9888*i^2*k*mu + 104828*i^2*k + 7136*i^2*mu + 49059*i^2 + 160*i*j^2*k^3 + 96*i*j^2*k^2*mu +
      1048*i*j^2*k^2 + 368*i*j^2*k*mu + 2028*i*j^2*k + 312*i*j^2*mu + 1170*i*j^2 + 640*i*j*k^4 + 256*i*j*k^3*mu +
      5728*i*j*k^3 + 1680*i*j*k^2*mu + 18304*i*j*k^2 + 3456*i*j*k*mu + 24720*i*j*k + 2160*i*j*mu + 11898*i*j +
      1504*i*k^5 + 320*i*k^4*mu + 15456*i*k^4 + 2944*i*k^3*mu + 62256*i*k^3 + 9888*i*k^2*mu + 122668*i*k^2 +
      14272*i*k*mu + 118038*i*k + 7392*i*mu + 44307*i + 32*j^2*k^4 + 32*j^2*k^3*mu + 320*j^2*k^3 + 184*j^2*k^2*mu +
      1032*j^2*k^2 + 312*j^2*k*mu + 1296*j^2*k + 144*j^2*mu + 540*j^2 + 128*j*k^5 + 64*j*k^4*mu + 1472*j*k^4 +
      560*j*k^3*mu + 6432*j*k^3 + 1728*j*k^2*mu + 13344*j*k^2 + 2160*j*k*mu + 13104*j*k + 864*j*mu + 4860*j + 272*k^6
      + 64*k^5*mu + 3392*k^5 + 736*k^4*mu + 17296*k^4 + 3296*k^3*mu + 46084*k^3 + 7136*k^2*mu + 67539*k^2 + 7392*k*mu
      + 51507*k + 2880*mu + 15930) / (6*(i + k + 2)*(i + k + 3)*(2*i + 2*k + 3)*(2*i + 2*k + 5)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * (3/2) - 1 = 2*i + 2*k + 5 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * (3/2) - 3 = 2*i + 2*k + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamP_TG {m c n M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hn : c + 1 ≤ n) (hM : (m + (3/2))^2 ≤ M2) :
    tLam (3/2) (n^2) (m^2) ((n + (3/2) - 1)^2) M2 c ≤ 6 * c^2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = (1/2 + k + 1 + i) + 1 + j := ⟨n - (1/2 + k + 1 + i) - 1, by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamP_TG_id hk hi hj hmu]
  positivity

end VolumeGap

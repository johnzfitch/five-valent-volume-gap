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
private lemma lamL_TG_id {k i nu t mu : ℝ} (hk : 0 ≤ k) (hi : 0 ≤ i) (hnu : 0 ≤ nu) (ht : 0 ≤ t) (hmu : 0 ≤ mu) :
    4 * ((((1/2 + k + 1 + i) + (3/2))^2 + nu + t) - (((1/2 + k + 1 + i) + (3/2))^2 + nu)) * (1/2 + k + 1 + i) + 4 *
      (1/2 + k + 1 + i)^2 + 1 * (1/2 + k + 1 + i) - (tLam (3/2) (((1/2 + k + 1 + i) + (3/2))^2 + nu + t) ((1/2 + k)^2)
      (((1/2 + k + 1 + i) + (3/2))^2 + nu) ((1/2 + k + (3/2))^2 + mu) (1/2 + k + 1 + i)) =
    (64*i^6 + 768*i^5*k + 128*i^5*mu + 128*i^5*t + 1104*i^5 + 2752*i^4*k^2 + 640*i^4*k*mu + 640*i^4*k*t + 9808*i^4*k +
      1472*i^4*mu + 1296*i^4*t + 7772*i^4 + 4608*i^3*k^3 + 1280*i^3*k^2*mu + 1216*i^3*k^2*t + 26848*i^3*k^2 +
      5888*i^3*k*mu + 192*i^3*k*nu + 5120*i^3*k*t + 49520*i^3*k + 64*i^3*mu*nu + 6592*i^3*mu + 240*i^3*nu + 5104*i^3*t
      + 28128*i^3 + 4032*i^2*k^4 + 1280*i^2*k^3*mu + 1088*i^2*k^3*t + 32736*i^2*k^3 + 8832*i^2*k^2*mu + 448*i^2*k^2*nu
      + 7088*i^2*k^2*t + 96740*i^2*k^2 + 192*i^2*k*mu*nu + 19776*i^2*k*mu + 1696*i^2*k*nu + 14816*i^2*k*t +
      122012*i^2*k + 368*i^2*mu*nu + 14272*i^2*mu + 1380*i^2*nu + 9756*i^2*t + 54513*i^2 + 1792*i*k^5 + 640*i*k^4*mu +
      448*i*k^4*t + 18640*i*k^4 + 5888*i*k^3*mu + 320*i*k^3*nu + 4000*i*k^3*t + 76008*i*k^3 + 192*i*k^2*mu*nu +
      19776*i*k^2*mu + 2096*i*k^2*nu + 13120*i*k^2*t + 150928*i*k^2 + 736*i*k*mu*nu + 28544*i*k*mu + 4056*i*k*nu +
      18312*i*k*t + 144666*i*k + 624*i*mu*nu + 14784*i*mu + 2340*i*nu + 9036*i*t + 52929*i + 320*k^6 + 128*k^5*mu +
      64*k^5*t + 4048*k^5 + 1472*k^4*mu + 64*k^4*nu + 736*k^4*t + 21016*k^4 + 64*k^3*mu*nu + 6592*k^3*mu + 640*k^3*nu
      + 3408*k^3*t + 57044*k^3 + 368*k^2*mu*nu + 14272*k^2*mu + 2064*k^2*nu + 7656*k^2*t + 84798*k^2 + 624*k*mu*nu +
      14784*k*mu + 2592*k*nu + 8136*k*t + 64854*k + 288*mu*nu + 5760*mu + 1080*nu + 3240*t + 19710) / (12*(i + k +
      2)*(i + k + 3)*(2*i + 2*k + 3)*(2*i + 2*k + 5)) := by
  simp only [tLam, tP]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * (3/2) - 1 = 2*i + 2*k + 5 by ring]
  try rw [show 2 * (1/2 + k + 1 + i) + 2 * (3/2) - 3 = 2*i + 2*k + 3 by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem lamL_TG {m c n2 N2 M2 : ℝ} (hm : 1/2 ≤ m) (hc : m + 1 ≤ c) (hN : (c + (3/2))^2 ≤ N2) (hnn : N2 ≤ n2) (hM : (m + (3/2))^2 ≤ M2) :
    tLam (3/2) n2 (m^2) N2 M2 c ≤ 4 * (n2 - N2) * c + 4 * c^2 + 1 * c := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ m = 1/2 + k := ⟨m - 1/2, by linarith, by ring⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1/2 + k + 1 + i := ⟨c - (1/2 + k) - 1, by linarith, by ring⟩
  obtain ⟨nu, hnu, rfl⟩ : ∃ nu : ℝ, 0 ≤ nu ∧ N2 = ((1/2 + k + 1 + i) + (3/2))^2 + nu := ⟨N2 - ((1/2 + k + 1 + i) +
      (3/2))^2, by linarith, by ring⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ n2 = ((1/2 + k + 1 + i) + (3/2))^2 + nu + t := ⟨n2 - (((1/2 + k + 1 + i) +
      (3/2))^2 + nu), by linarith, by ring⟩
  obtain ⟨mu, hmu, rfl⟩ : ∃ mu : ℝ, 0 ≤ mu ∧ M2 = (1/2 + k + (3/2))^2 + mu := ⟨M2 - (1/2 + k + (3/2))^2, by linarith, by ring⟩
  rw [← sub_nonneg]
  rw [lamL_TG_id hk hi hnu ht hmu]
  positivity

end VolumeGap

/-
"A Uniform Volume Gap at Equal Weights", Section 9.1: the real inequalities behind the two comparisons, and
the facts at a lower input that they use.
-/
import UniformGap.Scales
import UniformGap.Diagonal

namespace UniformGap

open VolumeGap Finset

/-- The first comparison, abstractly: `b ≤ 5x`, `x²/ρ ≤ 8 R` and `W ≥ v B`. -/
lemma main_first_test {B K x b ρ W R v G C : ℝ} (hB : 0 < B) (hρ : 0 < ρ) (hb0 : 0 ≤ b)
    (hb : b ≤ 5 * x) (hx : x ^ 2 ≤ R * ρ) (hW : v * B ≤ W) (hC : 0 ≤ C) (hG : 0 ≤ G) (hK : 0 ≤ K)
    (h : 25 * R ≤ C * G * K * v) :
    B ^ 2 * b ^ 2 / ρ ≤ C * (B * K * G) * W := by
  rw [div_le_iff₀ hρ]
  have h1 : b ^ 2 ≤ 25 * (R * ρ) := by nlinarith
  calc B ^ 2 * b ^ 2 ≤ B ^ 2 * (25 * (R * ρ)) := by gcongr
    _ = B ^ 2 * ρ * (25 * R) := by ring
    _ ≤ B ^ 2 * ρ * (C * G * K * v) := by gcongr
    _ = C * (B * K * G) * (v * B) * ρ := by ring
    _ ≤ C * (B * K * G) * W * ρ := by gcongr

/-- The second comparison, abstractly. -/
lemma main_second_test {B K b W N T G G' C : ℝ} (hK : 0 < K) (hW : 0 < W)
    (h1 : b ^ 2 * N / (K ^ 2 * W) ≤ T) (h : T ≤ C * G * G') :
    B ^ 2 * b ^ 2 * N ≤ C * (B * K * G) * (B * K * G') * W := by
  rw [div_le_iff₀ (by positivity)] at h1
  calc B ^ 2 * b ^ 2 * N = B ^ 2 * (b ^ 2 * N) := by ring
    _ ≤ B ^ 2 * (T * (K ^ 2 * W)) := by gcongr
    _ ≤ B ^ 2 * (C * G * G' * (K ^ 2 * W)) := by gcongr
    _ = _ := by ring

/-- `x² ≤ R ρ` in the middle range. -/
lemma main_sq_le_rho {x w h ρ : ℝ} (hx : 2 ≤ x) (hh : 1 ≤ h) (hw : 1 ≤ w) (hwx : x - h + 1 ≤ w)
    (hρ : 1 / 2 * (x + h) * √(min x (min w h)) ≤ ρ) :
    (x ≤ 2 * h → x ^ 2 ≤ 8 * h * ρ) ∧ (2 * h < x → x ^ 2 ≤ 2 * x / √h * ρ) := by
  have h1 : 1 ≤ √(min x (min w h)) :=
    Real.one_le_sqrt.2 (le_min (by linarith) (le_min hw hh))
  constructor
  · intro hxh
    have : 1 / 2 * x ≤ ρ := by nlinarith
    nlinarith
  · intro hxh
    have e : min x (min w h) = h := by
      rw [min_eq_right (by linarith : h ≤ w), min_eq_right (by linarith)]
    rw [e] at hρ h1
    have h2 : 1 / 2 * x * √h ≤ ρ := le_trans (by gcongr; linarith) hρ
    have h3 : 0 < √h := by linarith
    calc x ^ 2 = 2 * x / √h * (1 / 2 * x * √h) := by field_simp
      _ ≤ _ := by gcongr

/-- `1 + (h/K) χ + min(A, Q)/B ≤ 4 L √h`. -/
lemma main_loss_le {A h K B Q χ : ℝ} (hA : 0 < A) (hh : 1 ≤ h) (hKA : A ≤ K) (hB : 0 < B)
    (hAB : A ≤ 2 * B) (hχ : χ ≤ A ^ (1 / 3 : ℝ)) :
    1 + h / K * χ + min A Q / B ≤ 4 * (max (h / A) (1 / √h) * √h) := by
  obtain ⟨t, ht⟩ : ∃ t, t = A ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ Real.rpow_pos_of_pos hA _
  have ht3 : t ^ 3 = A := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hA.le]; norm_num
  obtain ⟨s, hs⟩ : ∃ s, s = √h := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := hs ▸ Real.one_le_sqrt.2 hh
  have hs2 : s ^ 2 = h := by rw [hs, Real.sq_sqrt (by linarith)]
  rw [← ht] at hχ
  rw [← hs]
  have h1 : min A Q / B ≤ 2 := by
    rw [div_le_iff₀ hB]; exact (min_le_left _ _).trans hAB
  have hK : 0 < K := by linarith
  have h2 : h / K * χ ≤ (s / t) ^ 2 := by
    calc h / K * χ ≤ h / K * t := by gcongr
      _ ≤ h / A * t := by gcongr
      _ = _ := by rw [← hs2, ← ht3]; field_simp
  have h3 : 1 ≤ max (h / A) (1 / s) * s := by
    calc 1 = 1 / s * s := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  have h4 : (s / t) ^ 3 ≤ max (h / A) (1 / s) * s := by
    calc (s / t) ^ 3 = h / A * s := by rw [← hs2, ← ht3]; field_simp
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have h5 : 0 ≤ s / t := by positivity
  have h6 : (s / t) ^ 2 ≤ max (h / A) (1 / s) * s := by
    rcases le_total (s / t) 1 with h | h
    · exact (pow_le_one₀ h5 h).trans h3
    · exact (pow_le_pow_right₀ h (by norm_num)).trans h4
  linarith

variable {c : Spins}

/-- What a lower input satisfies. -/
lemma main_low_facts (hc : c.Pairing) {i : ℤ × ℤ} (hi : i ∈ c.low) :
    i ∈ c.sites ∧ 2 ≤ ex i ∧ ex i ≤ c.A ∧ 1 ≤ ew i ∧ ex i - c.h + 1 ≤ ew i ∧
      ex i ^ 2 ≤ 2 * ex i * c.rho i ∧ 0 < c.rho i ∧ 0 ≤ c.X₂ i := by
  obtain ⟨hi, hz, hd⟩ := Finset.mem_filter.1 hi
  have hs : i ∈ c.sites := (Finset.mem_filter.1 hi).1
  have h := site_facts hc hs
  obtain ⟨-, hm, hn, -, -, hJ, -⟩ := pairing_basic hc
  have h1 := h.one_le_el
  have h2 := h.n_le
  have hx : 2 ≤ ex i := by unfold ex; linarith
  have hw : 1 ≤ ew i := by unfold ew; linarith
  have hh : 1 ≤ c.h := by unfold Spins.h; linarith
  have hwx : ex i - c.h + 1 ≤ ew i := by
    unfold ex ew Spins.h; unfold ed at hd; linarith
  have hρ := rho_lower c hc.S_pos hs
  have h3 : 1 ≤ √(min (ex i) (min (ew i) c.h)) :=
    Real.one_le_sqrt.2 (le_min (by linarith) (le_min hw hh))
  have h4 : 1 / 2 * ex i ≤ c.rho i := by nlinarith
  refine ⟨hs, hx, ?_, hw, hwx, by nlinarith, by linarith, ?_⟩
  · unfold ex Spins.A; unfold ez at hz; linarith
  · obtain ⟨hP1, -⟩ := P_spec hc
    have ht : 1 < ez i := by unfold ez; linarith
    have e := tangent_identity (U := c.P) ht
    have e' : profile c.P (ez i) - 4 * (c.P - ez i) =
        (c.P - ez i) ^ 2 * ((c.P / ez i) ^ 2 + 2 * (c.P / ez i) + 3) / ez i +
          c.P ^ 2 * (c.P ^ 2 - ez i ^ 2) / (ez i ^ 3 * (ez i ^ 2 - 1)) := by
      rw [← e]
      have a1 : ez i ≠ 0 := by linarith
      have a2 : ez i ^ 2 - 1 ≠ 0 := by nlinarith
      unfold profile
      field_simp
      ring
    unfold Spins.X₂ Spins.del
    rw [X_eq_profile hc hs, e']
    have a1 : 0 < ez i ^ 2 - 1 := by nlinarith
    have a2 : 0 ≤ c.P ^ 2 - ez i ^ 2 := by nlinarith
    positivity

/-- The size of `B₊`. -/
lemma main_BP_lower (hc : c.Pairing) : 1 ≤ c.A ∧ 1 ≤ c.h ∧ 0 < c.K ∧ c.A ≤ c.K ∧ c.h ≤ c.K ∧
    c.B * c.K * (1 / 192) ≤ c.BP ∧ (c.h ≤ c.A / 2 → c.BP = c.B * c.K * (√c.h / 192)) := by
  obtain ⟨hB, hm, hn, -, -, hJ, -⟩ := pairing_basic hc
  obtain ⟨hK, -⟩ := scales hc
  have hP := (P_spec hc).1
  have hQ := (Q_spec hc).1
  have hA : 1 ≤ c.A := by unfold Spins.A; linarith
  have hh : 1 ≤ c.h := by unfold Spins.h; linarith
  refine ⟨hA, hh, by linarith, by linarith, by linarith, ?_, fun h => ?_⟩
  · have h1 : 1 ≤ √(min c.A (min c.h (max 1 (max (c.n + 1 / 2) (c.A - c.h))))) :=
      Real.one_le_sqrt.2 (le_min hA (le_min hh (le_max_left _ _)))
    have : 0 ≤ c.B * c.K / 192 := by
      have : 0 ≤ c.K := by linarith
      positivity
    unfold Spins.BP
    nlinarith
  · have e : min c.A (min c.h (max 1 (max (c.n + 1 / 2) (c.A - c.h)))) = c.h := by
      rw [min_eq_left (a := c.h)]
      · exact min_eq_right (by linarith)
      · exact le_max_of_le_right (le_max_of_le_right (by linarith))
    unfold Spins.BP
    rw [e]; ring

end UniformGap

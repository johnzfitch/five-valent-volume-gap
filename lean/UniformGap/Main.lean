/-
"A Uniform Volume Gap at Equal Weights", Section 9 and Theorem 1.1 (one bound for all five spins).
-/
import UniformGap.Reduction
import UniformGap.Join
import UniformGap.Upper
import UniformGap.Middle
import UniformGap.Outer
import UniformGap.MainLow

namespace UniformGap

open VolumeGap Finset

/-! ### FROZEN statements -/

/-- **Section 9.1**: the test (20) holds with `C = 5 · 10²²` for every pairing. -/
theorem lower_test {c : Spins} (hc : c.Pairing) : c.LowerTest (5 * 10 ^ 22) := by
  obtain ⟨hA, hh, hK, hAK, hhK, hBP, hBP'⟩ := main_BP_lower hc
  obtain ⟨hB, hm, hn, -, -, hJ, -, hm8, -⟩ := pairing_basic hc
  obtain ⟨-, -, -, -, -, -, hPB, -, hM, hM'⟩ := scales hc
  have hχ := (chi_bounds hc).1
  have hB0 : 0 < c.B := by linarith
  rcases le_or_gt |c.Q - c.h| c.A with hmid | hout
  · obtain ⟨α, β, b, hs, h1, h2, h3⟩ := middle hc hmid
    rcases le_or_gt (c.A / 100) c.h with h | h
    · refine corner hc h ?_ (h3 h)
      linarith [(abs_le.1 hmid).2]
    have hAB : c.A ≤ 2 * c.B := by
      have e : c.H = c.h + 1 / 2 := by unfold Spins.H Spins.h; ring
      have e' : c.A = c.P + 1 / 2 := rfl
      linarith
    have hsh : 1 ≤ √c.h := Real.one_le_sqrt.2 hh
    obtain ⟨L, hL⟩ : ∃ L, L = max (c.h / c.A) (1 / √c.h) := ⟨_, rfl⟩
    have hL1 : c.h / c.A ≤ L := hL ▸ le_max_left _ _
    have hL2 : 1 / √c.h ≤ L := hL ▸ le_max_right _ _
    have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL2
    refine ⟨α, β, b, c.B * c.K * (L / 10 ^ 9), hs, by positivity, fun i hi => ?_⟩
    obtain ⟨g1, g2, g3, g4⟩ := h1 i hi
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := main_low_facts hc hi
    have hb0 : 0 ≤ b i := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans g1.1
    have hW : 6 / 10 ^ 7 * c.B ≤ c.W α β i := by linarith
    have hW0 : 0 < c.W α β i := lt_of_lt_of_le (by positivity) hW
    have hbx : b i ≤ 5 * ex i := g2.trans (by gcongr; exact min_le_left _ _)
    refine ⟨g1, hW0, ?_, ?_, ?_⟩
    · refine le_trans (le_of_eq ?_) (h2 h.le i hi)
      rw [hL]; ring
    · obtain ⟨r1, r2⟩ := main_sq_le_rho f2 hh f4 f5 (rho_lower c hc.S_pos f1)
      have hR : ex i ^ 2 ≤ 8 * (c.K * L) * c.rho i := by
        rcases le_or_gt (ex i) (2 * c.h) with hx | hx
        · refine (r1 hx).trans ?_
          have : c.h ≤ c.K * L := by
            calc c.h = c.A * (c.h / c.A) := by field_simp
              _ ≤ _ := by gcongr
          gcongr
        · refine (r2 hx).trans ?_
          have : ex i / √c.h ≤ c.K * L := by
            calc ex i / √c.h = ex i * (1 / √c.h) := by ring
              _ ≤ _ := by gcongr; linarith
          have e : 2 * ex i / √c.h = 2 * (ex i / √c.h) := by ring
          rw [e]
          gcongr ?_ * _
          have : 0 ≤ c.K * L := by positivity
          linarith
      refine main_first_test hB0 f7 hb0 hbx hR hW (by norm_num) (by positivity) hK.le ?_
      have : 0 ≤ c.K * L := by positivity
      nlinarith
    · rw [hBP' (by linarith)]
      refine main_second_test hK hW0 g4 ?_
      have := main_loss_le (Q := c.Q) (by linarith) hh hAK hB0 hAB
        (show c.chi ≤ c.A ^ (1 / 3 : ℝ) from min_le_left _ _)
      rw [← hL] at this
      have h0 : 0 ≤ L * √c.h := by positivity
      nlinarith
  · obtain ⟨α, β, b, hs, h1, h2, h3⟩ := outer hc hout
    have hW : ∀ i ∈ c.low, 1 / 4096 * c.B ≤ c.W α β i := fun i hi => by
      linarith [(h1 i hi).2.2.1, (main_low_facts hc hi).2.2.2.2.2.2.2]
    have hb0 : ∀ i ∈ c.low, 0 ≤ b i := fun i hi =>
      (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans (h1 i hi).1.1
    have first : ∀ i ∈ c.low, ∀ G, 1 / 10 ^ 10 ≤ G →
        c.B ^ 2 * b i ^ 2 / c.rho i ≤ 5 * 10 ^ 22 * (c.B * c.K * G) * c.W α β i := fun i hi G hG => by
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := main_low_facts hc hi
      refine main_first_test hB0 f7 (hb0 i hi) (by linarith [(h1 i hi).2.1])
        (R := 2 * c.K) (f6.trans (by gcongr; linarith)) (hW i hi) (by norm_num) (by linarith) hK.le ?_
      nlinarith [mul_le_mul_of_nonneg_left hG hK.le]
    rcases lt_or_ge c.h (c.A / 2) with h | h
    · refine ⟨α, β, b, c.B * c.K * (1 / 10 ^ 10), hs, by positivity, fun i hi => ?_⟩
      obtain ⟨g1, g2, g3, g4, g5, -⟩ := h1 i hi
      have hW0 : 0 < c.W α β i := lt_of_lt_of_le (by positivity) (hW i hi)
      refine ⟨g1, hW0, by linarith, first i hi _ le_rfl, ?_⟩
      rw [hBP' h.le]
      refine main_second_test hK hW0 (g5 h) ?_
      nlinarith [Real.sqrt_nonneg c.h]
    · rcases le_or_gt c.Q (12 * (c.A + c.h)) with hQ | hQ
      · exact corner hc (by linarith) hQ (h2 h hQ)
      refine ⟨α, β, b, c.B * c.K * ((1 + c.chi) / 10 ^ 10), hs, by positivity, fun i hi => ?_⟩
      obtain ⟨g1, g2, g3, g4, -, g6⟩ := h1 i hi
      have hW0 : 0 < c.W α β i := lt_of_lt_of_le (by positivity) (hW i hi)
      refine ⟨g1, hW0, le_trans (le_of_eq (by ring)) (h3 h hQ i hi), first i hi _ (by linarith), ?_⟩
      refine (main_second_test (B := c.B) (G := (1 + c.chi) / 10 ^ 10) (G' := 1 / 192)
        (C := 5 * 10 ^ 22) hK hW0 (g6 h) (by linarith)).trans ?_
      gcongr

/-- **Theorem 1.1**, for the matrix: at equal weights every nonzero eigenvalue of `8T` has modulus at
least `10⁻¹²`, for all positive spins. -/
theorem uniform_gap_matrix {S a₂ a₃ a₄ a₅ : ℕ} (hS : 1 ≤ S) (h₂ : 1 ≤ a₂) (h₃ : 1 ≤ a₃)
    (h₄ : 1 ≤ a₄) (h₅ : 1 ≤ a₅) : GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) (1 / 10 ^ 12) := by
  have hs : √(5 * 10 ^ 22) ≤ 2237 * 10 ^ 8 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs0 := Real.sqrt_nonneg (5 * 10 ^ 22)
  have h1 : GapAtLeast (gridMatrix 1 1 S a₂ a₃ a₄ a₅) (1 / (50 * 192 + 8 * √(5 * 10 ^ 22))) := by
    refine reduction ?_ (fun c hc => ?_) hS h₂ h₃ h₄ h₅
    · have : (10 : ℝ) ^ 10 ≤ √(5 * 10 ^ 22) := Real.le_sqrt_of_sq_le (by norm_num)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · obtain ⟨-, -, hK, -, -, hBP, -⟩ := main_BP_lower hc
      have hB : 0 < c.B := by linarith [(pairing_basic hc).1]
      have hBK : 0 < c.B * c.K := mul_pos hB hK
      have hBP0 : 0 < c.BP := by linarith
      have hτ : |c.tauInf| ≤ 2 := by
        unfold Spins.tauInf Spins.tau Spins.bendR
        split_ifs
        · rcases lt_trichotomy c.Del 0 with h | h | h
          · simp only [sign_neg h]; norm_num [abs_le]
          · simp only [h, sign_zero]; norm_num [abs_le]
          · simp only [sign_pos h]; norm_num [abs_le]
        · norm_num [abs_le]
        · norm_num [abs_le]
      have := join hc (C := 5 * 10 ^ 22) (by norm_num) (upper_signs hc) hτ
        (fun q hq => upper_coeff hc hq) hBP0 (fun p hp hz => upper_infimum hc hp hz) (lower_test hc)
      intro μ hμ h0
      refine le_trans ?_ (this μ hμ h0)
      have h2 : c.B * c.K / c.BP ≤ 192 := by rw [div_le_iff₀ hBP0]; linarith
      have h3 : 0 < c.B * c.K / c.BP := by positivity
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have e : gridMatrix 2 2 S a₂ a₃ a₄ a₅ = (2 : ℝ) • gridMatrix 1 1 S a₂ a₃ a₄ a₅ := by
    ext p q
    simp only [gridMatrix, gridEntry, linkKernel, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> norm_num
  rw [e]
  intro μ hμ h0
  refine le_trans ?_ (h1.smul 2 μ hμ h0)
  rw [abs_two, mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- **Theorem 1.1 (one bound for all five spins)**, for the operator: every nonzero eigenvalue of
`8T = 8 (J₁·(J₂×J₃) + J₁·(J₄×J₅))` on the invariant space has modulus at least `10⁻¹²`. -/
theorem uniform_gap (a : Fin 5 → ℕ) (ha : ∀ i, 1 ≤ a i) {μ : ℂ} (hμ : μ ≠ 0)
    (h : IsInvEigenvalue a ((8 : ℂ) • (tripleProduct a 0 1 2 + tripleProduct a 0 3 4)) μ) :
    1 / 10 ^ 12 ≤ ‖μ‖ := by
  have e : (8 : ℂ) • (tripleProduct a 0 1 2 + tripleProduct a 0 3 4) =
      Complex.I • normalForm 2 2 a := by
    unfold normalForm
    rw [← smul_add, smul_smul, smul_smul]
    congr 1
    push_cast
    linear_combination (8 : ℂ) * Complex.I_mul_I
  rw [e] at h
  obtain ⟨r, rfl, hr⟩ := (isInvEigenvalue_iff_grid 2 2 a μ).1 h
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact uniform_gap_matrix (ha 0) (ha 1) (ha 2) (ha 3) (ha 4) r hr fun h0 => hμ (by simp [h0])

end UniformGap

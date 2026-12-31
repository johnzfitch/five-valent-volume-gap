/-
"A Uniform Volume Gap at Equal Weights", Section 5, Proposition 5.1 (the source estimate above the cut).
-/
import UniformGap.Diagonal
import UniformGap.Scales
import UniformGap.UpperCases

namespace UniformGap

open VolumeGap Finset

variable (c : Spins)

/-! ### FROZEN statements -/

variable {c}

/-- The exterior sign. -/
theorem upper_signs (hc : c.Pairing) : c.SrcSigns c.alphaP c.betaP := by
  intro hodd
  have hsh : c.shift = 0 := by
    apply shift_eq_zero
    rintro ⟨hab, -⟩
    have h1 := hc.half_odd hodd
    have h2 := hc.mod₁
    have h3 := hc.mod₂
    have h4 : (c.a₂ : ℝ) + c.a₃ = c.a₄ + c.a₅ := by
      unfold Spins.a Spins.b at hab; linarith
    have h5 : c.a₂ + c.a₃ = c.a₄ + c.a₅ := by exact_mod_cast h4
    omega
  refine ⟨?_, fun u _ => add_nonneg (le_max_left _ _) (shift_nonneg hc)⟩
  unfold Spins.betaP Spins.beta₀ Spins.H
  rw [hsh]; ring

/-- **Proposition 5.1**, the coefficients. -/
theorem upper_coeff (hc : c.Pairing) {q : ℤ × ℤ} (hq : q ∈ c.tgt) :
    |c.alphaP (eu q) - c.tauInf * c.fU (eu q)| + |c.betaP (ed q)| ≤ 6 * c.K := by
  have hs : q ∈ c.sites := (Finset.mem_filter.1 hq).1
  have h := site_facts hc hs
  obtain ⟨-, -, -, -, hf1, hf2⟩ := diag_bounds c hc.S_pos hs
  obtain ⟨hB, hm1, hn1, ha5, -, hJ, haB, -⟩ := pairing_basic hc
  obtain ⟨-, hP2, -⟩ := scales hc
  have hH : c.H = c.J + 1 := rfl
  have hSg : c.Sig = c.P + c.Q := rfl
  have hD' : c.D₀ = c.H + c.Q - c.P := rfl
  have hP1 := (P_spec hc).1
  have hQ1 := (Q_spec hc).1
  have hu : 0 ≤ eu q + 1 := by linarith [h.J_le]
  obtain ⟨n1, n2⟩ := bend_near c
  have hR0 : 0 ≤ 1 - c.bendR ∧ 1 - c.bendR ≤ 17 / 16 := by
    rcases bendR_cases' c with r | r | r <;> rw [r] <;> norm_num
  have hτ : 0 ≤ c.tauInf ∧ c.tauInf ≤ 17 / 16 := by
    unfold Spins.tauInf
    split_ifs
    · exact hR0
    · rcases lt_or_ge c.D₀ 0 with g | g
      · rw [tau_neg g]; norm_num
      · rw [tau_nonneg g]; norm_num
  have hL : |c.bentLine (eu q + 1) - c.tauInf * (eu q + 1)| ≤ 5 / 2 * (c.H + c.P + c.Q) := by
    by_cases hb : c.P + 2 * c.H < c.Q
    · have hτ' : c.tauInf = 1 - c.bendR := by
        unfold Spins.tauInf; split_ifs <;> rfl
      have h15 : c.tau = 15 / 16 := tau_nonneg (by linarith)
      rw [hτ']
      rcases le_total (eu q + 1) c.bend with g | g
      · have e : c.line (eu q + 1) =
            15 / 16 * (eu q + 1) + c.H - 31 / 16 * c.P + 1 / 16 * c.Q := by
          unfold Spins.line; rw [h15]; ring
        rw [bentLine_of_le g, e]
        exact UpperReal.coeff_first (bendR_cases' c) hSg n2 hu g hP1 hQ1 (by linarith)
      · have e : c.line c.bend + (1 - c.bendR) * (eu q + 1 - c.bend) - (1 - c.bendR) * (eu q + 1) =
            c.H - 2 * c.P + (c.Sig / 16 + (c.bendR - 1 / 16) * c.bend) := by
          unfold Spins.line; rw [h15, hSg]; ring
        rw [bentLine_of_ge hb g, e]
        exact UpperReal.coeff_last (bendR_cases' c) hSg rfl n1 n2 hP1 hQ1 (by linarith)
    · have hτ' : c.tauInf = c.tau := by unfold Spins.tauInf; split_ifs <;> first | rfl | contradiction
      have e : c.line (eu q + 1) - c.tau * (eu q + 1) =
          c.H - (1 + c.tau) * c.P + (1 - c.tau) * c.Q := by unfold Spins.line; ring
      rw [bentLine_of_not hb, hτ', e]
      rcases lt_or_ge c.D₀ 0 with g | g
      · rw [tau_neg g]; exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [tau_nonneg g]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsh : c.shift ≤ 4 / 3 * c.Q := by
    by_cases g : c.ShiftCond
    · rw [shift_eq g, div_le_iff₀ (by linarith)]
      have a1 : c.P * c.P ≤ c.Q * c.Q :=
        mul_self_le_mul_self (by linarith) (by linarith [g.2.1])
      nlinarith
    · rw [shift_eq_zero g]; linarith
  have key := UpperReal.coeff_sum (L := c.bentLine (eu q + 1)) (β := c.H - ed q) (f := c.fU (eu q)) hH hL
    hτ.1 hτ.2 hu (by linarith) (by linarith) (by linarith) (by linarith [h.ed_le])
    (by linarith [h.neg_ed_le]) (shift_nonneg hc) hsh (by linarith)
  exact key

/-- **Proposition 5.1**, the weight, equation (25). -/
theorem upper_weight (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.src) (hz : c.P ≤ ez p) :
    c.B / 256 ≤ c.WP p ∧
      c.B * c.K / 192 * √(min (ex p) (min (ew p) c.h)) ≤ c.rho p * c.WP p := by
  obtain ⟨h1, h2⟩ := upper_core hc hp hz
  refine ⟨h1, ?_⟩
  have h0 : 0 ≤ c.WP p := le_trans (by linarith [(pairing_basic hc).1]) h1
  calc c.B * c.K / 192 * √(min (ex p) (min (ew p) c.h))
      ≤ (ez p + ew p) * c.WP p * √(min (ex p) (min (ew p) c.h)) :=
        mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
    _ = (ez p + ew p) * √(min (ex p) (min (ew p) c.h)) * c.WP p := by ring
    _ ≤ c.rho p * c.WP p := mul_le_mul_of_nonneg_right (rho_ge hc hp hz) h0

/-- **Proposition 5.1**, the infimum, equation (26). -/
theorem upper_infimum (hc : c.Pairing) {p : ℤ × ℤ} (hp : p ∈ c.src) (hz : c.P ≤ ez p) :
    c.BP ≤ c.rho p * c.WP p := by
  refine le_trans ?_ (upper_weight hc hp hz).2
  have h := site_facts hc (src_facts hp).1
  obtain ⟨hB, -, hn, -, -, hJ, -⟩ := pairing_basic hc
  have hK : 0 ≤ c.K := by
    have hH : c.H = c.J + 1 := rfl
    have hK : c.K = c.H + c.P + c.Q := rfl
    linarith [(P_spec hc).1, (Q_spec hc).1]
  have hx : c.A ≤ ex p := by
    unfold Spins.A ex; unfold ez at hz; linarith
  have hw : max 1 (max (c.n + 1 / 2) (c.A - c.h)) ≤ ew p := by
    have h1 := h.n_le
    have h2 := h.ed_le
    refine max_le ?_ (max_le ?_ ?_)
    · unfold ew; linarith
    · unfold ew; linarith
    · unfold ed at h2; unfold ex at hx; unfold ew Spins.h; linarith
  unfold Spins.BP
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  exact le_min ((min_le_left _ _).trans hx)
    (le_min (((min_le_right _ _).trans (min_le_right _ _)).trans hw)
      ((min_le_right _ _).trans (min_le_left _ _)))

end UniformGap

/-
"A Uniform Volume Gap at Equal Weights", Section 8: all estimates at one lower site of the outer range.
-/
import UniformGap.OuterMult
import UniformGap.OuterNbrSite
import UniformGap.OuterRatio

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-- `y = A^{1/3}`. -/
lemma cube_root (hc : c.Pairing) : 1 ≤ c.A ^ (1 / 3 : ℝ) ∧ (c.A ^ (1 / 3 : ℝ)) ^ 3 = c.A := by
  have hA : 1 ≤ c.A := by
    have h1 : c.A = c.P + 1 / 2 := rfl
    have := (P_spec hc).1
    linarith
  refine ⟨Real.one_le_rpow hA (by norm_num), ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  norm_num

/-- The estimates of Proposition 8.1 at one lower site, for a rounded stopping point `L`. -/
theorem out_site_all (hc : c.Pairing) (hout : c.A < |c.Q - c.h|) {T S : ℝ} {L : ℤ} (hT0 : 0 < T) (hTP : T ≤ c.P)
    (hPS : c.P ≤ S) (hTS : T * S = c.P ^ 2) (hQ : c.Q ^ 2 = (c.h + oSig c * T) * (c.h + oSig c * S))
    (hS : oSig c = -1 → S < c.h) (hL0 : (0 : ℝ) ≤ L) (hLA : (L : ℝ) ≤ c.P + 1 / 2)
    (hsm : T ≤ c.P / 100 → 101 / 100 * T - 1 / 2 ≤ L ∧ (L : ℝ) ≤ 101 / 100 * T + 1 / 2)
    (hbig : c.P / 100 < T → T - 1 / 2 ≤ L ∧ (L : ℝ) ≤ T + 1 / 2) {i : ℤ × ℤ} (hi : i ∈ c.low) :
    CoeffBound (oAlpha c L) (oBeta c L) i (oB c L i) ∧ oB c L i ≤ 3 * ex i ∧
      c.M / 8192 + c.X₂ i / 64 ≤ c.W (oAlpha c L) (oBeta c L) i ∧
      c.B * c.K / 10 ^ 10 ≤ c.rho i * c.W (oAlpha c L) (oBeta c L) i ∧
      oB c L i ^ 2 * c.N i / (c.K ^ 2 * c.W (oAlpha c L) (oBeta c L) i) ≤
        10 ^ 10 * (if c.h < c.A / 2 then √c.h else 1 + c.chi) ∧
      0 ≤ c.X₂ i ∧ (ex i < c.A / 2 → c.A ^ 4 ≤ 2 * ex i ^ 3 * c.X i ∧ c.X i ≤ 4 * c.X₂ i) ∧
      (c.A / 2 ≤ c.h → 12 * (c.A + c.h) < c.Q →
        c.B * c.K / 10 ^ 10 * (1 + c.chi) ≤ c.rho i * c.W (oAlpha c L) (oBeta c L) i) := by
  classical
  obtain ⟨p, q, c₁, e₂, et, fz, b, R, H⟩ := outSite hc hout hi
  have C := outScales hc hi
  obtain ⟨hy1, hy⟩ := cube_root hc
  have G : OutStop c.h c.Q (oSig c) c.P (oT c i) T S L (c.P ^ 2 / oT c i - oT c i)
      (oSig c * (c.Q ^ 2 / (c.h + oSig c * oT c i) - (c.h + oSig c * oT c i))) :=
    ⟨hT0, hTP, hPS, hTS, hQ, hS, hL0, hLA, hsm, hbig, rfl, rfl⟩
  -- `t` and `L` differ by at least `1/2`
  have hLt : oT c i ≤ L - 1 / 2 ∨ (L : ℝ) + 1 / 2 ≤ oT c i := by
    obtain ⟨n, hn⟩ := oT_half hc hi
    rw [hn]
    rcases lt_or_ge n L with h | h
    · left; have : (n : ℝ) + 1 ≤ L := by exact_mod_cast h
      linarith
    · right; have : (L : ℝ) ≤ n := by exact_mod_cast h
      linarith
  have hco := out_coeff hL0 H.t1 H.v1 hLt
  have hw := out_weight (c := c) (L : ℝ) i
  have W : OutW (oSig c) c.h c.M (oT c i) (oV c i) (ex i) T L (c.P ^ 2 / oT c i - oT c i)
      (oSig c * (c.Q ^ 2 / (c.h + oSig c * oT c i) - (c.h + oSig c * oT c i))) b (c.X i) (oSig c * c.Y i)
      (c.DD i) (c.X₂ i) R (oB c L i) (c.W (oAlpha c L) (oBeta c L) i) := by
    have ht := H.t1
    rcases hLt with h | h
    · have hL1 : (0 : ℝ) < L := by linarith
      rw [oF_inside (by linarith) (by linarith), oF_inside (by linarith) (by linarith)] at hw
      unfold oB; rw [ite_eq_left (by linarith)]
      exact H.weight_below G (κ := 1 / (2 * L)) (u := 2 * (1 / (2 * L)) * oT c i) ⟨h, by field_simp, rfl⟩ hw
    · rw [oF_beyond hL0 (by linarith), oF_beyond hL0 (by linarith)] at hw
      unfold oB; rw [ite_eq_right (by linarith)]
      exact H.weight_above G h (by rw [hw]; ring)
  have hρ : ∀ τ, τ ≤ ex i → τ ≤ ew i → τ ≤ c.h → 1 / 2 * (ex i + c.h) * √τ ≤ c.rho i :=
    fun τ h1 h2 h3 => low_rho_ge hc hi h1 h2 h3
  refine ⟨hco, W.b3, W.w1, ?_, ?_, H.X₂0, fun hx => ⟨(H.X_small hx).1, (H.X_small hx).2.2⟩, ?_⟩
  · have h1 := H.inf_all G W C (rh := c.rho i)
      (by have := hρ 1 (by linarith [H.x2]) (by linarith [H.w2]) H.h1; rwa [Real.sqrt_one, mul_one] at this)
    rw [div_le_iff₀ (by positivity)]; linarith
  · refine H.ratio G W C hy1 hy le_rfl (out_N_le hc hout hi) ?_
    by_cases hsc : c.ShiftCond
    · right
      have hs : oSig c = 1 := by
        rcases oSig_cases c with h | h
        · exact h.1
        · have h1 := hsc.2.1
          have h2 : c.H = c.h + 1 / 2 := by unfold Spins.H Spins.h; ring
          linarith [H.h1, H.P1']
      rw [hs, one_mul, one_mul] at hQ
      obtain ⟨h1, h2⟩ := out_shift hc hsc hT0 (hTP.trans hPS) hTS hQ
      exact ⟨by unfold Spins.shift; rw [ite_eq_left hsc], hs, h2, h1, hsc.2.2⟩
    · left; unfold Spins.shift; rw [ite_eq_right hsc]
  · intro h1 h2
    have hs : oSig c = 1 := by
      rcases oSig_cases c with h | h
      · exact h.1
      · linarith [H.xA, H.x2]
    have h3 := H.inf_chi G W C hs h2 h1 hy1 hy hρ
    have h4 : c.chi ≤ c.A ^ (1 / 3 : ℝ) := min_le_left _ _
    have hB := C.B4; have hK := C.hK
    have h5 : c.B * c.K * (1 + c.chi) ≤ c.B * c.K * (2 * c.A ^ (1 / 3 : ℝ)) := by
      have : 0 ≤ c.K := by linarith [H.xA, H.x2, H.h1, H.Q1]
      gcongr; linarith
    calc c.B * c.K / 10 ^ 10 * (1 + c.chi) = c.B * c.K * (1 + c.chi) / 10 ^ 10 := by ring
      _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; linarith

end UniformGap

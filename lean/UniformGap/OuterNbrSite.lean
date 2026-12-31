/-
"A Uniform Volume Gap at Equal Weights", Section 8.3 and 8.5: the neighbour cost `N_i` at a lower site in the outer range, with the
simultaneous addition.
-/
import UniformGap.OuterLattice
import UniformGap.OuterNbrWeight
import UniformGap.CornerNear

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-- The facts at a neighbouring source. -/
lemma outNbr (hc : c.Pairing) {i j : ℤ × ℤ} (hi : i ∈ c.low) (hj : j ∈ c.src) (hD : 0 ≤ c.D₀)
    (hw' : 1 < ew j) (hl : |el j - el i| ≤ 1) (hk : |ek j - ek i| ≤ 1) (hu : |eu j - eu i| ≤ 1) :
    ∃ θ ab be, OutNbr c.P c.Q c.M c.h (ez i) (ew i) (ez j) (ew j) θ ab be (c.W₀ j) := by
  obtain ⟨hjs, hju⟩ := src_eu hj
  obtain ⟨his, hxA, hδ, hδx, hxm, hwn, hw1, htri, hd, hdx, hdJ⟩ := low_facts hc hi
  obtain ⟨t1, t2, t3⟩ := site_triangle hjs
  have hzj := three_half_le_ez hc hjs
  have hwj : 3 / 2 ≤ ew j := by
    rcases ew_one_or hc hjs with h | h
    · linarith
    · exact h
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  obtain ⟨hk1, hk2⟩ := abs_le.1 hk
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have hA : c.A = c.P + 1 / 2 := rfl
  have hhJ : c.h = c.J + 1 / 2 := rfl
  have hHJ : c.H = c.J + 1 := rfl
  have ezj : ez j = el j + 1 / 2 := rfl
  have ewj : ew j = ek j + 1 / 2 := rfl
  have exi : ex i = el i + 1 := rfl
  have ezi : ez i = el i + 1 / 2 := rfl
  have ewi : ew i = ek i + 1 / 2 := rfl
  have euj : eu j = el j + ek j := rfl
  have edj : ed j = el j - ek j := rfl
  have eui : eu i = el i + ek i := rfl
  have edi : ed i = el i - ek i := rfl
  have hτ : c.tau = 15 / 16 := by unfold Spins.tau; rw [ite_eq_right (not_lt.2 hD)]
  have ea : c.alpha₀ (eu j + 1) = max 0 (c.line (eu j + 1) + 15 / 16) := by
    unfold Spins.alpha₀
    rw [bentLine_eq_line hc (by linarith)]
    unfold Spins.line; rw [hτ]; congr 1; ring
  have eb : c.alpha₀ (eu j - 1) = max 0 (c.line (eu j + 1) - 15 / 16) := by
    unfold Spins.alpha₀
    rw [bentLine_eq_line hc (by linarith)]
    unfold Spins.line; rw [hτ]; congr 1; ring
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := clip_facts (c₀ := c.line (eu j + 1)) (τ := 15 / 16) (by norm_num) (by norm_num)
  rw [← ea, ← eb] at c1 c2 c3 c4 c5 c6
  rw [line_center, hτ] at c5
  have hW := two_W (c := c) c.alpha₀ c.beta₀ j
  have e1 : (c.beta₀ (ed j + 1) - c.beta₀ (ed j - 1)) / 2 = -1 := by unfold Spins.beta₀; ring
  have e2 : (c.beta₀ (ed j + 1) + c.beta₀ (ed j - 1)) / 2 = c.beta₀ (ed j) := by
    unfold Spins.beta₀; ring
  rw [e1, e2] at hW
  have hY : c.Y j = profile c.Q (ew j) := by
    rcases Y_eq_profile hc hjs with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · linarith
  rw [(DD_profile hc hjs).1, X_eq_profile hc hjs, hY] at hW
  refine ⟨(c.alpha₀ (eu j + 1) - c.alpha₀ (eu j - 1)) / 2, (c.alpha₀ (eu j + 1) + c.alpha₀ (eu j - 1)) / 2,
    c.beta₀ (ed j), ?_⟩
  refine
    { z1 := by linarith, z2 := by linarith, w1 := by linarith, w2 := by linarith, hz := hzj, hw := hwj,
      hzP := by linarith, hwz := by linarith, θ0 := c1, θ1 := by linarith, ab0 := c3, hab := ?_,
      be1 := by unfold Spins.beta₀; linarith, be2 := by unfold Spins.beta₀; linarith, hW := ?_ }
  · convert c5 using 3; ring
  · change 2 * c.W₀ j = _ at hW
    rw [hW]; ring

/-- The addition changes the weight by `-(B/Q) X`. -/
lemma WP_eq (c : Spins) (j : ℤ × ℤ) : c.WP j = c.W₀ j - c.shift * c.X j := by
  unfold Spins.WP Spins.W₀ Spins.W Spins.alphaP Spins.betaP Spins.X; ring

/-- Equation (out-sharpN) with the simultaneous addition. -/
theorem out_N_le (hc : c.Pairing) (hout : c.A < |c.Q - c.h|) {i : ℤ × ℤ} (hi : i ∈ c.low) :
    c.N i ≤ 1400 * c.K * (min 1 (c.h / ex i) * (c.X i + oSig c * c.Y i)) + c.shift * (61 * (c.X i + 1)) := by
  obtain ⟨p, q, c₁, e₂, et, fz, b, R, H⟩ := outSite hc hout hi
  have hB := (pairing_basic hc).1
  have hK : c.K = c.A + c.h + c.Q := (scales hc).1
  have hQ := H.Q1; have hh := H.h1; have hx := H.x2; have hX := H.X0; have hY := H.Y1; have hA := H.hP
  have hP := H.P1'
  have hsh : 0 ≤ c.shift := by unfold Spins.shift; split_ifs <;> positivity
  have hD : 0 ≤ c.D₀ := by
    have h1 := H.cA
    have h2 : c.H = c.h + 1 / 2 := by unfold Spins.H Spins.h; ring
    unfold Spins.D₀
    rcases H.hσ with hs | hs <;> rw [hs] at h1 <;> linarith
  have hℓ : 0 ≤ min 1 (c.h / ex i) := le_min zero_le_one (by positivity)
  have hKc : 0 ≤ c.K := by linarith
  refine nbrCost_le (by positivity) fun j hj h1 h2 h3 => ?_
  have hjs := (src_eu hj).1
  have hw' : 1 < ew j := by
    obtain ⟨k1, k2⟩ := abs_le.1 h2
    have ewj : ew j = ek j + 1 / 2 := rfl
    have ewi : ew i = ek i + 1 / 2 := rfl
    rcases H.next_w (w' := ew j) (by linarith) (by linarith) with ⟨-, -, h⟩ | ⟨h, hs⟩
    · exact h
    · exfalso
      rcases Y_eq_profile hc hjs with ⟨h', -⟩ | ⟨-, -, h', -⟩
      · linarith
      · have h1 := H.cA; rw [hs, h'] at h1; linarith
  obtain ⟨θ, ab, be, N⟩ := outNbr hc hi hj hD hw' h1 h2 h3
  have hXj : c.X j ≤ 61 * (c.X i + 1) := by
    rw [X_eq_profile hc hjs]
    exact (le_abs_self _).trans (H.next_X N.hz N.z1 N.z2)
  have hW : -c.W₀ j ≤ 1400 * c.K * (min 1 (c.h / ex i) * (c.X i + oSig c * c.Y i)) := by
    have hS : 0 ≤ c.X i + oSig c * c.Y i := by linarith
    rcases le_or_gt c.h (ex i / 4) with hhx | hhx
    · refine (H.nbr_small N hhx).trans ?_
      have e : min 1 (c.h / ex i) = c.h / ex i :=
        min_eq_right (by rw [div_le_one (by linarith)]; linarith)
      rw [e]
      have e2 : c.h ≤ c.K * (c.h / ex i) := by
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        have : c.h * ex i ≤ c.h * c.K := by gcongr; linarith [H.xA]
        linarith
      calc 350 * c.h * (c.X i + oSig c * c.Y i) ≤ 350 * (c.K * (c.h / ex i)) * (c.X i + oSig c * c.Y i) := by gcongr
        _ ≤ 1400 * (c.K * (c.h / ex i)) * (c.X i + oSig c * c.Y i) := by gcongr; norm_num
        _ = _ := by ring
    · refine (H.nbr_all N hK).trans ?_
      have hℓ4 : 1 / 4 ≤ min 1 (c.h / ex i) := le_min (by norm_num) (by rw [le_div_iff₀ (by linarith)]; linarith)
      calc 350 * c.K * (c.X i + oSig c * c.Y i) = 1400 * c.K * (1 / 4 * (c.X i + oSig c * c.Y i)) := by ring
        _ ≤ _ := by gcongr
  rw [WP_eq]
  have := mul_le_mul_of_nonneg_left hXj hsh
  linarith
end UniformGap

/-
"A Uniform Volume Gap at Equal Weights", Section 6.1: equation (28) at a source adjacent to a lower input, and
Lemma 6.1 as `near_cost_aux`.
-/
import UniformGap.CornerSite

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-- Slope and average of a line `c₀ + t` after clipping at zero, at `t = ± τ`. -/
lemma clip_facts {c₀ τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    0 ≤ (max 0 (c₀ + τ) - max 0 (c₀ - τ)) / 2 ∧ (max 0 (c₀ + τ) - max 0 (c₀ - τ)) / 2 ≤ τ ∧
      0 ≤ (max 0 (c₀ + τ) + max 0 (c₀ - τ)) / 2 ∧ c₀ ≤ (max 0 (c₀ + τ) + max 0 (c₀ - τ)) / 2 ∧
      (max 0 (c₀ + τ) + max 0 (c₀ - τ)) / 2 ≤ max 0 c₀ + 1 ∧
      (max 0 (c₀ + τ) - max 0 (c₀ - τ)) / 2 ≤ (max 0 (c₀ + τ) + max 0 (c₀ - τ)) / 2 := by
  rcases max_cases 0 (c₀ + τ) with h2 | h2 <;> rcases max_cases 0 (c₀ - τ) with h3 | h3 <;>
    rcases max_cases 0 c₀ with h4 | h4 <;> rw [h2.1, h3.1, h4.1] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma tau_cases (c : Spins) : c.tau = 1 / 2 ∨ c.tau = 15 / 16 := by
  unfold Spins.tau; split_ifs <;> simp

/-- Even if the line bends, the values used at a source adjacent to a lower input are on its initial
segment. -/
lemma bentLine_eq_line (hc : c.Pairing) {s : ℝ} (hs : s ≤ 2 * c.P + c.J + 2) :
    c.bentLine s = c.line s := by
  unfold Spins.bentLine
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  have hr := abs_le.1 (abs_sub_round ((2 * c.Sig - c.J - 1) / 2))
  have hP : 1 ≤ c.P := by
    have := (cut_position hc).1
    have := (pairing_basic hc).2.1
    linarith
  have hJ := (pairing_basic hc).2.2.2.2.2.1
  unfold Spins.bend at h2
  unfold Spins.Sig at h2 hr
  unfold Spins.H at h1
  linarith [hr.2]

/-- The unclipped centre of `α₀`, equation (28). -/
lemma line_center (c : Spins) (j : ℤ × ℤ) :
    c.line (eu j + 1) = c.beta₀ (ed j) - (1 + c.tau) * (c.P - ez j) +
      (1 - c.tau) * (c.Q - ew j) := by
  unfold Spins.line Spins.beta₀ eu ed ez ew; ring

/-- **Lemma 6.1** at one source. -/
lemma near_src (hc : c.Pairing) {i j : ℤ × ℤ} (hi : i ∈ c.low) (hj : j ∈ c.src)
    (hx : c.A / 2 ≤ ex i ∨ c.A / 8 ≤ ex i ∧ c.Q ≤ c.A + c.h)
    (hl : |el j - el i| ≤ 1) (hk : |ek j - ek i| ≤ 1) (hu : |eu j - eu i| ≤ 1) :
    -c.W₀ j ≤ 5 * 10 ^ 4 * (1 + c.del i ^ 2 + c.U i * (c.del i + 1) +
      min (c.U i) (c.del i + 1) * c.V i) := by
  obtain ⟨hjs, hju⟩ := src_eu hj
  obtain ⟨his, hxA, hδ, hδx, hxm, hwn, hw1, htri, hd, hdx, hdJ⟩ := low_facts hc hi
  obtain ⟨-, htj, -⟩ := site_triangle hjs
  have hzj := three_half_le_ez hc hjs
  have hwj := one_le_ew hc hjs
  have hh := one_le_h hc
  have hQ1 := one_le_Q hc
  obtain ⟨hB, hm, -⟩ := pairing_basic hc
  have hPm := (cut_position hc).1
  have hM : 0 ≤ c.M := by
    obtain ⟨-, -, -, -, -, -, -, -, h1, h2⟩ := scales hc
    linarith
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  obtain ⟨hk1, hk2⟩ := abs_le.1 hk
  obtain ⟨hu1, hu2⟩ := abs_le.1 hu
  have hA : c.A = c.P + 1 / 2 := rfl
  have hhJ : c.h = c.J + 1 / 2 := rfl
  have hHJ : c.H = c.J + 1 := rfl
  -- the scales at the source against those at `i`
  have ezj : ez j = el j + 1 / 2 := rfl
  have ewj : ew j = ek j + 1 / 2 := rfl
  have exi : ex i = el i + 1 := rfl
  have ewi : ew i = ek i + 1 / 2 := rfl
  have euj : eu j = el j + ek j := rfl
  have edj : ed j = el j - ek j := rfl
  have eui : eu i = el i + ek i := rfl
  have h2z : ex i ≤ 2 * ez j := by linarith
  have hD1 : c.P - ez j ≤ c.del i + 1 := by linarith
  have hD2 : ez j - c.P ≤ 1 := by linarith
  have hκ : c.P ≤ 16 * ez j := by rcases hx with h | ⟨h, -⟩ <;> linarith
  have hU1 : 1 ≤ c.U i := le_min hh hw1
  have hV0 : 0 ≤ c.V i := by unfold Spins.V; positivity
  have hcase : c.P ≤ 4 * ez j ∨ c.Q - ew j ≤ 3 * (c.del i + 1) := by
    rcases le_or_gt (c.A / 2) (ex i) with h | h
    · left; linarith
    · right
      rcases hx with h' | ⟨-, h'⟩ <;> linarith
  have hbe1 : 1 ≤ c.beta₀ (ed j) := by unfold Spins.beta₀; linarith
  have hbe2 : c.beta₀ (ed j) ≤ 2 * ew j - 1 := by unfold Spins.beta₀; linarith
  have hbe3 : c.beta₀ (ed j) ≤ 4 * c.U i := by
    have h1 := (site_triangle hjs).1
    have : c.beta₀ (ed j) / 4 ≤ c.U i := by
      refine le_min ?_ ?_
      · unfold Spins.beta₀; linarith
      · linarith
    linarith
  -- the coefficients
  have hτ : 0 ≤ c.tau ∧ c.tau ≤ 1 := by rcases tau_cases c with h | h <;> rw [h] <;> norm_num
  have hg : 1 - c.tau = 1 / 2 ∨ 1 - c.tau = 1 / 16 := by
    rcases tau_cases c with h | h <;> rw [h] <;> norm_num
  have ea : c.alpha₀ (eu j + 1) = max 0 (c.line (eu j + 1) + c.tau) := by
    unfold Spins.alpha₀
    rw [bentLine_eq_line hc (by linarith)]
    unfold Spins.line; congr 1; ring
  have eb : c.alpha₀ (eu j - 1) = max 0 (c.line (eu j + 1) - c.tau) := by
    unfold Spins.alpha₀
    rw [bentLine_eq_line hc (by linarith)]
    unfold Spins.line; congr 1; ring
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := clip_facts (c₀ := c.line (eu j + 1)) hτ.1 hτ.2
  rw [← ea, ← eb] at c1 c2 c3 c4 c5 c6
  rw [line_center] at c4 c5
  have hW := two_W (c := c) c.alpha₀ c.beta₀ j
  have e1 : (c.beta₀ (ed j + 1) - c.beta₀ (ed j - 1)) / 2 = -1 := by unfold Spins.beta₀; ring
  have e2 : (c.beta₀ (ed j + 1) + c.beta₀ (ed j - 1)) / 2 = c.beta₀ (ed j) := by
    unfold Spins.beta₀; ring
  rw [e1, e2] at hW
  have hDD := (DD_profile hc hjs).1
  have hX := X_eq_profile hc hjs
  generalize (c.alpha₀ (eu j + 1) - c.alpha₀ (eu j - 1)) / 2 = θ at *
  generalize (c.alpha₀ (eu j + 1) + c.alpha₀ (eu j - 1)) / 2 = ab at *
  generalize c.beta₀ (ed j) = be at *
  have htot := near_total (u := c.U i) hδ hU1 hV0
  change 2 * c.W₀ j = _ at hW
  rcases ew_one_or hc hjs with hw | hw
  · -- the smallest value `w' = 1`
    rcases Y_eq_profile hc hjs with ⟨h1, -⟩ | ⟨-, -, hQ, hY⟩
    · linarith
    have hbe : be = 1 := by linarith
    rw [hbe, hQ, hw] at c5
    have := near_real_one (P := c.P) (z := ez j) (g := 1 - c.tau) (θ := θ) (ab := ab)
      (D := c.del i + 1) (u := c.U i) (V := c.V i) (M := c.M) (Y := c.Y j) (by linarith) hzj hg c1
      (by linarith) (by linarith) hD1 hD2 hκ hU1 hM c6
      (by convert c5 using 3; ring) hV0 hY
    rw [hDD, hX, hbe, hw, hQ] at hW
    linarith
  · rcases Y_eq_profile hc hjs with ⟨-, hY⟩ | ⟨h1, -⟩
    swap
    · linarith
    have hYV : ew j ≤ c.Q → profile c.Q (ew j) ≤ 6 * (c.Q - ew j) + 256 * c.V i + 1280 := by
      intro h
      have h1 := profile_le_V hw h
      have h2 := V_adjacent (Q := c.Q) hw1 hwj (by linarith) (by linarith) h
      unfold Spins.V
      linarith
    have e3 : be - (2 - (1 - c.tau)) * (c.P - ez j) + (1 - c.tau) * (c.Q - ew j) =
        be - (1 + c.tau) * (c.P - ez j) + (1 - c.tau) * (c.Q - ew j) := by ring
    have := near_real (P := c.P) (Q := c.Q) (z := ez j) (w := ew j) (g := 1 - c.tau) (θ := θ)
      (ab := ab) (be := be) (D := c.del i + 1) (u := c.U i) (V := c.V i) (M := c.M) (by linarith)
      (by linarith) hzj hw hg c1 (by linarith) (by linarith) hD1 hD2 hκ hU1 hM hbe1 hbe3 c3
      (by rw [e3]; exact c4) (by rw [e3]; exact c5) hV0 hYV hcase
    rw [hDD, hX, hY] at hW
    linarith

/-- **Lemma 6.1.** -/
theorem near_cost_aux (hc : c.Pairing) {i : ℤ × ℤ} (hi : i ∈ c.low)
    (hx : c.A / 2 ≤ ex i ∨ c.A / 8 ≤ ex i ∧ c.Q ≤ c.A + c.h) :
    c.N₀ i ≤ 5 * 10 ^ 4 * (1 + c.del i ^ 2 + c.U i * (c.del i + 1) +
      min (c.U i) (c.del i + 1) * c.V i) := by
  obtain ⟨-, -, hδ, -, -, -, hw1, -⟩ := low_facts hc hi
  have hU1 : 1 ≤ c.U i := le_min (one_le_h hc) hw1
  have hV0 : 0 ≤ c.V i := by unfold Spins.V; positivity
  have : 0 ≤ min (c.U i) (c.del i + 1) := le_min (by linarith) (by linarith)
  refine nbrCost_le (by positivity) fun j hj h1 h2 h3 => ?_
  exact near_src hc hi hj hx h1 h2 h3

end UniformGap

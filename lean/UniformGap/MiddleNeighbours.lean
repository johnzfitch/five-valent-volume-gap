/-
"A Uniform Volume Gap at Equal Weights", Section 7.4: Lemma 7.5 in the form (41), for the lower sites of a pairing.
-/
import UniformGap.MiddleFacts
import UniformGap.MiddleCost
import UniformGap.MiddleWeight

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-- In the middle range the simultaneous addition does not occur. -/
lemma mid_no_shift (hc : c.Pairing) (hmid : |c.Q - c.h| ≤ c.A) (i : ℤ × ℤ) : c.N i = c.N₀ i := by
  refine N_eq_N₀ ?_ i
  rintro ⟨-, h, -⟩
  have h1 := (abs_le.1 hmid).2
  have h2 := one_le_h hc
  unfold Spins.A at h1
  unfold Spins.H at h
  unfold Spins.h at h1 h2
  linarith

variable {i : ℤ × ℤ} {σ C e R et r s a ds Cy X₂ Y₂ E T z P p q c₁ c₂ : ℝ}

/-- Sites with `x ≥ A/8`, `e < T/4`, `σ = 1` and `h < T/32`. -/
lemma N₀_cancel (hc : c.Pairing) (hi : i ∈ c.low)
    (H : MidSite c.A c.h c.Q (ex i) (ew i) σ C c.M (c.X i) (c.Y i) (c.DD i) e R (c.del i) et r s a ds Cy X₂ Y₂ (c.V i)
      E T z P p q c₁ c₂) (hx : c.A / 8 ≤ ex i) (he : e < T / 4) (h' : σ = 1) (hh : c.h < T / 32) :
    c.N₀ i ≤ 10 ^ 6 * ((c.h + e) * T) := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := H.small_e he
  have h1 := H.h1; have he0 := H.e0; have hd := H.del0; have hT1 : 32 ≤ T := by linarith
  refine nbrCost_le (by positivity) fun j hj hl hk hu => ?_
  obtain ⟨θ, ab, N⟩ := midNbr hc hi hj hu
  have hzj : ez j = el j + 1 / 2 := rfl
  have hwj : ew j = ek j + 1 / 2 := rfl
  have hxi : ex i = el i + 1 := rfl
  have hwi : ew i = ek i + 1 / 2 := rfl
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl; obtain ⟨hk1, hk2⟩ := abs_le.1 hk
  have hc' := H.hc; have het := H.het; have hs := H.hs; have hr := H.hr
  rw [h'] at hc' het hs hr
  have hs1 := H.s1; have hr1 := H.r1; have hse := H.s_eq; have hdx := H.hdel; have hTe := H.hT; have hee := H.he
  have hxw := H.hxw; have hNP := N.hP; have hz := N.hz; have hτ := N.hτ
  have hd22 : 20 * c.h ≤ c.del i := by linarith
  have hx3 : 3 * c.h ≤ ex i := by linarith
  have hL : c.line (eu j + 1) + c.tau ≤ 0 := by
    have h2 : (c.tau - 1 / 2) * (1 - (c.P - ez j) - (c.Q - ew j)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rw [N.hL, N.hbe]; linarith
  have hA2 := H.A2
  have := N.cancel (T := T) (d := e) hL (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    h1 he0 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) hT1
  linarith

/-- Equation (43) for `x ≤ A/8`. -/
lemma N₀_small (hc : c.Pairing) (hi : i ∈ c.low)
    (H : MidSite c.A c.h c.Q (ex i) (ew i) σ C c.M (c.X i) (c.Y i) (c.DD i) e R (c.del i) et r s a ds Cy X₂ Y₂ (c.V i)
      E T z P p q c₁ c₂) (hQA : c.Q ≤ c.A + c.h) (hx : ex i ≤ c.A / 8) :
    c.N₀ i ≤ 300 * ((ex i + c.h) * c.X i + c.h * c.V i) ∧
      (e < c.A / 4 → c.h < ex i / 8 → c.N₀ i ≤ 500 * ((c.h + e * ex i / c.A) * c.X i + c.h * c.V i)) := by
  obtain ⟨i1, i2, i3, i4⟩ := H.X_small hx
  have h1 := H.h1; have he0 := H.e0; have hx2 := H.x2; have hV := H.V0; have hw1 := H.w1
  have hX0 : 0 ≤ c.X i := by linarith
  have hA0 : 0 < c.A := by linarith
  have key : ∀ j ∈ c.src, |el j - el i| ≤ 1 → |ek j - ek i| ≤ 1 →
      ew i - 1 ≤ ew j ∧ ew j ≤ ew i + 1 ∧ ex i - 3 / 2 ≤ ez j ∧ ez j ≤ ex i + 1 / 2 ∧ ex i / 2 ≤ ez j := by
    intro j hj hl hk
    have hzj : ez j = el j + 1 / 2 := rfl
    have hwj : ew j = ek j + 1 / 2 := rfl
    have hxi : ex i = el i + 1 := rfl
    have hwi : ew i = ek i + 1 / 2 := rfl
    have hz := three_half_le_ez hc (src_eu hj).1
    obtain ⟨hl1, hl2⟩ := abs_le.1 hl; obtain ⟨hk1, hk2⟩ := abs_le.1 hk
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  constructor
  · refine nbrCost_le (by positivity) fun j hj hl hk hu => ?_
    obtain ⟨θ, ab, N⟩ := midNbr hc hi hj hu
    obtain ⟨k1, k2, k3, k4, k5⟩ := key j hj hl hk
    have := (N.small hx2 hx i4 hQA hw1 k1 k2 k5 k4 h1 i1 i3 rfl).2.2
    change _ ≤ 600 * ((ex i + c.h) * c.X i + c.h * c.V i) at this
    linarith
  · intro he hh
    have hσ : σ = 1 := by
      rcases H.hσ with h' | h'
      · exact h'
      · exfalso; have hc := H.hc; rw [h'] at hc; linarith [H.he, H.Q1]
    have hc' := H.hc; rw [hσ] at hc'
    have hee := H.he
    refine nbrCost_le (by positivity) fun j hj hl hk hu => ?_
    obtain ⟨θ, ab, N⟩ := midNbr hc hi hj hu
    obtain ⟨k1, k2, k3, k4, k5⟩ := key j hj hl hk
    have hNP := N.hP
    have := N.small_cancel (e := e) hx2 hx (by linarith) i4 hQA (by linarith) hw1 k1 k2 k5 k3 k4 h1 he0
      (abs_le.2 ⟨by linarith, by linarith⟩) i1 i3 rfl
    change _ ≤ 1000 * ((c.h + e * ex i / c.A) * c.X i + c.h * c.V i) at this
    linarith

/-- **Lemma 7.5** in the form (41). -/
theorem mid_cost (hc : c.Pairing) (hmid : |c.Q - c.h| ≤ c.A) (hi : i ∈ c.low)
    (H : MidSite c.A c.h c.Q (ex i) (ew i) σ C c.M (c.X i) (c.Y i) (c.DD i) e R (c.del i) et r s a ds Cy X₂ Y₂ (c.V i)
      E T z P p q c₁ c₂) :
    min (ex i) T ^ 2 * c.N i ≤
      2 * 10 ^ 7 * (c.K ^ 2 * (E * (1 + c.h / c.K * c.chi + min c.A c.Q / c.B))) := by
  rw [mid_no_shift hc hmid]
  obtain ⟨hK, -, -, -, -, -, -, -, hM1, hM2⟩ := scales hc
  obtain ⟨hB, hm1, -⟩ := pairing_basic hc
  obtain ⟨-, -, -, -, hmx, -⟩ := low_facts hc hi
  have hchi := (chi_bounds hc).1
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := H.sizes hK
  have hE := H.E0; have hT := H.T1; have hx := H.x2; have h1 := H.h1; have hA2 := H.A2; have hQ1 := H.Q1
  have hb0 : 0 ≤ min (ex i) T := le_min (by linarith) (by linarith)
  have hbx := min_le_left (ex i) T
  have hbT := min_le_right (ex i) T
  have hQA : c.Q ≤ c.A + c.h := by linarith [(abs_le.1 hmid).2]
  have hKE : 0 ≤ c.K ^ 2 * E := by positivity
  have f1 : 0 ≤ c.K ^ 2 * (E * (c.h / c.K * c.chi)) := by positivity
  have f2 : 0 ≤ c.K ^ 2 * (E * (min c.A c.Q / c.B)) := by
    have : 0 ≤ min c.A c.Q := le_min (by linarith) (by linarith)
    positivity
  have hgoal : 2 * 10 ^ 7 * (c.K ^ 2 * (E * (1 + c.h / c.K * c.chi + min c.A c.Q / c.B))) =
      2 * 10 ^ 7 * (c.K ^ 2 * E) + 2 * 10 ^ 7 * (c.K ^ 2 * (E * (c.h / c.K * c.chi))) +
        2 * 10 ^ 7 * (c.K ^ 2 * (E * (min c.A c.Q / c.B))) := by ring
  rw [hgoal]
  have hb2 := sq_nonneg (min (ex i) T)
  rcases le_total (c.A / 8) (ex i) with hx8 | hx8
  · have hnear := mul_le_mul_of_nonneg_left (near_cost hc hi (Or.inr ⟨hx8, hQA⟩)) hb2
    rcases le_or_gt (T / 4) e with he | he
    · have := H.cost_e hK hB (by linarith) hb0 hbT he (rfl : c.U i = _)
      have h2 : c.K ^ 2 * (E * (1 + min c.A c.Q / c.B)) = c.K ^ 2 * E + c.K ^ 2 * (E * (min c.A c.Q / c.B)) := by ring
      rw [h2] at this
      linarith
    · by_cases hcase : σ = -1 ∨ σ = 1 ∧ T / 32 ≤ c.h
      · have := H.cost_h hK hb0 hbT he (rfl : c.U i = _) hcase
        linarith
      · push Not at hcase
        have hσ := H.hσ.resolve_right hcase.1
        have h2 := H.cost_cancel hK hb0 hbx hbT he hσ (hcase.2 hσ)
        have h3 := mul_le_mul_of_nonneg_left (N₀_cancel hc hi H hx8 he hσ (hcase.2 hσ)) hb2
        linarith
  · obtain ⟨g1, g2⟩ := N₀_small hc hi H hQA hx8
    by_cases hcase : c.A / 4 ≤ e ∨ ex i / 8 ≤ c.h
    · have hκ : (c.A ^ (1 / 3 : ℝ)) ^ 3 = c.A := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have h2 := H.cost_small hK hb0 hbx hx8 hcase (by linarith : 0 < c.m) (by linarith)
        (Real.rpow_nonneg (by linarith) _) hκ (rfl : c.chi = _)
      have h3 := mul_le_mul_of_nonneg_left g1 hb2
      have h4 : c.K ^ 2 * (E * (1 + c.h / c.K * c.chi)) = c.K ^ 2 * E + c.K ^ 2 * (E * (c.h / c.K * c.chi)) := by ring
      rw [h4] at h2
      linarith
    · push Not at hcase
      have h2 := H.cost_small_cancel hK hb0 hbx hx8 hcase.1 hcase.2
      have h3 := mul_le_mul_of_nonneg_left (g2 hcase.1 hcase.2) hb2
      linarith

end UniformGap

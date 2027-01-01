/-
The levels near the bottom of a sector, from below.
-/
import PairingMeasurements.SpecResolvent
import PairingMeasurements.SpecBoxTrial

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ C₀ Ct L : ℝ}

lemma wav_zero (D : Dat) (L : ℝ) : wav D L 0 = 0 := by
  have h : ys L 0 = 0 := by unfold ys; simp
  have h2 : ∀ i, us D 0 (pha D 0) i = 0 := fun i => by
    have : ∀ i, ph D 0 i = 0 := fun i => by unfold ph; simp
    unfold us pha; rw [this, this]; simp
  ext i
  change (us D (ys L 0) (pha D (ys L 0)) i : ℂ) = 0
  rw [h, h2]; simp

/-- Low vectors satisfy the conditions of the lower bound by waves. -/
lemma low_frame (al be Δ C₀ Ct E Q : ℝ) (hbe : |be| ≤ al) (hC₀ : 0 ≤ C₀) (hCt : 0 ≤ Ct) (hE : 0 ≤ E) (hQ : 0 ≤ Q) : ∃ (Y c : ℝ) (n₀ : ℕ), 0 < Y ∧ 0 < c ∧ ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n →
    ∀ v : ℕ → ℂ, En D P L v ≤ E * nsq D v → ends D P v ≤ Q / L ^ 2 * nsq D v → c * L * nsq D v ≤ ∑ s ∈ range (⌊2 * Y * L / Real.pi⌋₊ + 1), ‖Tr D L v s‖ ^ 2 := by
  obtain ⟨Y, c, ε, l, n₁, hY, hc, hε, hfr⟩ := frame al be Δ E hbe hE
  obtain ⟨T, hT⟩ := exists_nat_ge (4 * (E + Ct) / ε + 7)
  have hT7 : (7 : ℝ) ≤ T := le_trans (by have : 0 ≤ 4 * (E + Ct) / ε := by positivity
                                         linarith) hT
  obtain ⟨F, dF⟩ : ∃ F : ℝ, F = l + 2 * T * ⌈Real.exp (T : ℝ)⌉₊ := ⟨_, rfl⟩
  have hF : 0 ≤ F := by rw [dF]; positivity
  obtain ⟨n₂, hn₂⟩ := large_L al be Δ C₀ Ct hC₀ (T + 1 + 2 * F * Q / ε)
  refine ⟨Y, c, max n₁ n₂, hY, hc, fun D D' P P' L h hn v hv he => ?_⟩
  obtain ⟨hL, hL1⟩ := hn₂ D D' P P' L h ((le_max_right _ _).trans hn)
  have hz : 0 ≤ 2 * F * Q / ε := by positivity
  have hL0 : 1 ≤ L := by linarith
  have hN : 0 ≤ nsq D v := sum_nonneg fun i _ => sq_nonneg _
  refine hfr D P h.par h.two.sys ((le_max_left _ _).trans hn) L hL1 v hv ((h.bad_ends hL1 (by linarith) l T (by exact_mod_cast hT7) (Nat.le_floor (by linarith)) v hv).trans ?_)
  rw [← dF]
  have h1 : 2 * (E + Ct) / (T - 6) ≤ ε / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have : 4 * (E + Ct) / ε ≤ T - 6 := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  have h2 : F * (Q / L ^ 2) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have : 2 * F * Q / ε ≤ L ^ 2 := by nlinarith
    rw [div_le_iff₀ hε] at this; linarith
  have h3 := mul_le_mul_of_nonneg_right h1 hN
  have h4 := mul_le_mul_of_nonneg_left he hF
  have h5 := mul_le_mul_of_nonneg_right h2 hN
  linarith

set_option maxHeartbeats 800000 in
/-- **The levels near the bottom, from below**: at most `s` levels lie below `τ + X / L²`. -/
theorem box_lower (al be Δ C₀ Ct : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hC₀ : 0 ≤ C₀) (hCt : 0 ≤ Ct) (s : ℕ) {X : ℝ} (hX0 : 0 ≤ X) (hX : X < cq ((al - be + 1) / 2) * (Real.pi * (s + 1)) ^ 2) : ∃ n₀ : ℕ, ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n →
    ∀ (w : OrthonormalBasis (Fin D.n) ℂ (EuclideanSpace ℂ (Fin D.n))) (e : Fin D.n → ℝ), Dia (opT D P L) w e → (univ.filter fun j => e j ≤ mm ((al - be + 1) / 2) 0 + X / L ^ 2).card ≤ s := by
  have hπ := Real.pi_pos
  have hq : 0 < (al - be + 1) / 2 := by have := (abs_le.1 hbe).2; linarith
  obtain ⟨q, dq⟩ : ∃ q, q = (al - be + 1) / 2 := ⟨_, rfl⟩
  rw [← dq] at hq hX ⊢
  obtain ⟨Ce, hCe, hends⟩ := ends_low al be Δ C₀ Ct
  obtain ⟨Q, dQ⟩ : ∃ Q, Q = Ce * (X + 1) := ⟨_, rfl⟩
  have hQ : 0 ≤ Q := by rw [dQ]; positivity
  obtain ⟨Y, c, n₁, hY, hc, hfr⟩ := low_frame al be Δ C₀ Ct (|mm q 0| + X) Q hbe hC₀ hCt (by positivity) hQ
  obtain ⟨C, n₂, hC, hres⟩ := wav_resid al be Δ C₀ Ct Y hbe hΔ hY.le hC₀
  obtain ⟨n₃, hn₃⟩ := small_n al be Δ C₀ Ct hC₀
  obtain ⟨g, L₀, hg, hgap⟩ := gap_low hq hY.le s hX0 hX
  obtain ⟨K, dK⟩ : ∃ K, K = C * (Real.pi * √Q + 1) / g := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [dK]; positivity
  obtain ⟨n₄, hn₄⟩ := large_L al be Δ C₀ Ct hC₀ (max L₀ 1 + 2 * K ^ 2 / c + 1)
  refine ⟨max (max n₁ n₂) (max n₃ n₄), fun D D' P P' L h hn w e hd => ?_⟩
  have hn1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn4 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨t1, t2⟩ := hn₃ D D' P P' L h hn3
  obtain ⟨hL, -⟩ := hn₄ D D' P P' L h hn4
  have m1 := le_max_left L₀ 1
  have m2 := le_max_right L₀ 1
  have hKc : 0 ≤ 2 * K ^ 2 / c := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLL : L₀ ≤ L := by linarith
  by_contra hcard
  push Not at hcard
  set J := univ.filter fun j => e j ≤ mm q 0 + X / L ^ 2 with hJ
  have hJe : ∀ j ∈ J, e j ≤ mm q 0 + X / L ^ 2 := fun j hj => (mem_filter.1 hj).2
  -- the ends of the vectors in the spectral subspace
  have low : ∀ v ∈ spec w J, ends D P (ex v) ≤ Q / L ^ 2 * ‖v‖ ^ 2 := fun v hv => by
    have h1 := hd.spec_le hJe hv
    rw [opT_form, ← nsq_ex, dq] at h1
    have h2 := hends D D' P P' L h (ex v) (X / L ^ 2) (by positivity) h1
    rw [nsq_ex] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [dQ, mul_div_assoc, add_div]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (t2.trans ?_)) hCe
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
  obtain ⟨v, hv, hv0, hperp⟩ := exists_perp hcard fun i => wav D L (i + 1)
  have hvp : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) 2
  -- one wave
  have one : ∀ s' : ℕ, s + 1 ≤ s' → |ys L s'| ≤ Y → ‖Tr D L (ex v) s'‖ ≤ K / s' * ‖v‖ := fun s' hs' hy => by
    have gp := hgap L hLL hL1 s' hs' hy
    have hsp : (1 : ℝ) ≤ s' := by exact_mod_cast (by omega : 1 ≤ s')
    have hgp : 0 < g * ((s' : ℝ) ^ 2 / L ^ 2) := by positivity
    obtain ⟨u, hu, hu1, hu2⟩ := hd.resolvent (m := lev q L s') hgp (fun j hj => by
      rw [abs_sub_comm]; exact le_trans (by linarith [hJe j hj]) (le_abs_self _)) hv
    have r := hres D D' P P' L h hn2 s' hy u
    rw [← dq, ← inner_smul_right, ← inner_sub_right, hu1, inner_wav, nsq_ex, Real.sqrt_sq (norm_nonneg _)] at r
    have e1 : √(ends D P (ex u)) ≤ √Q / L * ‖u‖ := by
      refine (Real.sqrt_le_sqrt (low u hu)).trans (le_of_eq ?_)
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_div hQ, Real.sqrt_sq hL0.le]
    have e2 : |ys L s'| ≤ Real.pi * s' / L := by
      unfold ys
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) hL0 (by linarith)
    have e3 : √(Real.log D.n) / D.n ≤ s' / L ^ 2 := by
      refine t1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
      nlinarith [pow_pos hL0 3]
    have e4 : ‖Tr D L (ex v) s'‖ ≤ C * (Real.pi * √Q + 1) * (s' / L ^ 2) * ‖u‖ := by
      refine r.trans ?_
      have a1 : C * |ys L s'| * √(ends D P (ex u)) ≤ C * (Real.pi * s' / L) * (√Q / L * ‖u‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left e2 hC) e1 (Real.sqrt_nonneg _) (by positivity)
      have a2 : C * √(Real.log D.n) / D.n * ‖u‖ ≤ C * (s' / L ^ 2) * ‖u‖ := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e3 hC) (norm_nonneg _)
      refine (add_le_add a1 a2).trans (le_of_eq ?_)
      field_simp
    refine e4.trans ((mul_le_mul_of_nonneg_left hu2 (by positivity)).trans (le_of_eq ?_))
    rw [dK]; field_simp
  -- all waves
  have hv1 := hd.spec_le hJe hv
  rw [opT_form, ← nsq_ex] at hv1
  have hEn : En D P L (ex v) ≤ (|mm q 0| + X) * nsq D (ex v) := hv1.trans (mul_le_mul_of_nonneg_right (add_le_add (le_abs_self _) (div_le_self hX0 (one_le_pow₀ hL1))) (by rw [nsq_ex]; exact hvp.le))
  have hf := hfr D D' P P' L h hn1 (ex v) hEn (by rw [nsq_ex]; exact low v hv)
  rw [nsq_ex, sum_range_succ', show Tr D L (ex v) 0 = 0 by rw [← inner_wav, wav_zero, inner_zero_left], norm_zero] at hf
  have hsum : ∑ j ∈ range ⌊2 * Y * L / Real.pi⌋₊, ‖Tr D L (ex v) (j + 1)‖ ^ 2 ≤ ∑ j ∈ range ⌊2 * Y * L / Real.pi⌋₊, K ^ 2 * ‖v‖ ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
    refine sum_le_sum fun j hj => ?_
    by_cases hjs : j < s
    · rw [← inner_wav, hperp j hjs, norm_zero, zero_pow two_ne_zero]; positivity
    · have hy : |ys L (j + 1)| ≤ Y := by
        have h1 : ((j + 1 : ℕ) : ℝ) ≤ 2 * Y * L / Real.pi := (Nat.le_floor_iff (by positivity)).1 (mem_range.1 hj)
        rw [le_div_iff₀ hπ] at h1
        unfold ys
        rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]; linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) (one (j + 1) (by omega) hy) 2).trans (le_of_eq ?_)
      rw [mul_pow, div_pow]; push_cast; ring
  rw [← mul_sum] at hsum
  have hs2 := mul_le_mul_of_nonneg_left (Box.sum_sq ⌊2 * Y * L / Real.pi⌋₊) (show 0 ≤ K ^ 2 * ‖v‖ ^ 2 by positivity)
  have h1 : c * L * ‖v‖ ^ 2 ≤ 2 * K ^ 2 * ‖v‖ ^ 2 := by linarith
  have h2 : c * L ≤ 2 * K ^ 2 := le_of_mul_le_mul_right h1 hvp
  have h3 : 2 * K ^ 2 / c < L := by linarith
  rw [div_lt_iff₀ hc] at h3
  linarith

end PairingMeasurements.Spec

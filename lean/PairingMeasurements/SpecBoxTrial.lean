/-
The trial space of the waves `1, …, s + 1`.
-/
import PairingMeasurements.SpecBoxUp

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

/-- The square root of the inverse length. -/
lemma rho_facts {L : ℝ} (hL : 1 ≤ L) : 0 < (√L)⁻¹ ∧ (√L)⁻¹ ≤ 1 ∧ (√L)⁻¹ ^ 2 = 1 / L ∧ (√L)⁻¹ ^ 4 = 1 / L ^ 2 ∧ (√L)⁻¹ ^ 6 = 1 / L ^ 3 := by
  have h0 : 0 < L := by linarith
  have h1 : (√L)⁻¹ ^ 2 = 1 / L := by rw [inv_pow, Real.sq_sqrt h0.le, one_div]
  refine ⟨inv_pos.2 (Real.sqrt_pos.2 h0), inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hL), h1, ?_, ?_⟩
  · rw [show (√L)⁻¹ ^ 4 = ((√L)⁻¹ ^ 2) ^ 2 by ring, h1, div_pow, one_pow]
  · rw [show (√L)⁻¹ ^ 6 = ((√L)⁻¹ ^ 2) ^ 3 by ring, h1, div_pow, one_pow]

set_option maxHeartbeats 800000 in
/-- **The levels near the bottom, from above.** -/
theorem box_upper (al be Δ C₀ Ct : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hC₀ : 0 ≤ C₀) (s : ℕ) : ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n →
    1 ≤ L ∧ ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin D.n)), finrank ℂ U = s + 1 ∧ ∀ v ∈ U,
      (inner ℂ v (opT D P L v)).re ≤ (mm ((al - be + 1) / 2) 0 + cq ((al - be + 1) / 2) * (Real.pi * (s + 1)) ^ 2 * (√L)⁻¹ ^ 4 + C * (√L)⁻¹ ^ 5) * ‖v‖ ^ 2 := by
  have hπ := Real.pi_pos
  have hq : 0 < (al - be + 1) / 2 := by have := (abs_le.1 hbe).2; linarith
  obtain ⟨q, dq⟩ : ∃ q, q = (al - be + 1) / 2 := ⟨_, rfl⟩
  rw [← dq] at hq ⊢
  obtain ⟨N, dN⟩ : ∃ N : ℝ, N = ((s + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hN : 0 ≤ N := by rw [dN]; positivity
  obtain ⟨Y, dY⟩ : ∃ Y, Y = Real.pi * N / 2 := ⟨_, rfl⟩
  have hY : 0 ≤ Y := by rw [dY]; positivity
  obtain ⟨c, C, n₁, hc, hC, hov⟩ := overlap al be Δ C₀ Ct Y hbe hY hC₀
  obtain ⟨C', n₂, hC', hres⟩ := wav_resid al be Δ C₀ Ct Y hbe hΔ hY hC₀
  obtain ⟨n₃, hn₃⟩ := small_n al be Δ C₀ Ct hC₀
  obtain ⟨n₄, hn₄⟩ := large_L al be Δ C₀ Ct hC₀ (1 + 2 * (C + N * (N * C)) / c)
  obtain ⟨c₀, C₃, hc₀, hC₃, hcoer⟩ := coer al be Δ C₀ Ct
  obtain ⟨X, dX⟩ : ∃ X, X = cq q * (Real.pi * N) ^ 2 := ⟨_, rfl⟩
  have hX : 0 ≤ X := by rw [dX]; have := cq_pos hq; positivity
  obtain ⟨κ, dκ⟩ : ∃ κ, κ = √(2 / c) := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by rw [dκ]; positivity
  have hκ2 : κ ^ 2 = 2 / c := by rw [dκ]; exact Real.sq_sqrt (by positivity)
  obtain ⟨K₅, hK₅, hpow⟩ := powers (K := X * (N * C)) (κ := κ) (N := N) (C := C') (Y := Y) (c₀ := c₀) (C₃ := C₃) (X := X) (by positivity) hκ hN hC' hY hc₀ hC₃ hX
  refine ⟨K₅, max (max n₁ n₂) (max n₃ n₄), hK₅, fun D D' P P' L h hn => ?_⟩
  have hn1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn4 := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨t1, t2⟩ := hn₃ D D' P P' L h hn3
  obtain ⟨hL, -⟩ := hn₄ D D' P P' L h hn4
  have hL2 : 0 ≤ 2 * (C + N * (N * C)) / c := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  refine ⟨hL1, ?_⟩
  obtain ⟨r0, r1, r2, r4, r6⟩ := rho_facts hL1
  rw [← r6] at t1 t2
  set ρ := (√L)⁻¹ with hρ
  let u : Fin (s + 1) → EuclideanSpace ℂ (Fin D.n) := fun j => wav D L (j + 1)
  have hj : ∀ j : Fin (s + 1), ((((j : ℕ) + 1 : ℕ) : ℝ)) ≤ N := fun j => by rw [dN]; exact_mod_cast j.2
  have hyy : ∀ j : Fin (s + 1), |ys L (j + 1)| ≤ Y * ρ ^ 2 := fun j => by
    unfold ys
    rw [abs_of_nonneg (by positivity), r2, dY, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (hj j) hπ.le
    refine this.trans (le_of_eq ?_)
    field_simp
  have hyY : ∀ j : Fin (s + 1), |ys L (j + 1)| ≤ Y := fun j => (hyy j).trans (mul_le_of_le_one_right hY (pow_le_one₀ r0.le r1))
  have hg : ∀ i j : Fin (s + 1), i ≠ j → ‖inner ℂ (u i) (u j)‖ ≤ C := fun i j hij => by
    simp only [u]
    rw [inner_wavs, Complex.norm_real, Real.norm_eq_abs]
    exact (hov D D' P P' L h hn1 hL1 _ _ (Nat.le_add_left 1 i) (Nat.le_add_left 1 j) (hyY i) (hyY j)).1 (fun h => hij (Fin.ext (by omega)))
  have hG : ∀ j : Fin (s + 1), c * L - C ≤ ‖u j‖ ^ 2 := fun j => by
    simp only [u]; rw [norm_wav]
    exact (hov D D' P P' L h hn1 hL1 _ _ (Nat.le_add_left 1 j) (Nat.le_add_left 1 j) (hyY j) (hyY j)).2.1
  have hlow : ∀ a, c * L / 2 * ‖a‖ ^ 2 ≤ ‖comb u a‖ ^ 2 := fun a => by
    have k := comb_norm hg hC hG a
    rw [← dN] at k
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) k
    have e : 2 * (C + N * (N * C)) / c * c = 2 * (C + N * (N * C)) := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hL hc.le]
  have hmm : ∀ j : ℕ, mm q 0 ≤ lev q L j := fun j => mm_mono hq le_rfl (by positivity)
  have htop : lev q L (s + 1) - mm q 0 ≤ X * ρ ^ 4 := by
    obtain ⟨Cm, -, hm⟩ := mm_small hq
    have := (hm (Real.pi * ((s + 1 : ℕ) : ℝ) / L)).1
    unfold lev
    rw [mm_zero hq, r4, dX, dN]
    refine this.trans (le_of_eq ?_)
    field_simp
  refine ⟨LinearMap.range (comb u), comb_dim fun a ha => ?_, ?_⟩
  · have := hlow a
    rw [ha, norm_zero] at this
    have h3 : ‖a‖ ^ 2 ≤ 0 := by
      by_contra hc'
      push Not at hc'
      have := mul_pos (show 0 < c * L / 2 by positivity) hc'
      nlinarith
    exact norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h3 (sq_nonneg _)))
  rintro _ ⟨a, rfl⟩
  have hA : ‖a‖ ≤ κ * ρ * ‖comb u a‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, hκ2, r2]
    have := hlow a
    rw [show 2 / c * (1 / L) * ‖comb u a‖ ^ 2 = ‖comb u a‖ ^ 2 / (c * L / 2) by field_simp, le_div_iff₀ (by positivity)]
    linarith
  have hends := ends_le h.two.sys (ex (comb u a))
  have hform := comb_form (T := opT D P L) (C := C) (M := lev q L (s + 1)) (X := X * ρ ^ 4) (R := C' * (Y * ρ ^ 2) * √(ends D P (ex (comb u a))) + C' * ρ ^ 6 * ‖comb u a‖) (m := fun j => lev q L (j + 1)) hg hC
    (fun j => mm_mono hq (by positivity) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by have := hj j; rw [dN] at this; exact this) hπ.le) hL0.le)) (fun j => by have := hmm (j + 1); linarith) (by positivity) a (fun j => by
      have k := hres D D' P P' L h hn2 (j + 1) (hyY j) (comb u a)
      rw [← dq] at k
      refine k.trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hyy j) hC') (Real.sqrt_nonneg _)
      · rw [nsq_ex, Real.sqrt_sq (norm_nonneg _), mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t1 hC') (norm_nonneg _))
  rw [← dN] at hform
  have hco := hcoer D D' P P' L h (ex (comb u a))
  rw [← opT_form, nsq_ex, ← dq] at hco
  have hV := sq_nonneg ‖comb u a‖
  have w1 := mul_le_mul_of_nonneg_right htop hV
  have w2 : C₃ / D.n * ‖comb u a‖ ^ 2 ≤ C₃ * ρ ^ 6 * ‖comb u a‖ ^ 2 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t2 hC₃) hV
  have fin := hpow ρ ‖comb u a‖ ‖a‖ (√(ends D P (ex (comb u a)))) ((inner ℂ (comb u a) (opT D P L (comb u a))).re - lev q L (s + 1) * ‖comb u a‖ ^ 2) r0.le r1 (norm_nonneg _) (norm_nonneg _) (Real.sqrt_nonneg _) hA
    (hform.trans (le_of_eq (by ring))) (by rw [Real.sq_sqrt hends.1]; linarith)
  have e : (Real.pi * ((s : ℝ) + 1)) = Real.pi * N := by rw [dN]; push_cast; ring
  rw [e, ← dX]
  linarith

end PairingMeasurements.Spec

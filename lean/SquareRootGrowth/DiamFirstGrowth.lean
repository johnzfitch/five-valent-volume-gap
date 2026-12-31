/-
"Square-root growth for four outer spins of bounded diameter", Section 2, the main step: after subtraction of a regular
solution on the whole cone, the variations of a solution grow at most like the power `m - 1/8` of the row in the
rational gauge, that is like the power `3/8` in the normalized one.
-/
import SquareRootGrowth.DiamFirstGrow

namespace SquareRootGrowth.Diam.First

open Finset Polynomial

/-- A combination of the basic solutions. -/
noncomputable def comb (m : ℕ) (b : ℕ → ℝ) (k : ℕ) : ℝ[X] := ∑ r ∈ range m, C (b r) * Bd r m k

lemma comb_row (m : ℕ) (b : ℕ → ℝ) (k : ℕ) : IsRow k (comb m b k) :=
  IsRow.sum _ _ fun _ hr => (Bd_row (mem_range.1 hr) k).C_mul _

lemma comb_sol {m : ℕ} (hm : 1 ≤ m) (b : ℕ → ℝ) : Sol m m (comb m b) := by
  intro p hp
  unfold comb
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by linear_combination C (b r) * Bd_sol r hm p hp

lemma comb_lt {m k : ℕ} (b : ℕ → ℝ) (h : k < m) : comb m b k = 0 :=
  sum_eq_zero fun r _ => by rw [Bd_lt h, mul_zero]

lemma nrm_dif_comb (m : ℕ) (b : ℕ → ℝ) (k : ℕ) :
    nrm ((1 - X) * comb m b k) ≤ ∑ r ∈ range m, |b r| * nrm ((1 - X) * Bd r m k) := by
  unfold comb; rw [mul_sum]
  refine (nrm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun r _ => ?_))
  rw [← nrm_C_mul]; congr 1; ring

lemma abs_eval_le (V : ℝ[X]) : |V.eval 1| ≤ nrm V := by
  rw [eval_eq_sum_range, nrm]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => by simp))

/-- Two comparable numbers have comparable powers. -/
lemma rpow_cmp {x y e : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2 * x) (he : -1 ≤ e) : x ^ e ≤ 2 * y ^ e := by
  have hy0 : 0 < y := hx.trans_le hxy
  rcases le_or_gt 0 e with h | h
  · have := Real.rpow_le_rpow hx.le hxy h
    have : 0 ≤ y ^ e := by positivity
    linarith
  · have h1 : (y / x) ^ (-e) ≤ 2 := by
      calc (y / x) ^ (-e) ≤ (y / x) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by rw [one_le_div hx]; exact hxy) (by linarith)
        _ ≤ 2 := by rw [Real.rpow_one, div_le_iff₀ hx]; exact hy
    rw [Real.div_rpow hy0.le hx.le, Real.rpow_neg hy0.le, Real.rpow_neg hx.le] at h1
    have h2 : 0 < x ^ e := by positivity
    have h3 : 0 < y ^ e := by positivity
    rw [inv_div_inv, div_le_iff₀ h3] at h1
    exact h1

/-- The statement for the bottom label `m`. -/
def GrowthAt (m : ℕ) (A : ℝ) : Prop := ∀ (P : ℕ) (N : ℝ) (V : ℕ → ℝ[X]), 1 ≤ P → m ≤ P → (∀ k, IsRow k (V k)) → Sol m P V →
  (∀ k, P ≤ k → k ≤ P + m → nrm ((1 - X) * V k) ≤ N ∧ nrm (V (k + 1) - X * V (k - 1)) ≤ N) →
  ∃ b : ℕ → ℝ, (∀ r < m, |b r| * (P : ℝ) ^ (2 * m - 1 - r) ≤ A * N) ∧ ∀ p, P ≤ p →
    nrm ((1 - X) * (V p - comb m b p)) ≤ A * N * ((p : ℝ) / P) ^ ((m : ℝ) - 1 / 8) ∧
    nrm ((V (p + 1) - comb m b (p + 1)) - X * (V (p - 1) - comb m b (p - 1))) ≤ A * N * ((p : ℝ) / P) ^ ((m : ℝ) - 1 / 8)

lemma growthAt_zero : GrowthAt 0 30 := by
  intro P N V hP _ hr hV h
  refine ⟨fun _ => 0, fun r hr => absurd hr (by omega), fun p hp => ?_⟩
  have h1 := h P le_rfl (by omega)
  have h2 := growth_zero hr hV hP h1.1 h1.2 hp
  simp only [comb, range_zero, sum_empty, sub_zero]
  rwa [show ((0 : ℕ) : ℝ) - 1 / 8 = -(1 / 8) by norm_num]

set_option maxHeartbeats 800000 in
lemma growthAt_succ {m : ℕ} (ih : ∃ A, 0 < A ∧ GrowthAt m A) : ∃ A, 0 < A ∧ GrowthAt (m + 1) A := by
  obtain ⟨A₀, hA₀, ih⟩ := ih
  obtain ⟨c, C₁, hc, -, hev⟩ := ev_Bs_bounds m
  obtain ⟨B₁, hB₁, hb1⟩ := basis_bound' (m + 1)
  obtain ⟨B₀, hB₀, hb0⟩ := basis_bound' m
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨A₁, hA₁⟩ : ∃ x, x = 1 + 1 / c * (B₁ * (m + 2) ^ (2 * m + 1)) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ x, x = ((m : ℝ) + 1) ^ 2 * (A₁ + 4 * m * A₁) := ⟨_, rfl⟩
  obtain ⟨A₃, hA₃⟩ : ∃ x, x = 2 * A₀ + 1 + m * (A₀ * B₀) := ⟨_, rfl⟩
  obtain ⟨Ab, hAb⟩ : ∃ x, x = 1 / c + (2 * m + 1) * (A₀ * A₂) := ⟨_, rfl⟩
  have pA₁ : 1 ≤ A₁ := by rw [hA₁]; have : 0 ≤ 1 / c * (B₁ * ((m : ℝ) + 2) ^ (2 * m + 1)) := by positivity
                          linarith
  have pA₁₂ : A₁ ≤ A₂ := by
    rw [hA₂]
    have h1 : 0 ≤ 4 * m * A₁ := by positivity
    have h2 : (1 : ℝ) ≤ (m + 1) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have pA₂ : 0 < A₂ := by linarith
  have pA₃ : 0 < A₃ := by rw [hA₃]; positivity
  have pAb : 0 < Ab := by rw [hAb]; positivity
  refine ⟨Ab + 3 * (A₃ * A₂) + (4 + 8 * m) * (A₃ * A₂) + (1 + (m + 1) * (Ab * B₁)), by positivity, ?_⟩
  intro P N V hP hmP hr hV hN
  have hN0 : 0 ≤ N := (nrm_nonneg _).trans (hN P le_rfl (by omega)).1
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < P := by linarith
  have hmP' : (m : ℝ) + 1 ≤ P := by exact_mod_cast hmP
  -- the first coefficient
  have hevP := (hev P hmP).1
  have hevp : 0 < ev (Bs (m + 1)) P := lt_of_lt_of_le (by positivity) hevP
  set b₀ := ev V P / ev (Bs (m + 1)) P with hb₀
  have heV : |ev V P| ≤ N := by
    have h1 := hV.ev_step le_rfl
    have h2 : (V (P + 1) - X * V (P - 1)).eval 1 = ev V (P + 1) + ev V P := by unfold ev; simp
    have h3 := (abs_eval_le _).trans (hN P le_rfl (by omega)).2
    rw [h2] at h3
    push_cast at h1
    have h4 : (2 * (P : ℝ) + 1) * ev V P = (P - m) * (ev V (P + 1) + ev V P) := by linear_combination -h1
    have h5 := congrArg abs h4
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * P + 1), abs_of_nonneg (by linarith : (0 : ℝ) ≤ P - m)] at h5
    have h6 : ((P : ℝ) - m) * |ev V (P + 1) + ev V P| ≤ (2 * P + 1) * N :=
      mul_le_mul (by linarith) h3 (abs_nonneg _) (by positivity)
    rw [← h5] at h6
    exact le_of_mul_le_mul_left h6 (by positivity)
  have hb0P : |b₀| * (P : ℝ) ^ (2 * m + 1) ≤ 1 / c * N := by
    rw [hb₀, abs_div, abs_of_pos hevp, div_mul_eq_mul_div, div_le_iff₀ hevp]
    calc |ev V P| * (P : ℝ) ^ (2 * m + 1) ≤ N * (P : ℝ) ^ (2 * m + 1) := by gcongr
      _ = 1 / c * N * (c * (P : ℝ) ^ (2 * m + 1)) := by field_simp
      _ ≤ _ := by gcongr
  set V₁ : ℕ → ℝ[X] := fun k => V k - C b₀ * Bs (m + 1) k with hV₁
  have hBd0 : ∀ k, Bs (m + 1) k = Bd 0 (m + 1) k := fun k => by unfold Bd; rw [pow_zero, one_mul]
  have hr₁ : ∀ k, IsRow k (V₁ k) := fun k => (hr k).sub (by rw [hBd0]; exact (Bd_row (by omega) k).C_mul _)
  have hS₁ : Sol (m + 1) P V₁ := hV.sub_mul ((Bs_sol (by omega)).mono hmP) (C b₀)
  have hw : ∀ k, P ≤ k → k ≤ P + (m + 1) → |b₀| * (B₁ * (k : ℝ) ^ (2 * (m + 1) - 1 - 0)) ≤ (A₁ - 1) * N := by
    intro k _ h2
    have h3 : (k : ℝ) ≤ (m + 2) * P := by
      have : (k : ℝ) ≤ P + (m + 1) := by exact_mod_cast h2
      nlinarith
    rw [show 2 * (m + 1) - 1 - 0 = 2 * m + 1 by omega]
    calc |b₀| * (B₁ * (k : ℝ) ^ (2 * m + 1)) ≤ |b₀| * (B₁ * ((m + 2) * P) ^ (2 * m + 1)) := by gcongr
      _ = |b₀| * (P : ℝ) ^ (2 * m + 1) * (B₁ * (m + 2) ^ (2 * m + 1)) := by rw [mul_pow]; ring
      _ ≤ 1 / c * N * (B₁ * (m + 2) ^ (2 * m + 1)) := by gcongr
      _ = _ := by rw [hA₁]; ring
  have hN₁ : ∀ k, P ≤ k → k ≤ P + (m + 1) →
      nrm ((1 - X) * V₁ k) ≤ A₁ * N ∧ nrm (V₁ (k + 1) - X * V₁ (k - 1)) ≤ A₁ * N := by
    intro k h1 h2
    have h3 := hw k h1 h2
    have h4 := hN k h1 h2
    have h5 := hb1 0 (by omega) k (by omega)
    constructor
    · rw [show (1 - X) * V₁ k = (1 - X) * V k - C b₀ * ((1 - X) * Bd 0 (m + 1) k) by rw [hV₁, ← hBd0]; ring]
      refine (nrm_sub_le _ _).trans ?_
      rw [nrm_C_mul]
      have := mul_le_mul_of_nonneg_left h5.1 (abs_nonneg b₀)
      linarith [h4.1]
    · rw [show V₁ (k + 1) - X * V₁ (k - 1) = (V (k + 1) - X * V (k - 1)) -
        C b₀ * (Bd 0 (m + 1) (k + 1) - X * Bd 0 (m + 1) (k - 1)) by rw [hV₁, ← hBd0, ← hBd0]; ring]
      refine (nrm_sub_le _ _).trans ?_
      rw [nrm_C_mul]
      have := mul_le_mul_of_nonneg_left h5.2 (abs_nonneg b₀)
      linarith [h4.2]
  have hsum : (V₁ P).eval 1 = (V₁ (P - 1)).eval 1 := by
    have : ev V P = b₀ * ev (Bs (m + 1)) P := by rw [hb₀, div_mul_cancel₀ _ hevp.ne']
    unfold ev at this
    simp only [hV₁, eval_sub, eval_mul, eval_C]
    linarith
  obtain ⟨U, hrU, hL⟩ := exists_lad hmP hr₁ hS₁ hsum
  have hSU := hL.sol hS₁
  -- the start one level below
  have ha : ∀ k, P ≤ k → k ≤ P + (m + 1) → nrm ((1 - X) * U k) ≤ A₁ * N / P := by
    intro k h1 h2
    have h3 := (hN₁ k h1 h2).2
    rw [hL.dstep h1] at h3
    have h4 : (P : ℝ) ≤ k := by exact_mod_cast h1
    rw [le_div_iff₀ hP0]
    have := mul_le_mul_of_nonneg_right (by linarith : (P : ℝ) ≤ 2 * k + 1) (nrm_nonneg ((1 - X) * U k))
    linarith
  have hNP : A₁ * N / P ≤ A₂ * N / P := by gcongr
  have ht : ∀ k, P + 1 ≤ k → k ≤ P + 1 + m → nrm (U (k + 1) - X * U (k - 1)) ≤ A₂ * N / P := by
    intro k h1 h2
    have h3 := Lad.down hrU hS₁ hL h1 (by omega)
    have h4 := (hN₁ k (by omega) (by omega)).1
    have h5 := ha (k - 1) (by omega) (by omega)
    have h6 : (P : ℝ) ≤ k := by exact_mod_cast (by omega : P ≤ k)
    have hk0 : (0 : ℝ) < k := by linarith
    refine le_of_mul_le_mul_left (h3.trans ?_) hk0
    have h7 : A₁ * N ≤ k * (A₁ * N / P) := by
      rw [← mul_div_assoc, le_div_iff₀ hP0]
      have : 0 ≤ A₁ * N := by positivity
      nlinarith
    calc _ ≤ ((m : ℝ) + 1) ^ 2 * (k * (A₁ * N / P) + 4 * m * k * (A₁ * N / P)) := by
          have := h4.trans h7
          gcongr
      _ = _ := by rw [hA₂]; ring
  set N' := A₂ * N / P with hN'
  have hN'0 : 0 ≤ N' := by positivity
  obtain ⟨b', hb', hg⟩ := ih (P + 1) N' U (by omega) (by omega) hrU hSU fun k h1 h2 =>
    ⟨(ha k (by omega) (by omega)).trans hNP, ht k h1 h2⟩
  have hb'P : ∀ r < m, |b' r| * (P : ℝ) ^ (2 * m - 1 - r) ≤ A₀ * N' := fun r hr => by
    refine le_trans ?_ (hb' r hr)
    have : (P : ℝ) ≤ ((P + 1 : ℕ) : ℝ) := by push_cast; linarith
    gcongr
  set W' : ℕ → ℝ[X] := fun k => U k - comb m b' k with hW'
  have hrW' : ∀ k, IsRow k (W' k) := fun k => (hrU k).sub (comb_row m b' k)
  set e : ℝ := (m : ℝ) - 1 / 8 with he
  have he1 : -1 ≤ e := by rw [he]; linarith
  -- the growth one level below, from the row `P`
  have gA : ∀ p, P ≤ p → nrm ((1 - X) * W' p) ≤ A₃ * N' * ((p : ℝ) / P) ^ e := by
    intro p hp
    rcases Nat.eq_or_lt_of_le hp with h0 | h0
    · subst h0
      rw [div_self hP0.ne', Real.one_rpow, mul_one, hW']
      simp only [mul_sub]
      refine (nrm_sub_le _ _).trans ?_
      have h1 := (ha P le_rfl (by omega)).trans hNP
      have h2 : nrm ((1 - X) * comb m b' P) ≤ m * (A₀ * B₀) * N' := by
        refine (nrm_dif_comb m b' P).trans ?_
        have : ∀ r ∈ range m, |b' r| * nrm ((1 - X) * Bd r m P) ≤ A₀ * B₀ * N' := fun r hr => by
          rw [mem_range] at hr
          calc _ ≤ |b' r| * (B₀ * (P : ℝ) ^ (2 * m - 1 - r)) := by have := (hb0 r hr P (by omega)).1; gcongr
            _ = B₀ * (|b' r| * (P : ℝ) ^ (2 * m - 1 - r)) := by ring
            _ ≤ B₀ * (A₀ * N') := by have := hb'P r hr; gcongr
            _ = _ := by ring
        refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
        rw [card_range, nsmul_eq_mul]; ring
      have h3 : 0 ≤ 2 * A₀ * N' := by positivity
      rw [hA₃]; linarith
    · have h1 := (hg p h0).1
      have hp' : (P : ℝ) + 1 ≤ p := by exact_mod_cast h0
      have h2 := rpow_cmp (x := (p : ℝ) / ((P + 1 : ℕ) : ℝ)) (y := (p : ℝ) / P) (e := e) (div_pos (by linarith) (by positivity))
        (by push_cast; gcongr; linarith) (by push_cast; rw [← mul_div_assoc, div_le_div_iff₀ hP0 (by positivity)]; nlinarith) he1
      refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
      have h3 : 0 ≤ ((p : ℝ) / P) ^ e := by positivity
      have h4 : 2 * A₀ ≤ A₃ := by rw [hA₃]; have : 0 ≤ m * (A₀ * B₀) := by positivity
                                  linarith
      calc _ = 2 * A₀ * N' * ((p : ℝ) / P) ^ e := by ring
        _ ≤ _ := by gcongr
  have gT : ∀ p, P + 1 ≤ p → nrm (W' (p + 1) - X * W' (p - 1)) ≤ A₃ * N' * ((p : ℝ) / P) ^ e := by
    intro p h0
    have h1 := (hg p h0).2
    have hp' : (P : ℝ) + 1 ≤ p := by exact_mod_cast h0
    have h2 := rpow_cmp (x := (p : ℝ) / ((P + 1 : ℕ) : ℝ)) (y := (p : ℝ) / P) (e := e) (div_pos (by linarith) (by positivity))
      (by push_cast; gcongr; linarith) (by push_cast; rw [← mul_div_assoc, div_le_div_iff₀ hP0 (by positivity)]; nlinarith) he1
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
    have h4 : 2 * A₀ ≤ A₃ := by rw [hA₃]; have : 0 ≤ m * (A₀ * B₀) := by positivity
                                linarith
    calc _ = 2 * A₀ * N' * ((p : ℝ) / P) ^ e := by ring
      _ ≤ _ := by gcongr
  -- the coefficients
  set b : ℕ → ℝ := fun r => if r = 0 then b₀ else -(2 * (m : ℝ) + 1) * b' (r - 1) with hb
  have hbs : ∀ r, b (r + 1) = -(2 * (m : ℝ) + 1) * b' r := fun r => by simp [hb]
  have hb00 : b 0 = b₀ := by simp [hb]
  have hN'P : N' * P = A₂ * N := by rw [hN', div_mul_cancel₀ _ hP0.ne']
  have hbound : ∀ r < m + 1, |b r| * (P : ℝ) ^ (2 * (m + 1) - 1 - r) ≤ Ab * N := by
    intro r hr
    have z1 : 0 ≤ 1 / c * N := by positivity
    have z2 : 0 ≤ (2 * m + 1) * (A₀ * A₂) * N := by positivity
    rcases r with _ | r
    · rw [hb00, show 2 * (m + 1) - 1 - 0 = 2 * m + 1 by omega, hAb]; linarith
    · rw [hbs, show 2 * (m + 1) - 1 - (r + 1) = 2 * m - 1 - r + 1 by omega, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * m + 1), pow_succ]
      calc _ = (2 * (m : ℝ) + 1) * (|b' r| * (P : ℝ) ^ (2 * m - 1 - r)) * P := by ring
        _ ≤ (2 * (m : ℝ) + 1) * (A₀ * N') * P := by have := hb'P r (by omega); gcongr
        _ = (2 * m + 1) * A₀ * (N' * P) := by ring
        _ = (2 * m + 1) * (A₀ * A₂) * N := by rw [hN'P]; ring
        _ ≤ _ := by rw [hAb]; linarith
  set W : ℕ → ℝ[X] := fun k => V k - comb (m + 1) b k with hW
  have hWc : ∀ k, comb (m + 1) b k = (∑ r ∈ range m, C (b (r + 1)) * Bd (r + 1) (m + 1) k) + C b₀ * Bs (m + 1) k := by
    intro k; unfold comb; rw [sum_range_succ', hb00, hBd0]
  have hLW : Lad P W W' := by
    intro p hp
    have h1 := hL p hp
    have h2 : ∀ r ∈ range m, C (2 * (p : ℝ) + 1) * ((1 - X) * (C (b' r) * Bd r m p)) =
        C (b (r + 1)) * Bd (r + 1) (m + 1) (p + 1) - X * (C (b (r + 1)) * Bd (r + 1) (m + 1) (p - 1)) := fun r _ => by
      have h3 := Bd_lad r m p (by omega)
      have hm' : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      have e1 : C (b (r + 1)) * C (-(2 * (m : ℝ) + 1)⁻¹) = C (b' r) := by
        rw [← C_mul, hbs]; congr 1; field_simp
      rw [← e1]; linear_combination C (b (r + 1)) * h3
    have h3 := sum_congr rfl h2
    rw [← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum] at h3
    simp only [hW, hW', hWc, hV₁] at h1 ⊢
    unfold comb
    linear_combination h1 - h3
  have hSW : Sol (m + 1) P W := by
    have := hV.sub_mul ((comb_sol (by omega) b).mono hmP) 1
    simpa only [one_mul] using this
  have hyy : ∀ p : ℕ, P ≤ p → ((p : ℝ) / P) * ((p : ℝ) / P) ^ e = ((p : ℝ) / P) ^ (((m + 1 : ℕ) : ℝ) - 1 / 8) := by
    intro p hp
    have : (0 : ℝ) < p := by have : (P : ℝ) ≤ p := by exact_mod_cast hp
                             linarith
    rw [← Real.rpow_one_add' (by positivity) (by rw [he]; intro h; linarith)]
    congr 1; rw [he]; push_cast; ring
  have key : ∀ (p : ℕ) (K : ℝ), P ≤ p → K * p * (A₃ * N' * ((p : ℝ) / P) ^ e) =
      K * (A₃ * A₂) * N * ((p : ℝ) / P) ^ (((m + 1 : ℕ) : ℝ) - 1 / 8) := by
    intro p K hp
    rw [← hyy p hp, hN']; field_simp
  have fin : ∀ (p : ℕ) (K : ℝ), P ≤ p → K ≤ Ab + 3 * (A₃ * A₂) + (4 + 8 * m) * (A₃ * A₂) + (1 + (m + 1) * (Ab * B₁)) →
      K * N * ((p : ℝ) / P) ^ (((m + 1 : ℕ) : ℝ) - 1 / 8) ≤
      (Ab + 3 * (A₃ * A₂) + (4 + 8 * m) * (A₃ * A₂) + (1 + (m + 1) * (Ab * B₁))) * N *
        ((p : ℝ) / P) ^ (((m + 1 : ℕ) : ℝ) - 1 / 8) := fun p K _ hK => by gcongr
  have q1 : 0 ≤ (4 + 8 * m) * (A₃ * A₂) := by positivity
  have q2 : 0 ≤ (m + 1) * (Ab * B₁) := by positivity
  have q3 : 0 ≤ A₃ * A₂ := by positivity
  refine ⟨b, fun r hr => (hbound r hr).trans (by gcongr; linarith), fun p hp => ⟨?_, ?_⟩⟩
  · change nrm ((1 - X) * W p) ≤ _
    rcases Nat.eq_or_lt_of_le hp with h0 | h0
    · subst h0
      refine le_trans ?_ (fin P (1 + (m + 1) * (Ab * B₁)) le_rfl (by linarith))
      rw [div_self hP0.ne', Real.one_rpow, mul_one, hW]
      simp only [mul_sub]
      refine (nrm_sub_le _ _).trans ?_
      have h1 := (hN P le_rfl (by omega)).1
      have h2 : nrm ((1 - X) * comb (m + 1) b P) ≤ (m + 1) * (Ab * B₁) * N := by
        refine (nrm_dif_comb _ b P).trans ?_
        have : ∀ r ∈ range (m + 1), |b r| * nrm ((1 - X) * Bd r (m + 1) P) ≤ Ab * B₁ * N := fun r hr => by
          rw [mem_range] at hr
          calc _ ≤ |b r| * (B₁ * (P : ℝ) ^ (2 * (m + 1) - 1 - r)) := by have := (hb1 r hr P hmP).1; gcongr
            _ = B₁ * (|b r| * (P : ℝ) ^ (2 * (m + 1) - 1 - r)) := by ring
            _ ≤ B₁ * (Ab * N) := by have := hbound r hr; gcongr
            _ = _ := by ring
        refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
        rw [card_range, nsmul_eq_mul]; push_cast; ring
      linarith
    · refine le_trans ?_ (fin p ((4 + 8 * m) * (A₃ * A₂)) hp (by linarith))
      have hp' : (P : ℝ) + 1 ≤ p := by exact_mod_cast h0
      have hp0 : (0 : ℝ) < p := by linarith
      have h1 := Lad.up hrW' hSW hLW h0 (by omega)
      have h2 := gT p h0
      have h3 := gA (p - 1) (by omega)
      have hc1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h4 := rpow_cmp (x := ((p - 1 : ℕ) : ℝ) / P) (y := (p : ℝ) / P) (e := e)
        (by rw [hc1]; exact div_pos (by linarith) hP0) (by rw [hc1]; exact div_le_div_of_nonneg_right (by linarith) hP0.le)
        (by rw [hc1, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hP0.le) he1
      have h5 : nrm ((1 - X) * W' (p - 1)) ≤ 2 * (A₃ * N' * ((p : ℝ) / P) ^ e) :=
        h3.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq (by ring)))
      rw [← key p _ hp]
      set Z := A₃ * N' * ((p : ℝ) / P) ^ e with hZ
      have hZ0 : 0 ≤ Z := by positivity
      calc _ ≤ 2 * ((p : ℝ) + 1) * Z + 4 * m * p * (2 * Z) := h1.trans (by gcongr)
        _ ≤ 4 * p * Z + 4 * m * p * (2 * Z) := by
            have := mul_le_mul_of_nonneg_right (by linarith : 2 * ((p : ℝ) + 1) ≤ 4 * p) hZ0
            linarith
        _ = _ := by ring
  · change nrm (W (p + 1) - X * W (p - 1)) ≤ _
    refine le_trans ?_ (fin p (3 * (A₃ * A₂)) hp (by linarith))
    have hp' : (P : ℝ) ≤ p := by exact_mod_cast hp
    rw [hLW.dstep hp, ← key p _ hp]
    have h1 := gA p hp
    have hZ0 : 0 ≤ A₃ * N' * ((p : ℝ) / P) ^ e := by positivity
    exact mul_le_mul (by linarith) h1 (nrm_nonneg _) (by positivity)

/-- **The growth at every bottom label.** -/
theorem growth_all (m : ℕ) : ∃ A, 0 < A ∧ GrowthAt m A := by
  induction m with
  | zero => exact ⟨30, by norm_num, growthAt_zero⟩
  | succ m ih => exact growthAt_succ ih

end SquareRootGrowth.Diam.First

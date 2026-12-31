/-
Proposition 8.1 with an explicit error: the cost of the transfer is `(m²/2) log N + O_m(1)`, uniformly.
-/
import SharpSlope.TailTransfer
import Mathlib.NumberTheory.Harmonic.Bounds

namespace SharpSlope

open Finset ThreeSpin

/-- Decay and relative error after `k` transfers. -/
theorem om_bounds (m : ℕ) : ∀ k ≤ m, ∃ c W M : ℝ, 0 < c ∧ c ≤ cR m ∧ 0 ≤ W ∧ 0 ≤ M ∧
    ∀ a b r : ℕ, a + 2 ≤ b → r ≤ a →
      |om b m a r k 0| ≤ W ∧ |om b m a r k 0 - 1| ≤ M * lam b m a r ∧
      (∀ i ≤ r, k * |om b m a r k i| ≤ k * (W * Real.exp (-(c * lam b m a r * i)))) ∧
      ∀ i ≤ r, k * |om b m a r k i - 1| ≤ k * (M * ((i + 1) * lam b m a r)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨cR m, 1, 0, cR_pos m, le_rfl, zero_le_one, le_rfl, fun a b r _ _ => ?_⟩
    simp [om]
  | succ K ih =>
    intro hK
    obtain ⟨c, W, M, hc, hcR, hW, hM, h⟩ := ih (by omega)
    obtain ⟨W', hW', h1⟩ := step_decay K (C := 2 * m + 10) (Λ := 2 * m + 2) (W := W) (by positivity)
      (by positivity) hc
    obtain ⟨M', hM', h2⟩ := step_error K (C := 2 * m + 10) (by positivity) hW hW' hM
    refine ⟨c / 2, W', M', by linarith, by linarith, hW', hM', fun a b r hab hr => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := h a b r hab hr
    obtain ⟨l0, l1, -⟩ := lam_bounds (m := m) hab hr (by omega)
    have R := relStep (m := m) hab hr hK
    have b1 := h1 r _ _ _ _ _ _ _ R l1 hcR a1 a3
    have ex : ∀ (c : ℝ) (i : ℕ), 0 < c → Real.exp (-(c * lam b m a r * i)) ≤ 1 := fun c i hc => by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    have b0 : ∀ i ≤ r, |zeR b m a r K i| ≤ W := fun i hi =>
      (R.zeta_decay hcR a1 a3 i hi).trans (mul_le_of_le_one_right hW (ex c i hc))
    have b0' : ∀ i ≤ r, |om b m a r (K + 1) i| ≤ W' := fun i hi =>
      (b1 i hi).trans (mul_le_of_le_one_right hW' (ex (c / 2) i (by linarith)))
    have b2 := h2 r _ _ _ _ _ _ _ R b0 b0' a2 a4
    refine ⟨b0' 0 (by omega), by simpa using b2 0 (by omega), fun i hi => ?_, fun i hi => ?_⟩
    · exact mul_le_mul_of_nonneg_left (b1 i hi) (by positivity)
    · exact mul_le_mul_of_nonneg_left (b2 i hi) (by positivity)

/-- The bounds for the transferred coefficients. -/
theorem transfer_model {m : ℕ} (hm : 1 ≤ m) : ∃ c W M : ℝ, 0 < c ∧ 0 ≤ W ∧ 0 ≤ M ∧
    ∀ a b r : ℕ, a + 2 ≤ b → r ≤ a → ∃ w : ℕ → ℝ,
      (∀ i, transfer b m a r m i = bM (m - 1) i * w i) ∧
      (∀ i ≤ r, |w i| ≤ W * Real.exp (-(c * lam b m a r * i))) ∧
      ∀ i ≤ r, |w i - 1| ≤ M * ((i + 1) * lam b m a r) := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨c, W, M, hc, -, hW, hM, h⟩ := om_bounds (K + 1) (K + 1) le_rfl
  refine ⟨c, W, M, hc, hW, hM, fun a b r hab hr => ⟨om b (K + 1) a r (K + 1), fun i => ?_, ?_⟩⟩
  · simp only [om]; exact (mul_div_cancel₀ _ (bM_pos K i).ne').symm
  · obtain ⟨-, -, a3, a4⟩ := h a b r hab hr
    have hk : (0 : ℝ) < (K + 1 : ℕ) := by positivity
    exact ⟨fun i hi => le_of_mul_le_mul_left (a3 i hi) hk,
      fun i hi => le_of_mul_le_mul_left (a4 i hi) hk⟩

/-! ### The sums -/

theorem sum_inv_sq (n : ℕ) : ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 := by
  have : ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · norm_num
      · have h0 : (0 : ℝ) < n := by exact_mod_cast hn
        have : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          rw [show 1 / (n : ℝ) - 1 / (n + 1) = 1 / (n * (n + 1)) by field_simp; ring]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
  have h : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  linarith

theorem sum_exp {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (n : ℕ) :
    ∑ i ∈ range n, L * Real.exp (-(c * L * i)) ≤ 1 / c + L := by
  have hy : 0 < c * L := mul_pos hc hL
  set q := Real.exp (-(c * L)) with hq
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; linarith
  have e : ∀ i : ℕ, Real.exp (-(c * L * i)) = q ^ i := fun i => by
    rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  simp only [e, ← mul_sum]
  have h1 : ∑ i ∈ range n, q ^ i ≤ 1 / (1 - q) := by
    rw [geom_sum_eq q1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_pos q0 n]) (by linarith)
  have h2 : 1 / (1 - q) ≤ 1 + 1 / (c * L) := by
    have h3 : q * (1 + c * L) ≤ 1 := by
      have := Real.add_one_le_exp (c * L)
      calc q * (1 + c * L) ≤ q * Real.exp (c * L) := mul_le_mul_of_nonneg_left (by linarith) q0.le
        _ = 1 := by rw [hq, ← Real.exp_add]; simp
    rw [show 1 + 1 / (c * L) = (1 + c * L) / (c * L) by field_simp; ring,
      div_le_div_iff₀ (by linarith) hy]
    linarith
  calc L * ∑ i ∈ range n, q ^ i ≤ L * (1 + 1 / (c * L)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hL.le
    _ = _ := by field_simp; ring

/-- The harmonic part of the sum. -/
theorem sum_cut {L A : ℝ} (hL : 0 < L) (hA : 1 ≤ A) {r : ℕ} (h1 : 1 ≤ A * ((r + 1) * L))
    (h2 : L ≤ A) : |∑ i ∈ range (r + 1), (if ((i : ℝ) + 1) * L ≤ 1 then 1 / ((i : ℝ) + 1) else 0) -
      Real.log (1 / L)| ≤ 1 + Real.log A := by
  set n := min (r + 1) ⌊1 / L⌋₊ with hn
  have e : ∑ i ∈ range (r + 1), (if ((i : ℝ) + 1) * L ≤ 1 then 1 / ((i : ℝ) + 1) else 0) =
      (harmonic n : ℝ) := by
    rw [← sum_filter]
    have : (range (r + 1)).filter (fun i : ℕ => ((i : ℝ) + 1) * L ≤ 1) = range n := by
      ext i
      rw [mem_filter, mem_range, mem_range, hn, lt_min_iff, ← Nat.succ_le_iff (n := ⌊1 / L⌋₊),
        Nat.le_floor_iff (by positivity), le_div_iff₀ hL]
      push_cast; rfl
    rw [this]
    unfold harmonic; push_cast; simp only [one_div]
  rw [e]
  have hA0 : 0 ≤ Real.log A := Real.log_nonneg hA
  have hN : 0 < 1 / L := by positivity
  have low := log_add_one_le_harmonic n
  have up := harmonic_le_one_add_log n
  have c1 : 1 / L ≤ A * ((n + 1 : ℕ) : ℝ) := by
    rcases min_choice (r + 1) ⌊1 / L⌋₊ with h | h
    · rw [hn, h, div_le_iff₀ hL]; push_cast
      have : 0 ≤ A * L := by positivity
      linarith
    · rw [hn, h]; push_cast
      have := (Nat.lt_floor_add_one (1 / L)).le
      have h0 : (0 : ℝ) ≤ ⌊1 / L⌋₊ + 1 := by positivity
      nlinarith
  have c2 : Real.log (1 / L) ≤ Real.log A + Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [← Real.log_mul (by linarith) (by positivity)]
    exact Real.log_le_log hN c1
  rw [abs_le]
  constructor
  · linarith
  · rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; simp only [harmonic_zero, Rat.cast_zero, zero_sub]
      have : Real.log L ≤ Real.log A := Real.log_le_log hL h2
      rw [one_div, Real.log_inv]; linarith
    · have h3 : (n : ℝ) ≤ 1 / L :=
        (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le hN.le)
      have := Real.log_le_log (by exact_mod_cast h) h3
      linarith

/-- The line of degrees is not shorter than `N`. -/
theorem lam_length {a b m r : ℕ} (hab : a + 2 ≤ b) (hm : 1 ≤ m) :
    1 ≤ 16 * ((r + 1) * lam b m a r) := by
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := by positivity
  have hb : (0 : ℝ) < b := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) ≤ r := by positivity
  unfold lam
  rw [mul_div_assoc', mul_div_assoc', le_div_iff₀ hb, one_mul]
  have h8 := abs_nonneg (2 * (r : ℝ) - (a + 1))
  set y := |2 * (r : ℝ) - (a + 1)| with hy
  have η0 : 0 ≤ √(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) := Real.sqrt_nonneg _
  rcases le_total (b : ℝ) (16 * (r + 1)) with h | h
  · have : 1 ≤ √(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := mul_nonneg (by linarith : 0 ≤ (b : ℝ) + 2 * m - (a + 1) - 1)
        (by linarith : 0 ≤ (b : ℝ) + 2 * m + (a + 1))
      linarith
    nlinarith
  · have : (b : ℝ) ≤ 16 * (√(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) + y) := by
      rcases le_total ((a : ℝ) + 1) (b / 2) with h' | h'
      · have : (b : ℝ) / 2 ≤ √(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) := by
          refine Real.le_sqrt_of_sq_le ?_
          have h3 : ((a : ℝ) + 1) ^ 2 ≤ (b / 2) ^ 2 := pow_le_pow_left₀ (by linarith) h' 2
          have h4 : (b : ℝ) ^ 2 ≤ (b + 2 * m) ^ 2 := pow_le_pow_left₀ hb.le (by linarith) 2
          nlinarith
        linarith
      · have := neg_abs_le (2 * (r : ℝ) - (a + 1))
        rw [← hy] at this
        linarith
    have h9 : 0 ≤ r * (√(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) + y) := by positivity
    linarith

/-- **Proposition 8.1 with a bounded error.** -/
theorem transfer_cost_log {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b r : ℕ, a + 2 ≤ b → r ≤ a →
    |shellCost m r (transfer b m a r m) - (m : ℝ) ^ 2 / 2 * Real.log (1 / lam b m a r)| ≤ K := by
  obtain ⟨c, W, M, hc, hW, hM, h⟩ := transfer_model hm
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hm
  set G : ℕ → ℝ := fun i => ((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1) * bM K i ^ 2 with hG
  set B : ℝ := ((K : ℝ) + 1) ^ 2 / 2 * (K + 2) with hB
  set A₁ : ℝ := ((K : ℝ) + 1) ^ 2 * (K + 2) ^ 2 with hA₁
  set A₂ : ℝ := B * (M * (W + 1)) * Real.exp c + B * W ^ 2 with hA₂
  have hB0 : 0 ≤ B := by positivity
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  have hA : (1 : ℝ) ≤ 2 * (K + 1 : ℕ) + 16 := by
    have : (0 : ℝ) ≤ (K + 1 : ℕ) := by positivity
    linarith
  refine ⟨A₁ * 2 + A₂ * (1 / c + (2 * (K + 1 : ℕ) + 2)) +
    ((K : ℝ) + 1) ^ 2 / 2 * (1 + Real.log (2 * (K + 1 : ℕ) + 16)), ?_, fun a b r hab hr => ?_⟩
  · have := Real.log_nonneg hA
    positivity
  obtain ⟨w, w1, w2, w3⟩ := h a b r hab hr
  obtain ⟨l0, l1, -⟩ := lam_bounds (m := K + 1) hab hr (by omega)
  have l2 := lam_length (m := K + 1) (r := r) hab (by omega)
  set L := lam b (K + 1) a r
  have term : ∀ i ∈ range (r + 1), |((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1) *
      transfer b (K + 1) a r (K + 1) i ^ 2 -
      ((K : ℝ) + 1) ^ 2 / 2 * (if ((i : ℝ) + 1) * L ≤ 1 then 1 / ((i : ℝ) + 1) else 0)| ≤
      A₁ * (1 / ((i : ℝ) + 1) ^ 2) + A₂ * (L * Real.exp (-(c * L * i))) := by
    intro i hi
    have hi' : i ≤ r := by rw [mem_range] at hi; omega
    obtain ⟨g1, g2⟩ := model_cost K i
    have e : ((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1) * transfer b (K + 1) a r (K + 1) i ^ 2 =
        G i * w i ^ 2 := by rw [w1 i, hG, Nat.add_sub_cancel]; ring
    rw [e]
    change G i ≤ _ at g1
    change |G i - _| ≤ _ at g2
    have G0 : 0 ≤ G i := by rw [hG]; positivity
    have x0 : (0 : ℝ) < i + 1 := by positivity
    have g1' : G i ≤ B * (1 / (i + 1)) := g1.trans (le_of_eq (by rw [hB]; ring))
    have w2' := w2 i hi'
    have w3' := w3 i hi'
    have E0 := Real.exp_pos (-(c * L * i))
    have E1 : Real.exp (-(c * L * i)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]; positivity
    set E := Real.exp (-(c * L * i)) with hE
    have wW : |w i| ≤ W := w2'.trans (mul_le_of_le_one_right hW E1)
    have r0 : 0 ≤ A₁ * (1 / ((i : ℝ) + 1) ^ 2) := by positivity
    split_ifs with hx
    · have s1 : |w i ^ 2 - 1| ≤ (M * (W + 1)) * ((i + 1) * L) := by
        rw [show w i ^ 2 - 1 = (w i - 1) * (w i + 1) by ring, abs_mul]
        have : |w i + 1| ≤ W + 1 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
        calc _ ≤ (M * ((i + 1) * L)) * (W + 1) := mul_le_mul w3' this (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have s2 : |G i * (w i ^ 2 - 1)| ≤ B * (M * (W + 1)) * L := by
        rw [abs_mul, abs_of_nonneg G0]
        calc _ ≤ (B * (1 / (i + 1))) * ((M * (W + 1)) * ((i + 1) * L)) :=
              mul_le_mul g1' s1 (abs_nonneg _) (by positivity)
          _ = _ := by field_simp
      have s3 : 1 ≤ Real.exp c * E := by
        rw [hE, ← Real.exp_add, Real.one_le_exp_iff]
        have : c * (L * i) ≤ c * 1 := mul_le_mul_of_nonneg_left (by linarith) hc.le
        linarith
      have s4 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ B * (M * (W + 1)) * L)
      have s5 : 0 ≤ B * W ^ 2 * (L * E) := by positivity
      have s6 : ((K : ℝ) + 1) ^ 2 / 2 * (1 / (i + 1)) = (K + 1) ^ 2 / 2 / (i + 1) := by ring
      have s7 : ((K : ℝ) + 1) ^ 2 * (K + 2) ^ 2 / (i + 1) ^ 2 = A₁ * (1 / (i + 1) ^ 2) := by
        rw [hA₁]; ring
      rw [s7] at g2
      rw [s6, show G i * w i ^ 2 - ((K : ℝ) + 1) ^ 2 / 2 / (i + 1) =
        (G i - (K + 1) ^ 2 / 2 / (i + 1)) + G i * (w i ^ 2 - 1) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [hA₂]; linarith
    · rw [mul_zero, sub_zero, abs_of_nonneg (by positivity)]
      have hx' : 1 / ((i : ℝ) + 1) ≤ L := by rw [div_le_iff₀ x0]; linarith
      have s1 : w i ^ 2 ≤ W ^ 2 * E := by
        rw [← sq_abs]
        calc |w i| ^ 2 ≤ (W * E) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) w2' 2
          _ = W ^ 2 * E * E := by ring
          _ ≤ W ^ 2 * E * 1 := mul_le_mul_of_nonneg_left E1 (by positivity)
          _ = _ := mul_one _
      have s2 : G i * w i ^ 2 ≤ (B * L) * (W ^ 2 * E) :=
        mul_le_mul (g1'.trans (mul_le_mul_of_nonneg_left hx' hB0)) s1 (sq_nonneg _) (by positivity)
      have s5 : 0 ≤ B * (M * (W + 1)) * Real.exp c * (L * E) := by positivity
      rw [hA₂]; linarith
  have total := (abs_sum_le_sum_abs _ _).trans (sum_le_sum term)
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at total
  have t1 := mul_le_mul_of_nonneg_left (sum_inv_sq (r + 1)) hA₁0
  have t2 := mul_le_mul_of_nonneg_left (sum_exp hc l0 (r + 1)) hA₂0
  have l3 : (1 : ℝ) ≤ (2 * (K + 1 : ℕ) + 16) * ((r + 1) * L) := by
    have : (0 : ℝ) ≤ 2 * (K + 1 : ℕ) * ((r + 1) * L) := by positivity
    linarith
  have t3 := mul_le_mul_of_nonneg_left (sum_cut l0 hA (r := r) l3 (by linarith)) (by positivity : 0 ≤ ((K : ℝ) + 1) ^ 2 / 2)
  have t4 := mul_le_mul_of_nonneg_left l1 hA₂0
  unfold shellCost
  rw [← abs_of_nonneg (by positivity : 0 ≤ ((K : ℝ) + 1) ^ 2 / 2), ← abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((K : ℝ) + 1) ^ 2 / 2)] at t3
  have e : (((K + 1 : ℕ) : ℝ)) ^ 2 / 2 = ((K : ℝ) + 1) ^ 2 / 2 := by push_cast; ring
  rw [e]
  refine le_trans ?_ (add_le_add (total.trans (add_le_add t1 (t2.trans ?_))) t3)
  · refine le_trans (le_of_eq ?_) (abs_add_le _ _)
    congr 1; ring
  · rw [mul_add, mul_add]; exact add_le_add le_rfl t4

theorem tailN_eq (b m a r : ℕ) :
    (b : ℝ) / (√(((b : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) + |2 * (r : ℝ) - (a + 1)|) =
      1 / lam b m a r := by
  unfold lam; rw [one_div_div]

end SharpSlope

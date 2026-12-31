/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 3.1: the second half of (3.3), the comparison
with a relative error `O(i/N)` for `i ≤ N`.
-/
import LowerDegrees.FirstCompare

namespace LowerDegrees

open Finset

section
variable {b m a r : ℕ}

theorem fstU_near (hm : 1 ≤ m) (hab : a + 2 ≤ b) {d : ℕ} (hd : d ≤ r) :
    fstU b m a (r - d) ≤ 3 * (firstDen b m a r / b) ^ 2 + 8 * (d : ℝ) ^ 2 / (b : ℝ) ^ 2 := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have β0 : (0 : ℝ) < (b : ℝ) + m + 1 := by positivity
  have η := (first_eta (m := m) hab).2
  have η0 := Real.sqrt_nonneg (((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2)
  obtain ⟨x, hx⟩ : ∃ x, x = √(((b : ℝ) + 2 * m) ^ 2 - ((a : ℝ) + 1) ^ 2) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = |2 * (r : ℝ) - (a + 1)| := ⟨_, rfl⟩
  have y0 : 0 ≤ y := hy ▸ abs_nonneg _
  have y2 : y ^ 2 = (2 * (r : ℝ) - (a + 1)) ^ 2 := by rw [hy, sq_abs]
  have eΔ : firstDen b m a r = x + y := by rw [hx, hy]; rfl
  rw [← hx] at η η0
  have cd : ((r - d : ℕ) : ℝ) = r - d := Nat.cast_sub hd
  have num : ((b : ℝ) + m + 1) ^ 2 - ((a : ℝ) + 1) ^ 2 + (2 * ((r - d : ℕ) : ℝ) - (a + 1)) ^ 2 ≤
      3 * firstDen b m a r ^ 2 + 8 * (d : ℝ) ^ 2 := by
    rw [cd, eΔ]
    nlinarith [sq_nonneg (2 * (r : ℝ) - (a + 1) + 2 * d), mul_nonneg η0 y0]
  unfold fstU
  calc _ ≤ (3 * firstDen b m a r ^ 2 + 8 * (d : ℝ) ^ 2) / (b : ℝ) ^ 2 := by
        refine div_le_div₀ (by positivity) num (by positivity) (pow_le_pow_left₀ b0.le (by linarith) 2)
    _ = _ := by field_simp

/-- The supersolution for the vertical ratios. -/
noncomputable def fstΦ (b : ℕ) (ρ : ℝ) (d : ℕ) : ℝ := 3 * ρ + 16 * (1 / ρ) * ((d : ℝ) + 4 / ρ) ^ 2 / (b : ℝ) ^ 2

theorem fstY_near (hm : 1 ≤ m) (hab : a + 2 ≤ b) (hr : r ≤ a) {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    (hs : firstDen b m a r / b ≤ 1 - s ^ 2) {j : ℕ} (hj : j ≤ r) :
    fstY b m a s j ≤ 1 / s + fstΦ b (firstDen b m a r / b) (r - j) := by
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have ρ0 : 0 < firstDen b m a r / b := div_pos (firstDen_pos hab r) b0
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = firstDen b m a r / b := ⟨_, rfl⟩
  have U0 : fstU b m a 0 = 1 := by
    unfold fstU
    rw [div_eq_one_iff_eq (by positivity)]; push_cast; ring
  refine fstY_high (U := fstU b m a) (Φ := fstΦ b (firstDen b m a r / b)) h0 h1.le (fun j hj => fstU_bounds hab (by omega)) U0
    (fun d => by unfold fstΦ; positivity) (fun d hd => ?_) j hj
  have u := fstU_near (m := m) hm hab hd
  rw [← hρ] at u hs ρ0 ⊢
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = d + 4 / ρ := ⟨_, rfl⟩
  have x1 : 4 ≤ ρ * (x + 1) := by
    rw [hx]
    have : ρ * (4 / ρ) = 4 := by field_simp
    have : 0 ≤ ρ * ((d : ℝ) + 1) := by positivity
    linarith
  have dx : (d : ℝ) ≤ x := by rw [hx]; have : 0 ≤ 4 / ρ := by positivity
                              linarith
  have x0 : 0 ≤ x := (Nat.cast_nonneg d).trans dx
  have e1 : fstΦ b ρ d = 3 * ρ + 16 * (1 / ρ) * x ^ 2 / (b : ℝ) ^ 2 := by rw [hx]; rfl
  have e2 : fstΦ b ρ (d + 1) = 3 * ρ + 16 * (1 / ρ) * (x + 1) ^ 2 / (b : ℝ) ^ 2 := by
    unfold fstΦ; rw [hx]; push_cast; ring_nf
  have p2 : 0 ≤ fstΦ b ρ (d + 1) := by unfold fstΦ; positivity
  have t := mul_le_mul_of_nonneg_right (by linarith : s ^ 2 ≤ 1 - ρ) p2
  have k : 8 * (d : ℝ) ^ 2 / (b : ℝ) ^ 2 + (1 - ρ) * (16 * (1 / ρ) * (x + 1) ^ 2 / (b : ℝ) ^ 2) ≤
      16 * (1 / ρ) * x ^ 2 / (b : ℝ) ^ 2 := by
    have num : 8 * (d : ℝ) ^ 2 + (1 - ρ) * (16 * (1 / ρ) * (x + 1) ^ 2) ≤ 16 * (1 / ρ) * x ^ 2 := by
      have e : (1 - ρ) * (16 * (1 / ρ) * (x + 1) ^ 2) = 16 * (1 / ρ) * (x + 1) ^ 2 - 16 * (x + 1) ^ 2 := by
        field_simp
      have g : 1 / ρ * ((x + 1) ^ 2 - x ^ 2) ≤ (x + 1) ^ 2 / 2 := by
        rw [one_div, inv_mul_le_iff₀ ρ0]
        nlinarith [mul_le_mul_of_nonneg_right x1 (by linarith : 0 ≤ x + 1)]
      have d2 : (d : ℝ) ^ 2 ≤ (x + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) 2
      rw [e]; linarith
    calc _ = (8 * (d : ℝ) ^ 2 + (1 - ρ) * (16 * (1 / ρ) * (x + 1) ^ 2)) / (b : ℝ) ^ 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right num (by positivity)
  rw [e2] at t ⊢
  rw [e1]
  linarith

theorem first_exp_one {x C : ℝ} (hx : 0 ≤ x) (hC : x ≤ C) : Real.exp x ≤ 1 + x * Real.exp C := by
  have h := Real.add_one_le_exp (-x)
  have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  have h3 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hC) hx
  linarith

set_option maxHeartbeats 800000 in
/-- **(3.3), second half**: `H_i = H_i° (1 + O(i/N))` for `i ≤ N`. -/
theorem fst_local (hm : 1 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (b a r i : ℕ) (s : ℝ), a + 2 ≤ b → r ≤ a → 0 < s → s < 1 →
    C * (firstDen b m a r / b) ≤ 1 → firstDen b m a r / b ≤ 1 - s ^ 2 → i ≤ r →
    firstDen b m a r / b * i ≤ 1 →
    (1 - C * (firstDen b m a r / b * i)) * fstHo m s i ≤ fstH b m a r s i ∧
      fstH b m a r s i ≤ (1 + C * (firstDen b m a r / b * i)) * fstHo m s i := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 3 * (m + 1) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  refine ⟨414 + v * Real.exp v, by positivity, fun b a r i s hab hr h0 h1 hC hs hi hiN => ?_⟩
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have Δ0 := firstDen_pos (m := m) hab r
  have ρ0 : 0 < firstDen b m a r / b := div_pos Δ0 b0
  have hρb : 1 / (b : ℝ) ≤ (firstDen b m a r / b) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ b0 (by positivity)]
    nlinarith [firstDen_sq (m := m) hab r]
  have near := fun d (hd : d ≤ r) => fstU_near (m := m) hm hab hd
  have Yn := fun j (hj : j ≤ r) => fstY_near (m := m) hm hab hr h0 h1 hs hj
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = firstDen b m a r / b := ⟨_, rfl⟩
  rw [← hρ] at ρ0 hρb near Yn hC hs hiN ⊢
  have ve : 0 ≤ v * Real.exp v := by positivity
  have ρ1 : 414 * ρ ≤ 1 := by nlinarith
  have ρv : v * ρ ≤ 1 := by
    have : v * 1 ≤ v * Real.exp v := mul_le_mul_of_nonneg_left (Real.one_le_exp v0) v0
    nlinarith
  have i0 : 0 < 1 / s := by positivity
  have i1 : 1 ≤ 1 / s := by rw [le_div_iff₀ h0]; linarith
  have es : s * (1 / s) = 1 := mul_one_div_cancel h0.ne'
  have hb2 : 1 / (b : ℝ) ^ 2 ≤ ρ ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hρb 2
    calc _ = (1 / (b : ℝ)) ^ 2 := by ring
      _ ≤ _ := this.trans (le_of_eq (by ring))
  -- bounds for `k < i`
  have ki : ∀ k < i, ρ * ((k : ℝ) + 1) ≤ 1 := fun k hk => by
    have : (k : ℝ) + 1 ≤ i := by exact_mod_cast hk
    exact (mul_le_mul_of_nonneg_left this ρ0.le).trans hiN
  -- the two parts of each factor
  have A : ∀ k < i, 1 ≤ fstX b m s k / (fstXo m s k * s * √(1 - fstu b m (k + 1))) * s ∧
      fstX b m s k / (fstXo m s k * s * √(1 - fstu b m (k + 1))) * s ≤ Real.exp (v * ρ) := by
    intro k hk
    obtain ⟨u0, u1⟩ := fstu_bounds (b := b) (m := m) (j := k + 1) (by omega)
    obtain ⟨x0, x1⟩ := fstX_bounds (b := b) hm h0 h1.le (by omega : k < b)
    have X0 := fstXo_low hm h0 h1.le k
    have Xp : 0 < fstXo m s k := by linarith
    have q := Real.sqrt_pos.2 (by linarith : 0 < 1 - fstu b m (k + 1))
    have q1 : √(1 - fstu b m (k + 1)) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have e : fstX b m s k / (fstXo m s k * s * √(1 - fstu b m (k + 1))) * s =
        fstX b m s k / fstXo m s k * (1 / √(1 - fstu b m (k + 1))) := by field_simp
    rw [e]
    have r1 : 1 ≤ fstX b m s k / fstXo m s k := (one_le_div Xp).2 x0
    have r2 : 1 ≤ 1 / √(1 - fstu b m (k + 1)) := (one_le_div q).2 q1
    refine ⟨by nlinarith, ?_⟩
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (((k + 1 : ℕ) : ℝ) + m) / ((b : ℝ) + m + 1) := ⟨_, rfl⟩
    have w0 : 0 ≤ w := by rw [hw]; positivity
    have uw : fstu b m (k + 1) = w ^ 2 := by rw [hw]; rfl
    have wρ : w ≤ (m + 1) * ρ := by
      have a1 : w ≤ (((k : ℝ) + 1) + m) * (1 / b) := by
        rw [hw, mul_one_div]; push_cast
        exact div_le_div_of_nonneg_left (by positivity) b0 (by linarith)
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have a2 : ((k : ℝ) + 1) + m ≤ (m + 1) * ((k : ℝ) + 1) := by nlinarith
      have a3 := mul_le_mul_of_nonneg_left (ki k hk) (by positivity : 0 ≤ (m + 1) * ρ)
      calc w ≤ ((m + 1) * ((k : ℝ) + 1)) * ρ ^ 2 := a1.trans (mul_le_mul a2 hρb (by positivity) (by positivity))
        _ = (m + 1) * ρ * (ρ * (k + 1)) := by ring
        _ ≤ _ := by linarith
    have w3 : 3 * w ≤ v * ρ := by rw [hv]; linarith
    have w2 : w ≤ 1 / 3 := by linarith
    have f1 : fstX b m s k / fstXo m s k ≤ 1 + w := by
      rw [div_le_iff₀ Xp]
      have := fstF_sqrt h0 h1.le u0
      rw [uw, Real.sqrt_sq w0] at this
      rw [uw] at x1
      nlinarith [mul_nonneg w0 (by linarith : 0 ≤ fstXo m s k - 1)]
    have f2 : 1 / √(1 - fstu b m (k + 1)) ≤ 1 + w := by
      rw [div_le_iff₀ q, uw]
      have : 1 - w ^ 2 ≤ √(1 - w ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg w])
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 + w), mul_nonneg w0 (by nlinarith : 0 ≤ 1 - w - w ^ 2)]
    have f3 := mul_le_mul f1 f2 (by positivity) (by linarith)
    refine f3.trans (le_trans ?_ ((Real.add_one_le_exp (3 * w)).trans (Real.exp_le_exp.2 w3)))
    nlinarith
  have B : ∀ k < i, 1 - 414 * ρ ≤ √(1 - fstU b m a (r - k)) / fstY b m a s (r - k - 1) * (1 / s) ∧
      √(1 - fstU b m a (r - k)) / fstY b m a s (r - k - 1) * (1 / s) ≤ 1 := by
    intro k hk
    obtain ⟨U0, U1⟩ := fstU_bounds (m := m) hab (by omega : r - k ≤ a + 1)
    have Y0 := fstY_low (m := m) hab h0 h1.le (by omega : r - k - 1 ≤ a + 1)
    have Yp : 0 < fstY b m a s (r - k - 1) := by linarith
    have q1 : √(1 - fstU b m a (r - k)) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
    have q0 := Real.sqrt_nonneg (1 - fstU b m a (r - k))
    have q2 : 1 - fstU b m a (r - k) ≤ √(1 - fstU b m a (r - k)) := Real.le_sqrt_of_sq_le (by nlinarith)
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have kk := ki k hk
    constructor
    · have y1 := Yn (r - k - 1) (by omega)
      rw [show r - (r - k - 1) = k + 1 by omega] at y1
      have u1 := near k (by omega)
      have Ub : fstU b m a (r - k) ≤ 11 * ρ := by
        have a1 : 8 * (k : ℝ) ^ 2 / (b : ℝ) ^ 2 ≤ 8 * ρ ^ 2 := by
          have a2 : (ρ * k) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
          calc _ = 8 * (k : ℝ) ^ 2 * (1 / (b : ℝ) ^ 2) := by ring
            _ ≤ 8 * (k : ℝ) ^ 2 * ρ ^ 4 := mul_le_mul_of_nonneg_left hb2 (by positivity)
            _ = 8 * ρ ^ 2 * (ρ * k) ^ 2 := by ring
            _ ≤ 8 * ρ ^ 2 * 1 := mul_le_mul_of_nonneg_left a2 (by positivity)
            _ = _ := by ring
        nlinarith
      have Φb : fstΦ b ρ (k + 1) ≤ 403 * ρ := by
        unfold fstΦ
        have a2 : (((k + 1 : ℕ) : ℝ) + 4 / ρ) ^ 2 ≤ (5 / ρ) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          have : ((k + 1 : ℕ) : ℝ) ≤ 1 / ρ := by rw [le_div_iff₀ ρ0]; push_cast; linarith
          calc _ ≤ 1 / ρ + 4 / ρ := by linarith
            _ = _ := by ring
        calc _ ≤ 3 * ρ + 16 * (1 / ρ) * (5 / ρ) ^ 2 * (1 / (b : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 16 * (1 / ρ) * (1 / (b : ℝ) ^ 2))
              have e1 : 16 * (1 / ρ) * (((k + 1 : ℕ) : ℝ) + 4 / ρ) ^ 2 / (b : ℝ) ^ 2 =
                16 * (1 / ρ) * (1 / (b : ℝ) ^ 2) * (((k + 1 : ℕ) : ℝ) + 4 / ρ) ^ 2 := by ring
              rw [e1]; linarith
          _ ≤ 3 * ρ + 16 * (1 / ρ) * (5 / ρ) ^ 2 * ρ ^ 4 := by gcongr
          _ = _ := by field_simp; ring
      have Φ0 : 0 ≤ fstΦ b ρ (k + 1) := by unfold fstΦ; positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ Yp]
      obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = fstΦ b ρ (k + 1) := ⟨_, rfl⟩
      rw [← hΦ] at y1 Φb Φ0
      have z1 : (1 - 414 * ρ) * fstY b m a s (r - k - 1) ≤ (1 - 414 * ρ) * (1 / s + Φ) :=
        mul_le_mul_of_nonneg_left y1 (by linarith)
      have z2 : (1 - 11 * ρ) * (1 / s) ≤ √(1 - fstU b m a (r - k)) * (1 / s) :=
        mul_le_mul_of_nonneg_right (by linarith) i0.le
      have z3 : 403 * ρ * 1 ≤ 403 * ρ * (1 / s) := mul_le_mul_of_nonneg_left i1 (by positivity)
      have z4 : (1 - 414 * ρ) * Φ ≤ 1 * Φ := mul_le_mul_of_nonneg_right (by linarith) Φ0
      linarith
    · rw [div_mul_eq_mul_div, div_le_one Yp]
      nlinarith
  have hog := fstHo_pos hm h0 h1.le i
  have fe : fstH b m a r s i = fstHo m s i * ∏ k ∈ range i,
      ((fstX b m s k / (fstXo m s k * s * √(1 - fstu b m (k + 1))) * s) *
        (√(1 - fstU b m a (r - k)) / fstY b m a s (r - k - 1) * (1 / s))) := by
    unfold fstH fstHo
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [fst_factor hm h0 h1.le]
    congr 1
    linear_combination -(fstX b m s k / (fstXo m s k * s * √(1 - fstu b m (k + 1))) *
      (√(1 - fstU b m a (r - k)) / fstY b m a s (r - k - 1))) * es
  have hx0 : 0 ≤ ρ * i := by positivity
  have low : 1 - (414 + v * Real.exp v) * (ρ * i) ≤ ∏ k ∈ range i,
      ((fstX b m s k / (fstXo m s k * s * √(1 - fstu b m (k + 1))) * s) *
        (√(1 - fstU b m a (r - k)) / fstY b m a s (r - k - 1) * (1 / s))) := by
    have b1 := one_add_mul_le_pow (by linarith : -2 ≤ -(414 * ρ)) i
    have b2 : (1 + -(414 * ρ)) ^ i ≤ ∏ k ∈ range i,
        ((fstX b m s k / (fstXo m s k * s * √(1 - fstu b m (k + 1))) * s) *
          (√(1 - fstU b m a (r - k)) / fstY b m a s (r - k - 1) * (1 / s))) := by
      rw [← card_range i, ← prod_const, card_range]
      refine first_prod_le (fun k _ => by linarith) fun k hk => ?_
      obtain ⟨p1, -⟩ := A k (mem_range.1 hk)
      obtain ⟨p2, -⟩ := B k (mem_range.1 hk)
      nlinarith
    have : 0 ≤ v * Real.exp v * (ρ * i) := by positivity
    linarith
  have high : ∏ k ∈ range i,
      ((fstX b m s k / (fstXo m s k * s * √(1 - fstu b m (k + 1))) * s) *
        (√(1 - fstU b m a (r - k)) / fstY b m a s (r - k - 1) * (1 / s))) ≤
      1 + (414 + v * Real.exp v) * (ρ * i) := by
    have b2 : ∏ k ∈ range i,
        ((fstX b m s k / (fstXo m s k * s * √(1 - fstu b m (k + 1))) * s) *
          (√(1 - fstU b m a (r - k)) / fstY b m a s (r - k - 1) * (1 / s))) ≤ Real.exp (v * ρ) ^ i := by
      rw [← card_range i, ← prod_const, card_range]
      refine first_prod_le (fun k hk => ?_) fun k hk => ?_
      · obtain ⟨p1, -⟩ := A k (mem_range.1 hk)
        obtain ⟨p2, -⟩ := B k (mem_range.1 hk)
        exact mul_nonneg (by linarith) (by linarith)
      · obtain ⟨p1, p3⟩ := A k (mem_range.1 hk)
        obtain ⟨-, p4⟩ := B k (mem_range.1 hk)
        exact (mul_le_of_le_one_right (by linarith) p4).trans p3
    rw [← Real.exp_nat_mul] at b2
    have b3 := first_exp_one (by positivity : 0 ≤ (i : ℝ) * (v * ρ)) (C := v) (by nlinarith)
    have : 0 ≤ ρ * i := hx0
    linarith
  rw [fe]
  constructor
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left low hog.le
  · rw [mul_comm (1 + _)]; exact mul_le_mul_of_nonneg_left high hog.le

end

end LowerDegrees

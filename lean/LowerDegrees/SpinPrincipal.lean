/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): the second
bound of (7.6) in the node basis. For `Δ ≥ b + 1`, `Δ ≤ M (b + 1)` and any node `v`,
`|∑_{k ≠ v} g_k h_k / (k - v)| ≤ C_M √E(g) √E(h) / (b + 1)`.
-/
import LowerDegrees.SpinHardy
import ThreeSpin.InverseBasis

namespace LowerDegrees

open Finset

theorem spin_sum_inv_sqrt (n : ℕ) : ∑ j ∈ range n, 1 / √((j : ℝ) + 1) ≤ 2 * √n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have p := Real.sqrt_pos.2 (by linarith : (0 : ℝ) < n + 1)
    have q1 := Real.sq_sqrt h1
    have q2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n + 1)
    have : 1 / √((n : ℝ) + 1) ≤ 2 * √((n : ℝ) + 1) - 2 * √n := by
      rw [div_le_iff₀ p]; nlinarith [sq_nonneg (√((n : ℝ) + 1) - √n)]
    push_cast; linarith

variable {b : ℕ} {Δ M : ℝ} {g h : ℕ → ℝ}

/-- The difference of `g` at two nodes at the distance `j` from `v`. -/
theorem spin_near_diff (hΔ : (b : ℝ) + 1 ≤ Δ) (hM : Δ ≤ M * (b + 1)) {v j : ℕ} (hv : v ≤ b) (hj : 1 ≤ j)
    (hjd : 2 * j ≤ spinD b v) : |g (v + j) - g (v - j)| ≤
      √(spinE b Δ g) * ((3 + 4 * √M) / √(b + 1) * √(j / spinD b v)) := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hΔ0 : 0 < Δ := by linarith
  have hd := spinD_pos hv
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  have hM0 : 0 ≤ M := by
    by_contra hc
    push Not at hc
    nlinarith
  have hjr : 2 * (j : ℝ) ≤ spinD b v := by exact_mod_cast hjd
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hdd : spinD b v ≤ v + 1 ∧ spinD b v ≤ b + 1 - v := by unfold spinD; omega
  set d : ℝ := (spinD b v : ℝ) with hdef
  set lam : ℝ := d * (b + 1) / 4 with hlam
  have hl : 0 < lam := by positivity
  have h1 := spinE_diff (b := b) (g := g) hΔ0 hl (k := v - j) (n := 2 * j) (by omega) fun i h1 h2 => by
    have e1 : d ≤ 2 * ((i : ℝ) + 1) := by
      have : spinD b v ≤ 2 * (i + 1) := by omega
      rw [hdef]; exact_mod_cast this
    have e2 : d ≤ 2 * ((b : ℝ) - i) := by
      have : spinD b v + 2 * i ≤ 2 * b := by omega
      have : d + 2 * (i : ℝ) ≤ 2 * b := by rw [hdef]; exact_mod_cast this
      linarith
    unfold spinA
    rw [hlam]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * ((i : ℝ) + 1) - d) (by linarith : 0 ≤ 2 * ((b : ℝ) - i) - d),
      mul_nonneg hd.le (by linarith : 0 ≤ (b : ℝ) + 1 - d)]
  rw [show v - j + 2 * j = v + j by omega] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  set t := √((j : ℝ) / d) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = j / d := Real.sq_sqrt (by positivity)
  have ht1 : t ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_
    rw [div_le_one hd]; linarith
  have s0 := Real.sqrt_pos.2 hb1
  have s1 := Real.sq_sqrt hb1.le
  have k1 : √((2 * j : ℕ) : ℝ) / √lam ≤ 3 / √((b : ℝ) + 1) * t := by
    rw [← Real.sqrt_div (Nat.cast_nonneg _)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, div_pow, s1, ht2, hlam]
    push_cast
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (j : ℝ) * (d * ((b : ℝ) + 1)) := by positivity
    linarith
  have k2 : ((2 * j : ℕ) : ℝ) * √Δ / (2 * lam) ≤ 4 * √M / √((b : ℝ) + 1) * t := by
    have h3 : √Δ ≤ √M * √((b : ℝ) + 1) := by
      rw [← Real.sqrt_mul hM0]; exact Real.sqrt_le_sqrt hM
    calc ((2 * j : ℕ) : ℝ) * √Δ / (2 * lam) ≤ ((2 * j : ℕ) : ℝ) * (√M * √((b : ℝ) + 1)) / (2 * lam) := by gcongr
      _ = 4 * √M / √((b : ℝ) + 1) * t ^ 2 := by
          rw [ht2, hlam]; push_cast
          field_simp
          rw [s1]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith
  calc _ ≤ 3 / √((b : ℝ) + 1) * t + 4 * √M / √((b : ℝ) + 1) * t := add_le_add k1 k2
    _ = _ := by ring

theorem spin_principal (hΔ : (b : ℝ) + 1 ≤ Δ) (hM : Δ ≤ M * (b + 1)) {v : ℕ} (hv : v ≤ b) :
    |∑ k ∈ (range (b + 1)).erase v, g k * h k / ((k : ℝ) - v)| ≤
      (30 + 16 * √M) / (b + 1) * (√(spinE b Δ g) * √(spinE b Δ h)) := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hΔ0 : 0 < Δ := by linarith
  have hd := spinD_pos hv
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  set G := √(spinE b Δ g) with hG
  set H := √(spinE b Δ h) with hH
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hH0 : 0 ≤ H := Real.sqrt_nonneg _
  have hG2 : G ^ 2 = spinE b Δ g := Real.sq_sqrt (spinE_nonneg hΔ0.le)
  have hH2 : H ^ 2 = spinE b Δ h := Real.sq_sqrt (spinE_nonneg hΔ0.le)
  set d := spinD b v with hdd
  have hd' : d ≤ v + 1 ∧ d ≤ b + 1 - v := by rw [hdd]; unfold spinD; omega
  set J := d / 2 with hJ
  have hJv : J ≤ v := by omega
  have hJb : J ≤ b - v := by omega
  set C := 3 + 4 * √M with hC
  have hC0 : 0 ≤ C := by positivity
  -- the sup bounds
  have supg : ∀ k ≤ b, |g k| ≤ G / √((b : ℝ) + 1) := fun k hk => by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hb1)]
    refine (sq_le_sq₀ (by positivity) hG0).1 ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt hb1.le, hG2]
    refine le_trans ?_ (spinE_sup hΔ0 hk)
    rw [mul_comm]; gcongr
  have suph : ∀ k ≤ b, |h k| ≤ H / √((b : ℝ) + 1) := fun k hk => by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hb1)]
    refine (sq_le_sq₀ (by positivity) hH0).1 ?_
    rw [mul_pow, sq_abs, Real.sq_sqrt hb1.le, hH2]
    refine le_trans ?_ (spinE_sup hΔ0 hk)
    rw [mul_comm]; gcongr
  -- the two sides
  have hsplit := sum_erase_sides' (by omega : v < b + 1) fun k => g k * h k / ((k : ℝ) - v)
  rw [hsplit, show b + 1 - 1 - v = b - v by omega,
    ← sum_range_add_sum_Ico _ hJv, ← sum_range_add_sum_Ico _ hJb]
  -- the near part
  have near : |∑ j ∈ range J, g (v - 1 - j) * h (v - 1 - j) / (((v - 1 - j : ℕ) : ℝ) - v) +
      ∑ j ∈ range J, g (v + 1 + j) * h (v + 1 + j) / (((v + 1 + j : ℕ) : ℝ) - v)| ≤
        4 * C / (b + 1) * (G * H) := by
    rw [← sum_add_distrib]
    have t : ∀ j ∈ range J, |g (v - 1 - j) * h (v - 1 - j) / (((v - 1 - j : ℕ) : ℝ) - v) +
        g (v + 1 + j) * h (v + 1 + j) / (((v + 1 + j : ℕ) : ℝ) - v)| ≤
          2 * C / (b + 1) * (G * H) / √d * (1 / √((j : ℝ) + 1)) := fun j hj => by
      have hj' := mem_range.1 hj
      have e1 : ((v - 1 - j : ℕ) : ℝ) - v = -((j : ℝ) + 1) := by
        rw [show v - 1 - j = v - (1 + j) by omega, Nat.cast_sub (by omega)]; push_cast; ring
      have e2 : ((v + 1 + j : ℕ) : ℝ) - v = (j : ℝ) + 1 := by push_cast; ring
      have d1 := spin_near_diff (g := g) hΔ hM hv (j := j + 1) (by omega) (by omega)
      have d2 := spin_near_diff (g := h) hΔ hM hv (j := j + 1) (by omega) (by omega)
      rw [show v + (j + 1) = v + 1 + j by omega, show v - (j + 1) = v - 1 - j by omega] at d1 d2
      have u1 := supg (v - 1 - j) (by omega)
      have u2 := suph (v + 1 + j) (by omega)
      rw [e1, e2]
      have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      set x := g (v - 1 - j)
      set x' := g (v + 1 + j)
      set y := h (v - 1 - j)
      set y' := h (v + 1 + j)
      have e3 : x * y / -((j : ℝ) + 1) + x' * y' / ((j : ℝ) + 1) =
          ((x' - x) * y' + x * (y' - y)) / ((j : ℝ) + 1) := by field_simp; ring
      rw [e3, abs_div, abs_of_pos hj0, div_le_iff₀ hj0]
      set s := √((b : ℝ) + 1)
      have hs : 0 < s := Real.sqrt_pos.2 hb1
      have hs2 : s ^ 2 = b + 1 := Real.sq_sqrt hb1.le
      set τ := √(((j + 1 : ℕ) : ℝ) / d) with hτ
      have hτ0 : 0 ≤ τ := Real.sqrt_nonneg _
      have hτe : τ = ((j : ℝ) + 1) / (√d * √((j : ℝ) + 1)) := by
        rw [hτ, Real.sqrt_div (Nat.cast_nonneg _)]
        push_cast
        have q := Real.sq_sqrt hj0.le
        have := Real.sqrt_pos.2 hj0
        have := Real.sqrt_pos.2 hd
        field_simp
        linarith
      calc |(x' - x) * y' + x * (y' - y)| ≤ |x' - x| * |y'| + |x| * |y' - y| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ G * (C / s * τ) * (H / s) + G / s * (H * (C / s * τ)) := by gcongr
        _ = 2 * C / s ^ 2 * (G * H) * τ := by field_simp; ring
        _ = _ := by rw [hs2, hτe]; field_simp
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum t).trans ?_)
    rw [← mul_sum]
    have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd
    have h1 : ∑ j ∈ range J, 1 / √((j : ℝ) + 1) ≤ 2 * √(d : ℝ) := by
      refine (spin_sum_inv_sqrt J).trans ?_
      have : (J : ℝ) ≤ d := by exact_mod_cast (by omega : J ≤ d)
      gcongr
    calc _ ≤ 2 * C / (b + 1) * (G * H) / √d * (2 * √(d : ℝ)) := by gcongr
      _ = _ := by field_simp; ring
  -- the far part
  set F : ℕ → ℝ := fun k => 3 * (|g k| * |h k| / spinD b k) with hF
  have hF0 : ∀ k, 0 ≤ F k := fun k => by rw [hF]; positivity
  have pt : ∀ k ≤ b, (k + J + 1 ≤ v ∨ v + J + 1 ≤ k) → |g k * h k / ((k : ℝ) - v)| ≤ F k := fun k hk hh => by
    have hdk := spinD_pos hk
    have h1 : (spinD b k : ℝ) ≤ 3 * |(k : ℝ) - v| := by
      rcases hh with hh | hh
      · have : spinD b k + 3 * k ≤ 3 * v := by unfold spinD at hdd ⊢; omega
        have : (spinD b k : ℝ) + 3 * k ≤ 3 * v := by exact_mod_cast this
        have := neg_abs_le ((k : ℝ) - v)
        linarith
      · have : spinD b k + 3 * v ≤ 3 * k := by unfold spinD at hdd ⊢; omega
        have : (spinD b k : ℝ) + 3 * v ≤ 3 * k := by exact_mod_cast this
        have := le_abs_self ((k : ℝ) - v)
        linarith
    have h2 : 0 < |(k : ℝ) - v| := by linarith
    rw [abs_div, abs_mul, hF]
    dsimp only
    rw [mul_div_assoc', div_le_div_iff₀ h2 hdk]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (g k)) (abs_nonneg (h k)))
    linarith
  have far : |∑ j ∈ Ico J v, g (v - 1 - j) * h (v - 1 - j) / (((v - 1 - j : ℕ) : ℝ) - v)| +
      |∑ j ∈ Ico J (b - v), g (v + 1 + j) * h (v + 1 + j) / (((v + 1 + j : ℕ) : ℝ) - v)| ≤
        18 / (b + 1) * (G * H) := by
    have f1 : |∑ j ∈ Ico J v, g (v - 1 - j) * h (v - 1 - j) / (((v - 1 - j : ℕ) : ℝ) - v)| ≤
        ∑ j ∈ range v, F (v - 1 - j) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => hF0 _))
      · have := mem_Ico.1 hj; exact pt _ (by omega) (by omega)
      · have := mem_Ico.1 hj; exact mem_range.2 (by omega)
    have f2 : |∑ j ∈ Ico J (b - v), g (v + 1 + j) * h (v + 1 + j) / (((v + 1 + j : ℕ) : ℝ) - v)| ≤
        ∑ j ∈ range (b - v), F (v + 1 + j) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => ?_).trans
        (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => hF0 _))
      · have := mem_Ico.1 hj; exact pt _ (by omega) (by omega)
      · have := mem_Ico.1 hj; exact mem_range.2 (by omega)
    have f3 := sum_erase_sides' (by omega : v < b + 1) F
    rw [show b + 1 - 1 - v = b - v by omega] at f3
    have f4 : ∑ k ∈ (range (b + 1)).erase v, F k ≤ ∑ k ∈ range (b + 1), F k :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => hF0 _
    have f5 : ∑ k ∈ range (b + 1), F k ≤ 18 / Δ * (G * H) := by
      rw [hF, ← mul_sum]
      have cs := sum_mul_sq_le_sq_mul_sq (range (b + 1)) (fun k => |g k| / √(spinD b k : ℝ))
        fun k => |h k| / √(spinD b k : ℝ)
      have c1 : ∀ k ∈ range (b + 1), |g k| / √(spinD b k : ℝ) * (|h k| / √(spinD b k : ℝ)) =
          |g k| * |h k| / spinD b k := fun k hk => by
        rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      have c2 : ∀ q : ℕ → ℝ, ∀ k ∈ range (b + 1), (|q k| / √(spinD b k : ℝ)) ^ 2 =
          q k ^ 2 / spinD b k := fun q k hk => by
        rw [div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [sum_congr rfl c1, sum_congr rfl (c2 g), sum_congr rfl (c2 h)] at cs
      have g1 := spinE_hardy (g := g) hΔ
      have g2 := spinE_hardy (g := h) hΔ
      rw [← hG2] at g1
      rw [← hH2] at g2
      have : ∑ k ∈ range (b + 1), |g k| * |h k| / spinD b k ≤ 6 / Δ * (G * H) := by
        refine (sq_le_sq₀ (by positivity) (by positivity)).1 (cs.trans ?_)
        calc _ ≤ 6 / Δ * G ^ 2 * (6 / Δ * H ^ 2) := by gcongr
          _ = _ := by ring
      calc _ ≤ 3 * (6 / Δ * (G * H)) := by gcongr
        _ = _ := by ring
    have f6 : 18 / Δ * (G * H) ≤ 18 / (b + 1) * (G * H) := by gcongr
    linarith
  set n1 := ∑ j ∈ range J, g (v - 1 - j) * h (v - 1 - j) / (((v - 1 - j : ℕ) : ℝ) - v)
  set n2 := ∑ j ∈ range J, g (v + 1 + j) * h (v + 1 + j) / (((v + 1 + j : ℕ) : ℝ) - v)
  set m1 := ∑ j ∈ Ico J v, g (v - 1 - j) * h (v - 1 - j) / (((v - 1 - j : ℕ) : ℝ) - v)
  set m2 := ∑ j ∈ Ico J (b - v), g (v + 1 + j) * h (v + 1 + j) / (((v + 1 + j : ℕ) : ℝ) - v)
  calc |n1 + m1 + (n2 + m2)| = |(n1 + n2) + (m1 + m2)| := by congr 1; ring
    _ ≤ |n1 + n2| + (|m1| + |m2|) := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ 4 * C / (b + 1) * (G * H) + 18 / (b + 1) * (G * H) := add_le_add near far
    _ = _ := by rw [hC]; ring
where
  sum_erase_sides' {N k₀ : ℕ} (hk : k₀ < N) (f : ℕ → ℝ) : ∑ k ∈ (range N).erase k₀, f k =
      ∑ j ∈ range k₀, f (k₀ - 1 - j) + ∑ j ∈ range (N - 1 - k₀), f (k₀ + 1 + j) :=
    ThreeSpin.sum_erase_sides hk f

end LowerDegrees

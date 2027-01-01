/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.3: the columns `o_r` and `o_{-r}` are eigenvectors of `J_x²` (`jx2_col`).
-/
import ConservedQuantity.MiddleRows

namespace ConservedQuantity.Middle

open TwoReflections TwoReflections.Mode Finset

/-- The column `o_r` at the diagonal `n`. -/
noncomputable def colN (S R n : ℕ) : ℝ := Left.profile S R n * (√(S.choose n))⁻¹

/-- The column as a function of the doubled weight. -/
noncomputable def col (S R : ℕ) (s : ℝ) (D : ℤ) : ℂ := if |D| ≤ S ∧ (D - S) % 2 = 0 then ((s ^ ((S + D) / 2).toNat * colN S R ((S + D) / 2).toNat : ℝ) : ℂ) else 0

theorem col_eq (S R : ℕ) (s : ℝ) {D : ℤ} {n : ℕ} (hn : n ≤ S) (hD : D = 2 * n - S) : col S R s D = ((s ^ n * colN S R n : ℝ) : ℂ) := by
  subst hD
  unfold col
  rw [ite_eq_left ⟨by rw [abs_le]; constructor <;> omega, by omega⟩, show ((S + (2 * (n : ℤ) - S)) / 2).toNat = n by omega]

theorem col_bound (S R : ℕ) : ∃ W : ℝ, 0 ≤ W ∧ ∀ s : ℝ, |s| = 1 → ∀ D, ‖col S R s D‖ ≤ W := by
  refine ⟨∑ n ∈ range (S + 1), |colN S R n|, sum_nonneg fun _ _ => abs_nonneg _, fun s hs D => ?_⟩
  unfold col
  split_ifs with h
  · have h1 := abs_le.1 h.1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, hs, one_pow, one_mul]
    exact single_le_sum (f := fun n => |colN S R n|) (fun _ _ => abs_nonneg _) (mem_range.2 (by omega))
  · rw [norm_zero]; exact sum_nonneg fun _ _ => abs_nonneg _

/-- The three-term equation of the profile, twice. -/
theorem profile_two {S R : ℕ} (hRS : R ≤ S) (hR : R % 2 = S % 2) (n : ℕ) :
    (R : ℝ) ^ 2 * Left.profile S R n = (((n : ℝ) + 1) * (S - n) + (S - n + 1) * n) * Left.profile S R n + (n + 1) * (n + 2) * Left.profile S R (n + 2) +
      (if n < 2 then 0 else (S - n + 1 : ℝ) * (S - n + 2) * Left.profile S R (n - 2)) := by
  have h0 := profile_eigen hRS hR n
  have h1 := profile_eigen hRS hR (n + 1)
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1
  rcases n with _ | _ | n
  · simp only [↓reduceIte, Nat.zero_add, Nat.zero_lt_succ] at h0 h1 ⊢
    push_cast at h0 h1 ⊢
    linear_combination (-(R : ℝ)) * h0 - h1
  · have h2 := profile_eigen hRS hR 0
    simp only [↓reduceIte, Nat.zero_add, Nat.succ_ne_zero, Nat.sub_self, Nat.one_lt_ofNat, Nat.reduceAdd] at h0 h1 h2 ⊢
    push_cast at h0 h1 h2 ⊢
    linear_combination (-(R : ℝ)) * h0 - 2 * h1 - S * h2
  · have h2 := profile_eigen hRS hR (n + 1)
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, show ¬n + 1 + 1 < 2 by omega, show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 + 1 - 2 = n by omega] at h0 h1 h2 ⊢
    push_cast at h0 h1 h2 ⊢
    linear_combination (-(R : ℝ)) * h0 - (n + 3 : ℝ) * h1 - (S - n - 1 : ℝ) * h2

/-- The link of `J_x²` between the diagonals `n` and `n + 2`, in two forms. -/
theorem jl_eq {S n : ℕ} (h : n + 2 ≤ S) : jl S (2 * n - S + 4) = (n + 1) * (n + 2) * √(S.choose (n + 2)) * (√(S.choose n))⁻¹ ∧
    jl S (2 * n - S + 4) = (S - n) * (S - n - 1) * √(S.choose n) * (√(S.choose (n + 2)))⁻¹ := by
  have h' : (n : ℝ) + 2 ≤ S := by exact_mod_cast h
  have c0 : (0 : ℝ) < S.choose n := by exact_mod_cast Nat.choose_pos (by omega)
  have c2 : (0 : ℝ) < S.choose (n + 2) := by exact_mod_cast Nat.choose_pos h
  have e1 : (S.choose (n + 2) : ℝ) * ((n + 1) * (n + 2)) = S.choose n * ((S - n) * (S - n - 1)) := by
    have b1 : ((S - n : ℕ) : ℝ) = S - n := by rw [Nat.cast_sub (by omega)]
    have b2 : ((S - (n + 1) : ℕ) : ℝ) = S - n - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    have a1' : (S.choose (n + 1) : ℝ) * (n + 1) = S.choose n * (S - n) := by rw [← b1]; exact_mod_cast Nat.choose_succ_right_eq S n
    have a2' : (S.choose (n + 2) : ℝ) * (n + 2) = S.choose (n + 1) * (S - n - 1) := by rw [← b2]; exact_mod_cast Nat.choose_succ_right_eq S (n + 1)
    linear_combination (n + 1 : ℝ) * a2' + (S - n - 1 : ℝ) * a1'
  set u := √(S.choose n : ℝ)
  set v := √(S.choose (n + 2) : ℝ)
  have hu : 0 < u := Real.sqrt_pos.2 c0
  have hv : 0 < v := Real.sqrt_pos.2 c2
  have uu : u * u = S.choose n := Real.mul_self_sqrt c0.le
  have vv : v * v = S.choose (n + 2) := Real.mul_self_sqrt c2.le
  have p1 : (0 : ℝ) ≤ S - n - 1 := by linarith
  have p2 : (0 : ℝ) ≤ S - n := by linarith
  have e3 : ((n : ℝ) + 1) * (n + 2) * v * u⁻¹ = (S - n) * (S - n - 1) * u * v⁻¹ := by
    field_simp
    rw [← uu, ← vv] at e1
    linear_combination e1
  have e2 : jl S (2 * n - S + 4) = (n + 1) * (n + 2) * v * u⁻¹ := by
    unfold jl
    have h4 : gG S (((2 * n - S + 4 : ℤ) : ℝ) / 2) * gG S (((2 * n - S + 4 : ℤ) : ℝ) / 2 - 1) =
        ((n : ℝ) + 1) * (n + 2) * v * u⁻¹ * (((n : ℝ) + 1) * (n + 2) * v * u⁻¹) := by
      nth_rewrite 2 [e3]
      rw [gG_eq, gG_eq]; push_cast; field_simp; ring
    rw [h4]; exact Real.sqrt_mul_self (by positivity)
  exact ⟨e2, e2.trans e3⟩

theorem profile_top {S R n : ℕ} (hRS : R ≤ S) (hR : R % 2 = S % 2) (hn : S < n) : Left.profile S R n = 0 := by
  obtain ⟨be, rfl⟩ : ∃ be, S = R + 2 * be := ⟨(S - R) / 2, by omega⟩
  have h : ((Left.profile (R + 2 * be) R n : ℤ) : ℂ) = 0 := by rw [ModeCap.profile_xe, Right.Vec.xe_zero (S := R + 2 * be) (by ring) hn]; simp
  exact_mod_cast h

/-- **The columns are eigenvectors.** -/
theorem jx2_col {S R : ℕ} (hRS : R ≤ S) (hR : R % 2 = S % 2) {s : ℝ} (hs : s ^ 2 = 1) {D : ℤ} {n : ℕ} (hn : n ≤ S) (hD : D = 2 * n - S) :
    jx2 S (col S R s) D = ((R / 2 : ℝ) ^ 2 : ℝ) * col S R s D := by
  have hP := profile_two hRS hR n
  have cS : casR S = S / 2 * (S / 2 + 1) := by unfold casR; ring
  have hDr : (D : ℝ) = 2 * n - S := by rw [hD]; push_cast; ring
  have c0 : (0 : ℝ) < S.choose n := by exact_mod_cast Nat.choose_pos hn
  have hu : √(S.choose n : ℝ) ≠ 0 := (Real.sqrt_pos.2 c0).ne'
  have up : (jl S (D + 4) : ℂ) * col S R s (D + 4) = ((s ^ n * ((n + 1) * (n + 2) * Left.profile S R (n + 2) * (√(S.choose n))⁻¹) : ℝ) : ℂ) := by
    by_cases h : n + 2 ≤ S
    · have c2 : √(S.choose (n + 2) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos h)).ne'
      rw [col_eq S R s h (by rw [hD]; push_cast; ring), hD, (jl_eq h).1, ← Complex.ofReal_mul]
      congr 1; unfold colN; rw [pow_add, hs]; field_simp
    · rw [show col S R s (D + 4) = 0 by unfold col; rw [ite_eq_right fun h2 => ?_]; have := abs_le.1 h2.1; omega, profile_top hRS hR (by omega : S < n + 2)]
      simp
  have dn : (jl S D : ℂ) * col S R s (D - 4) = ((s ^ n * ((if n < 2 then 0 else (S - n + 1 : ℝ) * (S - n + 2) * Left.profile S R (n - 2)) * (√(S.choose n))⁻¹) : ℝ) : ℂ) := by
    by_cases h : n < 2
    · rw [show col S R s (D - 4) = 0 by unfold col; rw [ite_eq_right fun h2 => ?_]; have := abs_le.1 h2.1; omega, ite_eq_left h]; simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have c2 : √(S.choose k : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos (by omega : k ≤ S))).ne'
      rw [ite_eq_right h, col_eq S R s (by omega : k ≤ S) (by rw [hD]; push_cast; ring), show D = 2 * (k : ℤ) - S + 4 by rw [hD]; push_cast; ring, (jl_eq hn).2, ← Complex.ofReal_mul]
      congr 1; unfold colN; rw [pow_add, hs, Nat.add_sub_cancel]; push_cast; field_simp; ring
  unfold jx2
  rw [up, dn, col_eq S R s hn hD, hDr]
  have goal : (casR S - ((2 * (n : ℝ) - S) / 2) ^ 2) / 2 * (s ^ n * colN S R n) +
      1 / 4 * (s ^ n * ((if n < 2 then 0 else (S - n + 1 : ℝ) * (S - n + 2) * Left.profile S R (n - 2)) * (√(S.choose n))⁻¹)) +
      1 / 4 * (s ^ n * ((n + 1) * (n + 2) * Left.profile S R (n + 2) * (√(S.choose n))⁻¹)) = (R / 2 : ℝ) ^ 2 * (s ^ n * colN S R n) := by
    rw [cS]; unfold colN
    linear_combination (-(1 / 4 : ℝ) * s ^ n * (√(S.choose n))⁻¹) * hP
  have := congrArg (fun t : ℝ => (t : ℂ)) goal
  push_cast at this ⊢
  exact this

/-- The two columns are orthogonal. -/
theorem col_orth {S R : ℕ} (hR0 : 0 < R) (hRS : R ≤ S) (hR : R % 2 = S % 2) : ∑ n ∈ range (S + 1), (-1 : ℝ) ^ n * colN S R n ^ 2 = 0 := by
  rw [← profile_orth hR0 hRS hR]
  refine sum_congr rfl fun n _ => ?_
  unfold colN
  rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv]

/-- Columns with different `r` are orthogonal, with and without the alternating sign. -/
theorem col_orth_ne {S R R' : ℕ} (hRS : R ≤ S) (hR : R % 2 = S % 2) (hRS' : R' ≤ S) (hR' : R' % 2 = S % 2) (hne : R ≠ R') {s : ℝ} (hs : s = 1 ∨ s = -1) (hR0 : 0 < R) :
    ∑ n ∈ range (S + 1), s ^ n * (colN S R n * colN S R' n) = 0 := by
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  -- the telescoping sum
  let T : ℕ → ℝ := fun k => s ^ k * ((k : ℝ) + 1) * (Left.profile S R (k + 1) * Left.profile S R' k * s - Left.profile S R k * Left.profile S R' (k + 1)) / S.choose k
  have key : ∀ k ≤ S, (s * R - R') * ∑ n ∈ range (k + 1), s ^ n * (colN S R n * colN S R' n) = T k := fun k => by
    have e0 : ∀ n, s ^ n * (colN S R n * colN S R' n) = s ^ n * (Left.profile S R n * Left.profile S R' n) / S.choose n := fun n => by
      unfold colN
      have : (√(S.choose n : ℝ))⁻¹ * (√(S.choose n))⁻¹ = (S.choose n : ℝ)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      rw [div_eq_mul_inv, ← this]; ring
    induction k with
    | zero =>
      intro _
      have h := profile_eigen hRS hR 0
      have h' := profile_eigen hRS' hR' 0
      simp only [↓reduceIte, add_zero] at h h'
      simp only [zero_add, range_one, sum_singleton, T, e0]
      push_cast at h h' ⊢
      rw [Nat.choose_zero_right]; push_cast
      linear_combination (-(Left.profile S R' 0 : ℝ) * s) * h + (Left.profile S R 0 : ℝ) * h'
    | succ k ih =>
      intro hk
      rw [sum_range_succ, mul_add, ih (by omega), e0]
      have h := profile_eigen hRS hR (k + 1)
      have h' := profile_eigen hRS' hR' (k + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h h'
      have c1 : (0 : ℝ) < S.choose k := by exact_mod_cast Nat.choose_pos (by omega)
      have c2 : (0 : ℝ) < S.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
      have c3 : (S.choose (k + 1) : ℝ) * (k + 1) = S.choose k * (S - k) := by
        have := Nat.choose_succ_right_eq S k
        have h2 : ((S - k : ℕ) : ℝ) = S - k := by rw [Nat.cast_sub (by omega)]
        rw [← h2]; exact_mod_cast this
      set c := (S.choose (k + 1) : ℝ)⁻¹ with hc
      have c4 : ((k : ℝ) + 1) / S.choose k = (S - k) * c := by
        rw [hc, ← div_eq_mul_inv, div_eq_div_iff c1.ne' c2.ne']
        linear_combination c3
      have t0 : T k = s ^ k * (Left.profile S R (k + 1) * Left.profile S R' k * s - Left.profile S R k * Left.profile S R' (k + 1)) * ((S - k) * c) := by
        rw [← c4]; simp only [T]; ring
      have t1 : T (k + 1) = s ^ (k + 1) * ((k : ℝ) + 2) * (Left.profile S R (k + 2) * Left.profile S R' (k + 1) * s - Left.profile S R (k + 1) * Left.profile S R' (k + 2)) * c := by
        simp only [T, hc]; push_cast; ring
      rw [t0, t1, div_eq_mul_inv, ← hc]
      push_cast at h h'
      rw [pow_succ]
      linear_combination (-(s ^ k * s * s * Left.profile S R' (k + 1) * c)) * h + (s ^ k * s * Left.profile S R (k + 1) * c) * h' +
        ((S - k) * (Left.profile S R k : ℝ) * Left.profile S R' (k + 1) * c * s ^ k) * hs2
  have h1 := key S le_rfl
  have z1 := profile_top hRS hR (Nat.lt_succ_self S)
  have z2 := profile_top hRS' hR' (Nat.lt_succ_self S)
  simp only [T, z1, z2, Int.cast_zero, mul_zero, zero_mul, sub_zero, zero_div] at h1
  refine (mul_eq_zero.1 h1).resolve_left ?_
  have r0 : (0 : ℝ) < R := by exact_mod_cast hR0
  have r1 : (0 : ℝ) ≤ R' := Nat.cast_nonneg _
  have r2 : (R : ℝ) ≠ R' := by exact_mod_cast hne
  rcases hs with h | h <;> rw [h]
  · rw [one_mul]; exact sub_ne_zero.2 r2
  · intro h3; linarith

theorem col_sq (S R : ℕ) : 1 ≤ ∑ n ∈ range (S + 1), colN S R n ^ 2 := by
  refine (kappa_pos S R).trans (le_of_eq (sum_congr rfl fun n _ => ?_))
  unfold colN
  rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv]

end ConservedQuantity.Middle

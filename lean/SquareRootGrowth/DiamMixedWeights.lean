/-
"Square-root growth for four outer spins of bounded diameter", Section 3: the weights `D^{±2}` against arrays on the
rectangle, and the sup bound in the window.
-/
import SquareRootGrowth.DiamMixedPair

namespace SquareRootGrowth.Diam

open Finset VolumeGap UniformGap

/-- Cauchy–Schwarz with a weight. -/
lemma cs_weight {ι : Type*} (s : Finset ι) (x y D : ι → ℝ) (hD : ∀ i, 0 < D i) :
    |∑ i ∈ s, x i * y i| ≤ √(∑ i ∈ s, x i ^ 2 / D i) * √(∑ i ∈ s, D i * y i ^ 2) := by
  have h := sum_mul_sq_le_sq_mul_sq s (fun i => x i / √(D i)) (fun i => √(D i) * y i)
  have e1 : ∑ i ∈ s, x i / √(D i) * (√(D i) * y i) = ∑ i ∈ s, x i * y i := sum_congr rfl fun i _ => by
    have := (Real.sqrt_pos.2 (hD i)).ne'; field_simp
  have e2 : ∑ i ∈ s, (x i / √(D i)) ^ 2 = ∑ i ∈ s, x i ^ 2 / D i := sum_congr rfl fun i _ => by
    rw [div_pow, Real.sq_sqrt (hD i).le]
  have e3 : ∑ i ∈ s, (√(D i) * y i) ^ 2 = ∑ i ∈ s, D i * y i ^ 2 := sum_congr rfl fun i _ => by
    rw [mul_pow, Real.sq_sqrt (hD i).le]
  rw [e1, e2, e3] at h
  have h1 : 0 ≤ ∑ i ∈ s, x i ^ 2 / D i := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hD i).le
  rw [← Real.sqrt_mul h1]
  exact Real.abs_le_sqrt h

lemma inv_Do' {J i l : ℕ} (hJ : 1 ≤ J) (hl : l ≤ J) :
    1 / Do (2 * J) i l ≤ 2 / ((2 * J : ℕ) : ℝ) * (uu i * (uu l + uu (J - l))) :=
  inv_dd (by omega) (by omega) (by omega) (by omega) (by omega)

/-- **The sum of `Φ² / D²` over the outputs**, from a sup bound and a bound of the sums along the lines `l = const`. -/
lemma sum_inv_Do {J M : ℕ} (hJ : 1 ≤ J) {u : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hu0 : ∀ k, 0 ≤ u k) (hu : ∀ k, u k ≤ B)
    (hs : ∀ l, ∑ i ∈ range M, u (i + l) ≤ B * ((J : ℝ) + 1 / 2)) :
    ∑ i ∈ range M, ∑ l ∈ range (J + 1), u (i + l) / Do (2 * J) i l ≤ 36 * B := by
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  set κ : ℝ := (J : ℝ) + 1 / 2 with hκ
  have hκ0 : 0 < κ := by linarith
  have sκ := Real.sqrt_pos.2 hκ0
  have eκ := Real.mul_self_sqrt hκ0.le
  have line : ∀ l, ∑ i ∈ range M, u (i + l) * uu i ≤ 3 * B * √κ := fun l => by
    have h1 : ∀ i ∈ range M, u (i + l) * uu i ≤ (if i < J then B * uu i else 0) + u (i + l) * uu J := fun i _ => by
      split_ifs with h
      · have := mul_le_mul_of_nonneg_right (hu (i + l)) (uu_nonneg i)
        have := mul_nonneg (hu0 (i + l)) (uu_nonneg J); linarith
      · rw [zero_add]; exact mul_le_mul_of_nonneg_left (uu_anti (by omega)) (hu0 _)
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← sum_mul, ← sum_filter, ← mul_sum]
    have h2 : ∑ i ∈ (range M).filter (· < J), uu i ≤ 2 * √(J : ℝ) :=
      (sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.2 (mem_filter.1 hx).2) fun _ _ _ => uu_nonneg _).trans (uu_range J)
    have h3 : √(J : ℝ) ≤ √κ := Real.sqrt_le_sqrt (by linarith)
    have h4 : κ * uu J ≤ √κ := by
      have : uu J ≤ 1 / √κ := by unfold uu; gcongr; linarith
      calc κ * uu J ≤ κ * (1 / √κ) := by gcongr
        _ = √κ := by rw [mul_one_div, div_eq_iff sκ.ne', eκ]
    have h5 : (∑ i ∈ range M, u (i + l)) * uu J ≤ B * κ * uu J := mul_le_mul_of_nonneg_right (hs l) (uu_nonneg J)
    have h6 := mul_le_mul_of_nonneg_left (h2.trans (by linarith : _ ≤ 2 * √κ)) hB
    have h7 := mul_le_mul_of_nonneg_left h4 hB
    linarith
  have col : ∑ l ∈ range (J + 1), (uu l + uu (J - l)) ≤ 6 * √κ := by
    rw [sum_add_distrib]
    have h1 : ∑ l ∈ range (J + 1), uu (J - l) = ∑ l ∈ range (J + 1), uu l := by
      have := sum_range_reflect uu (J + 1); simpa using this
    rw [h1]
    have h2 := uu_range (J + 1)
    have h3 : √((J + 1 : ℕ) : ℝ) ≤ 3 / 2 * √κ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hκ0.le]; push_cast; linarith
    linarith
  have hS : (0 : ℝ) < ((2 * J : ℕ) : ℝ) := by push_cast; linarith
  calc ∑ i ∈ range M, ∑ l ∈ range (J + 1), u (i + l) / Do (2 * J) i l
      ≤ ∑ i ∈ range M, ∑ l ∈ range (J + 1), 2 / ((2 * J : ℕ) : ℝ) * ((uu l + uu (J - l)) * (u (i + l) * uu i)) := by
        refine sum_le_sum fun i _ => sum_le_sum fun l hl => ?_
        have := mul_le_mul_of_nonneg_left (inv_Do' (i := i) hJ (Nat.lt_succ_iff.1 (mem_range.1 hl))) (hu0 (i + l))
        rw [mul_one_div] at this
        refine this.trans (le_of_eq ?_); ring
    _ = 2 / ((2 * J : ℕ) : ℝ) * ∑ l ∈ range (J + 1), (uu l + uu (J - l)) * ∑ i ∈ range M, u (i + l) * uu i := by
        rw [sum_comm, mul_sum]; exact sum_congr rfl fun l _ => by rw [mul_sum, mul_sum]
    _ ≤ 2 / ((2 * J : ℕ) : ℝ) * ∑ l ∈ range (J + 1), (uu l + uu (J - l)) * (3 * B * √κ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun l _ => ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (line l) (add_nonneg (uu_nonneg _) (uu_nonneg _))
    _ ≤ 2 / ((2 * J : ℕ) : ℝ) * (6 * √κ * (3 * B * √κ)) := by
        rw [← sum_mul]; gcongr
    _ = 36 * B * (√κ * √κ / ((2 * J : ℕ) : ℝ)) := by ring
    _ = 36 * B * (κ / ((2 * J : ℕ) : ℝ)) := by rw [eκ]
    _ ≤ 36 * B * 1 := by
        gcongr; rw [div_le_one hS]; push_cast; linarith
    _ = _ := mul_one _

/-- `D²` at a source, split at the label `k = Y K`. -/
lemma Ds_split {J i l : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l) (hlJ : l ≤ J) {Y : ℝ} (hY : 1 ≤ Y) :
    Ds (2 * J) i l ≤ 2 * (1 + 2 * Y) * ((J : ℝ) + 1 / 2) ^ 2 + 4 / Y * ((i + l - 1 : ℕ) : ℝ) ^ 2 := by
  have h1 := (dd_two (2 * i - 1) (2 * J + 1 - 2 * l) (2 * l - 1) (by omega)).2
  have e1 : ((2 * i - 1 : ℕ) : ℝ) = 2 * i - 1 := by push_cast [show 1 ≤ 2 * i by omega]; ring
  have e2 : ((2 * J + 1 - 2 * l : ℕ) : ℝ) = 2 * J + 1 - 2 * l := by push_cast [show 2 * l ≤ 2 * J + 1 by omega]; ring
  have e3 : ((2 * l - 1 : ℕ) : ℝ) = 2 * l - 1 := by push_cast [show 1 ≤ 2 * l by omega]; ring
  have hk : (i : ℝ) ≤ ((i + l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ i + l - 1)
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlJ' : (l : ℝ) ≤ J := by exact_mod_cast hlJ
  rw [e1, e2, e3] at h1
  have hk0 : (0 : ℝ) ≤ ((i + l - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize ((i + l - 1 : ℕ) : ℝ) = k at *
  have h2 : √((2 * (i : ℝ) - 1 + 1) * (2 * i - 1 + (2 * J + 1 - 2 * l) + (2 * l - 1) + 2) * (2 * J + 1 - 2 * l + 1) *
      (2 * l - 1 + 1)) ≤ (2 * i + ((J : ℝ) + 1 / 2)) * (2 * (J + 1 / 2)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have a1 : (2 * (i : ℝ) - 1 + 1) * (2 * i - 1 + (2 * J + 1 - 2 * l) + (2 * l - 1) + 2) ≤ (2 * i + ((J : ℝ) + 1 / 2)) ^ 2 := by
      nlinarith [sq_nonneg ((J : ℝ) + 1 / 2)]
    have a2 : (2 * (J : ℝ) + 1 - 2 * l + 1) * (2 * l - 1 + 1) ≤ (2 * ((J : ℝ) + 1 / 2)) ^ 2 := by
      nlinarith [sq_nonneg ((J : ℝ) + 1 - 2 * l)]
    rw [mul_pow, mul_assoc]
    exact mul_le_mul a1 a2 (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have h3 : k * ((J : ℝ) + 1 / 2) ≤ Y * ((J : ℝ) + 1 / 2) ^ 2 + k ^ 2 / Y := by
    have hκ : (0 : ℝ) < (J : ℝ) + 1 / 2 := by positivity
    generalize (J : ℝ) + 1 / 2 = κ at *
    rw [← sub_nonneg]
    have : Y * κ ^ 2 + k ^ 2 / Y - k * κ = ((Y * κ - k) ^ 2 + Y * κ * k) / Y := by field_simp; ring
    rw [this]; positivity
  refine h1.trans (h2.trans ?_)
  have hκ : (0 : ℝ) < (J : ℝ) + 1 / 2 := by positivity
  have h4 : (i : ℝ) * ((J : ℝ) + 1 / 2) ≤ k * ((J : ℝ) + 1 / 2) := by gcongr
  have e : 4 / Y * k ^ 2 = 4 * (k ^ 2 / Y) := by ring
  rw [e]; nlinarith

/-- A sum with at most `B + 1` nonzero terms. -/
lemma count_le {m B n : ℕ} {g : ℕ → ℝ} {V : ℝ} (hV : 0 ≤ V) (h : ∀ i < n, g i ≤ if m + i ≤ B then V else 0) :
    ∑ i ∈ range n, g i ≤ (B + 1) * V := by
  refine (sum_le_sum fun i hi => h i (mem_range.1 hi)).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hV
  have : ((range n).filter fun i => m + i ≤ B).card ≤ B + 1 :=
    (card_le_card (fun i hi => mem_range.2 (by have := (mem_filter.1 hi).2; omega))).trans (card_range (B + 1)).le
  exact_mod_cast this

/-- The sup bound in the window, for a function of bounded energy. -/
lemma sup_window {N m D : ℕ} {G κ R : ℝ} (hG : 1 ≤ G) (hκ : 8 * G ≤ κ) (hb : κ ^ 2 ≤ G * ((m : ℝ) + N)) (hm : m ≤ D)
    (f : ℕ → ℝ) (hf : enX N m f ≤ R * ∑ i ∈ range N, f i ^ 2) {i : ℕ} (hi : i < N) :
    f i ^ 2 ≤ (2 + 16 * G * (D + 1) * (R + 1 + D)) / κ * ∑ i ∈ range N, f i ^ 2 := by
  have hκ1 : 1 ≤ κ := by linarith
  have hS : 0 ≤ ∑ i ∈ range N, f i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hmD : (m : ℝ) ≤ D := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hbr : (0 : ℝ) < (m : ℝ) + N := by by_contra h; nlinarith
  have hM1 : κ ≤ ⌈κ⌉₊ := Nat.le_ceil κ
  have hM2 : (⌈κ⌉₊ : ℝ) ≤ 2 * κ := by have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ κ)).le; linarith
  have hMb : 4 * ⌈κ⌉₊ ≤ m + N := by
    have : (4 : ℝ) * ⌈κ⌉₊ ≤ (m : ℝ) + N := by
      have h1 : G * (8 * κ) ≤ G * ((m : ℝ) + N) := by nlinarith
      have := le_of_mul_le_mul_left h1 (by linarith)
      linarith
    exact_mod_cast this
  refine (enX_sup (M := ⌈κ⌉₊) (Nat.one_le_ceil_iff.2 (by linarith)) hMb f hi).trans ?_
  set s := ∑ i ∈ range N, f i ^ 2
  have h1 : 2 / (⌈κ⌉₊ : ℝ) ≤ 2 / κ := by gcongr
  have h2 : 1 / ((m : ℝ) + N) ≤ G / κ ^ 2 := by
    rw [div_le_div_iff₀ hbr (by positivity)]; linarith
  have h3 : 8 * (⌈κ⌉₊ : ℝ) * (m + 1) / ((m : ℝ) + N) ≤ 16 * G * (D + 1) / κ := by
    calc 8 * (⌈κ⌉₊ : ℝ) * (m + 1) / ((m : ℝ) + N) = 8 * (⌈κ⌉₊ : ℝ) * (m + 1) * (1 / ((m : ℝ) + N)) := by ring
      _ ≤ 8 * (2 * κ) * (D + 1) * (G / κ ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have h4 : enX N m f + (1 + m) * s ≤ (R + 1 + D) * s := by nlinarith
  calc _ ≤ 2 / κ * s + 16 * G * (D + 1) / κ * ((R + 1 + D) * s) := by
        refine add_le_add (mul_le_mul_of_nonneg_right h1 hS) ?_
        exact mul_le_mul h3 h4 (enX_nonneg N m f) (by positivity)
    _ = _ := by ring

end SquareRootGrowth.Diam

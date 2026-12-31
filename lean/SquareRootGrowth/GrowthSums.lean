/-
"Square-root growth on the half-step family", Section 4: the sums of `D⁻²` over rectangles, equation (23), and the
singular sum over the levels `ℓ`.
-/
import SquareRootGrowth.GrowthLinks

namespace SquareRootGrowth

open Finset UniformGap

/-- The window: `a` and `K²` are comparable. -/
structure Win (Γ : ℝ) (K a : ℕ) : Prop where
  one : 1 ≤ Γ
  K1 : 1 ≤ K
  up : (a : ℝ) ≤ Γ * K ^ 2
  low : (K : ℝ) ^ 2 ≤ Γ * a

lemma sqrt_step (x : ℝ) (hx : 0 ≤ x) : 1 / √(x + 1) ≤ 2 * (√(x + 1) - √x) := by
  have h1 : 0 < √(x + 1) := Real.sqrt_pos.2 (by linarith)
  have h2 : √x ≤ √(x + 1) := Real.sqrt_le_sqrt (by linarith)
  have h3 := Real.sq_sqrt hx
  have h4 := Real.sq_sqrt (show 0 ≤ x + 1 by linarith)
  rw [div_le_iff₀ h1]
  nlinarith [Real.sqrt_nonneg x, sq_nonneg (√(x + 1) - √x)]

lemma sqrt_step' (x : ℝ) (hx : 0 ≤ x) : 2 * (√(x + 2) - √(x + 1)) ≤ 1 / √(x + 1) := by
  have h1 : 0 < √(x + 1) := Real.sqrt_pos.2 (by linarith)
  have h2 : √(x + 1) ≤ √(x + 2) := Real.sqrt_le_sqrt (by linarith)
  have h3 := Real.sq_sqrt (show 0 ≤ x + 1 by linarith)
  have h4 := Real.sq_sqrt (show 0 ≤ x + 2 by linarith)
  rw [le_div_iff₀ h1]
  nlinarith [sq_nonneg (√(x + 2) - √(x + 1))]

lemma sqrt_sub_le {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : √y - √x ≤ √(y - x) := by
  have h1 := Real.sq_sqrt hx
  have h2 := Real.sq_sqrt (hx.trans h)
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [Real.sqrt_nonneg x, Real.sqrt_le_sqrt h]

lemma sum_inv_sqrt {p q : ℕ} (h : p ≤ q) : ∑ j ∈ Ico p q, 1 / √((2 * j + 1 : ℝ)) ≤ 2 * √((q : ℝ) - p) := by
  have key : ∑ j ∈ Ico p q, 1 / √((2 * j + 1 : ℝ)) ≤ 2 * √q - 2 * √p := by
    induction q, h using Nat.le_induction with
    | base => simp
    | succ q hq ih =>
      rw [sum_Ico_succ_top hq]
      have h1 := sqrt_step q (Nat.cast_nonneg q)
      have h2 : 1 / √((2 * q + 1 : ℝ)) ≤ 1 / √((q : ℝ) + 1) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
          (Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]))
      push_cast; linarith
  have := sqrt_sub_le (Nat.cast_nonneg p) (show (p : ℝ) ≤ q by exact_mod_cast h)
  linarith

lemma sum_inv_sqrt' {K p q : ℕ} (h : p ≤ q) (hq : q ≤ K) :
    ∑ j ∈ Ico p q, 1 / √((2 * K - 2 * j : ℝ)) ≤ 2 * √((q : ℝ) - p) := by
  have key : ∑ j ∈ Ico p q, 1 / √((2 * K - 2 * j : ℝ)) ≤ 2 * √((K : ℝ) - p) - 2 * √((K : ℝ) - q) := by
    induction q, h using Nat.le_induction with
    | base => simp
    | succ q hq' ih =>
      rw [sum_Ico_succ_top hq']
      have hqr : (q : ℝ) + 1 ≤ K := by exact_mod_cast hq
      have h1 := sqrt_step ((K : ℝ) - (q + 1)) (by linarith)
      rw [show (K : ℝ) - (q + 1) + 1 = K - q by ring] at h1
      have h2 : 1 / √((2 * K - 2 * q : ℝ)) ≤ 1 / √((K : ℝ) - q) :=
        one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (by linarith))
      have := ih (by omega)
      push_cast; linarith
  have hpq : (p : ℝ) ≤ q := by exact_mod_cast h
  have hqK : (q : ℝ) ≤ K := by exact_mod_cast hq
  have := sqrt_sub_le (x := (K : ℝ) - q) (y := K - p) (by linarith) (by linarith)
  rw [show (K : ℝ) - p - (K - q) = q - p by ring] at this
  linarith

/-- The angular part of `D⁻²`. -/
lemma sum_ang {K p q : ℕ} (hK : 1 ≤ K) (h : p ≤ q) (hq : q ≤ K) :
    ∑ m ∈ Ico p q, 1 / √((2 * m + 1) * (2 * K - 2 * m) : ℝ) ≤ 4 * √((q : ℝ) - p) / √K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hKs : 0 < √(K : ℝ) := Real.sqrt_pos.2 hKr
  have hterm : ∀ m ∈ Ico p q, 1 / √((2 * m + 1) * (2 * K - 2 * m) : ℝ) ≤
      (1 / √(2 * m + 1 : ℝ) + 1 / √(2 * K - 2 * m : ℝ)) / √K := by
    intro m hm
    have hmK : (m : ℝ) + 1 ≤ K := by exact_mod_cast (show m + 1 ≤ K by have := (mem_Ico.1 hm).2; omega)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hA : 0 < √(2 * m + 1 : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hB : 0 < √(2 * K - 2 * m : ℝ) := Real.sqrt_pos.2 (by linarith)
    rw [Real.sqrt_mul (by linarith), div_add_div _ _ hA.ne' hB.ne', div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : √(K : ℝ) ≤ √(2 * m + 1 : ℝ) + √(2 * K - 2 * m : ℝ) := by
      rcases le_total (K : ℝ) (2 * m + 1) with h | h
      · linarith [Real.sqrt_le_sqrt h]
      · linarith [Real.sqrt_le_sqrt (show (K : ℝ) ≤ 2 * K - 2 * m by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hA hB).le]
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_div, sum_add_distrib]
  gcongr
  linarith [sum_inv_sqrt h, sum_inv_sqrt' h hq]

lemma inv_Dc_le {K i l : ℕ} (hl : l < K) : 1 / Dc K i l ≤
    2 / √(K : ℝ) * (1 / √(2 * i + 1 : ℝ)) * (1 / √((2 * l + 1) * (2 * K - 2 * l) : ℝ)) := by
  have hlK : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : √(K : ℝ) * √(2 * i + 1 : ℝ) * √((2 * l + 1) * (2 * K - 2 * l) : ℝ) ≤ rc K i l := by
    unfold rc
    rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have : (0 : ℝ) ≤ (2 * i + 1) * ((2 * l + 1) * (2 * K - 2 * l)) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    nlinarith
  have hpos : 0 < √(K : ℝ) * √(2 * i + 1 : ℝ) * √((2 * l + 1) * (2 * K - 2 * l) : ℝ) := by
    refine mul_pos (mul_pos (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_pos.2 (by linarith)))
      (Real.sqrt_pos.2 (mul_pos (by linarith) (by linarith)))
  have h2 := (Dc_bounds (i := i) hl).1
  calc 1 / Dc K i l ≤ 1 / (√(K : ℝ) * √(2 * i + 1 : ℝ) * √((2 * l + 1) * (2 * K - 2 * l) : ℝ) / 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = _ := by field_simp

/-- **Equation (23)**: the forcing over a rectangle. -/
lemma rect_force {K a : ℕ} (w : ℕ → ℕ → ℝ) {p q p' q' : ℕ} (h : p ≤ q) (h' : p' ≤ q') (hq' : q' ≤ K) (hK : 1 ≤ K)
    (hsub : ∀ j ∈ Ico p q, ∀ m ∈ Ico p' q', (j, m) ∈ cells K a) :
    ∑ j ∈ Ico p q, ∑ m ∈ Ico p' q', |cellZ K a w j m| ≤
      √(16 * √((q : ℝ) - p) * √((q' : ℝ) - p') / K) * √(forceN K a w) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  rw [← sum_product' (f := fun j m => |cellZ K a w j m|)]
  have h1 : ∑ x ∈ Ico p q ×ˢ Ico p' q', |cellZ K a w x.1 x.2| ≤
      √(∑ x ∈ Ico p q ×ˢ Ico p' q', 1 / Dc K x.1 x.2) *
        √(∑ x ∈ Ico p q ×ˢ Ico p' q', Dc K x.1 x.2 * cellZ K a w x.1 x.2 ^ 2) := by
    rw [← Real.sqrt_mul (sum_nonneg fun x _ => one_div_nonneg.2 (Dc_pos _ _ _).le)]
    refine Real.le_sqrt_of_sq_le ?_
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun x _ => one_div_nonneg.2 (Dc_pos _ _ _).le)
      (fun x _ => mul_nonneg (Dc_pos _ _ _).le (sq_nonneg _)) fun x _ => ?_
    rw [sq_abs]; exact le_of_eq (by field_simp [(Dc_pos K x.1 x.2).ne'])
  refine h1.trans (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))
  · have h2 : ∑ x ∈ Ico p q ×ˢ Ico p' q', 1 / Dc K x.1 x.2 ≤ ∑ x ∈ Ico p q ×ˢ Ico p' q',
        2 / √(K : ℝ) * (1 / √(2 * x.1 + 1 : ℝ)) * (1 / √((2 * x.2 + 1) * (2 * K - 2 * x.2) : ℝ)) :=
      sum_le_sum fun x hx => inv_Dc_le (by have := (mem_Ico.1 (mem_product.1 hx).2).2; omega)
    refine h2.trans ?_
    rw [sum_product]
    simp_rw [← mul_sum]
    rw [← sum_mul, ← mul_sum]
    have h3 := sum_inv_sqrt h
    have h4 := sum_ang hK h' hq'
    calc _ ≤ 2 / √(K : ℝ) * (2 * √((q : ℝ) - p)) * (4 * √((q' : ℝ) - p') / √K) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h4
            (sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = 16 * √((q : ℝ) - p) * √((q' : ℝ) - p') / (√(K : ℝ) * √K) := by field_simp; ring
      _ = _ := by rw [Real.mul_self_sqrt hKr.le]
  · exact sum_le_sum_of_subset_of_nonneg
      (fun x hx => hsub x.1 (mem_product.1 hx).1 x.2 (mem_product.1 hx).2)
      fun x _ _ => mul_nonneg (Dc_pos _ _ _).le (sq_nonneg _)

/-! ### The singular sum -/

lemma sing_term {p : ℝ} (hp : 2 ≤ p) : √p / (4 * p ^ 2 - 1) ≤ 1 / 2 * (1 / √(p - 1) - 1 / √p) := by
  have h1 : 0 < √p := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < √(p - 1) := Real.sqrt_pos.2 (by linarith)
  have e1 := Real.sq_sqrt (show 0 ≤ p by linarith)
  have e2 := Real.sq_sqrt (show 0 ≤ p - 1 by linarith)
  have h3 : √(p - 1) ≤ √p := Real.sqrt_le_sqrt (by linarith)
  have h4 : √p * √(p - 1) ≤ p - 1 / 2 := by nlinarith [sq_nonneg (√p - √(p - 1))]
  have h5 : 1 / √(p - 1) - 1 / √p = 1 / (√p * √(p - 1) * (√p + √(p - 1))) := by
    field_simp; nlinarith
  rw [h5, div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by positivity)]
  calc √p * (2 * (√p * √(p - 1) * (√p + √(p - 1)))) ≤ √p * (2 * (√p * √(p - 1) * (√p + √p))) := by gcongr
    _ = 4 * √p ^ 2 * (√p * √(p - 1)) := by ring
    _ ≤ 4 * p * (p - 1 / 2) := by rw [e1]; gcongr
    _ ≤ 1 * 1 * (4 * p ^ 2 - 1) := by nlinarith

/-- One row of the singular sum. -/
lemma sing_row {j : ℕ} (hj : 1 ≤ j) (l : ℕ) :
    ∑ m ∈ Ico 1 (l + 1), √((j : ℝ) + m) / (4 * ((j : ℝ) + m) ^ 2 - 1) ≤
      1 / 2 * (1 / √(j : ℝ) - 1 / √((j : ℝ) + l)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_Ico_succ_top (by omega)]
    have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have := sing_term (p := (j : ℝ) + (l + 1 : ℕ)) (by push_cast; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
    rw [show (j : ℝ) + (l + 1 : ℕ) - 1 = j + l by push_cast; ring] at this
    linarith

/-- The singular sum over a rectangle, with a constant below one. -/
lemma sing_sum (i l : ℕ) :
    ∑ j ∈ Ico 1 (i + 1), ∑ m ∈ Ico 1 (l + 1), √((j : ℝ) + m) / (4 * ((j : ℝ) + m) ^ 2 - 1) ≤
      1 / 2 * √((i : ℝ) + l + 1) := by
  have h1 : ∑ j ∈ Ico 1 (i + 1), ∑ m ∈ Ico 1 (l + 1), √((j : ℝ) + m) / (4 * ((j : ℝ) + m) ^ 2 - 1) ≤
      √(i : ℝ) + √((l : ℝ) + 1) - √((i : ℝ) + l + 1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_Ico_succ_top (by omega)]
      have h2 := sing_row (j := i + 1) (by omega) l
      have h3 := sqrt_step i (Nat.cast_nonneg i)
      have h4 := sqrt_step' ((i : ℝ) + l) (by positivity)
      push_cast at h2 ⊢
      rw [show (i : ℝ) + 1 + l = i + l + 1 by ring] at h2
      rw [show (i : ℝ) + 1 + l + 1 = i + l + 2 by ring]
      linarith
  refine h1.trans ?_
  have e1 := Real.sq_sqrt (Nat.cast_nonneg i : (0 : ℝ) ≤ i)
  have e2 := Real.sq_sqrt (show (0 : ℝ) ≤ l + 1 by positivity)
  have e3 := Real.sq_sqrt (show (0 : ℝ) ≤ i + l + 1 by positivity)
  have h5 : √(i : ℝ) + √((l : ℝ) + 1) ≤ 3 / 2 * √((i : ℝ) + l + 1) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith [sq_nonneg (√(i : ℝ) - √((l : ℝ) + 1))]
  linarith

/-- The singular sum over a strip of rows. -/
lemma sing_strip {p q : ℕ} (h : p ≤ q) (l : ℕ) :
    ∑ j ∈ Ico p q, ∑ m ∈ Ico 1 (l + 1), (if 1 ≤ j then √((j : ℝ) + m) / (4 * ((j : ℝ) + m) ^ 2 - 1) else 0) ≤
      √((q : ℝ) - p) := by
  have key : ∑ j ∈ Ico p q, ∑ m ∈ Ico 1 (l + 1),
      (if 1 ≤ j then √((j : ℝ) + m) / (4 * ((j : ℝ) + m) ^ 2 - 1) else 0) ≤
        √((q - 1 : ℕ) : ℝ) - √((p - 1 : ℕ) : ℝ) := by
    induction q, h using Nat.le_induction with
    | base => simp
    | succ q hq ih =>
      rw [sum_Ico_succ_top hq]
      rcases Nat.eq_zero_or_pos q with rfl | h1
      · obtain rfl : p = 0 := by omega
        simp
      · obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
        simp only [Nat.add_sub_cancel] at ih ⊢
        have h2 := sing_row h1 l
        have h3 := sqrt_step r (Nat.cast_nonneg r)
        have h4 : 0 ≤ 1 / √(((r + 1 : ℕ) : ℝ) + l) := by positivity
        have h5 : ((r + 1 : ℕ) : ℝ) = r + 1 := by push_cast; ring
        rw [h5] at h2 h4 ⊢
        simp only [show 1 ≤ r + 1 from h1, ite_true]
        linarith
  refine key.trans ((sqrt_sub_le (Nat.cast_nonneg _) (by exact_mod_cast (by omega : p - 1 ≤ q - 1))).trans
    (Real.sqrt_le_sqrt ?_))
  have : ((q - 1 : ℕ) : ℝ) + p ≤ q + (p - 1 : ℕ) := by exact_mod_cast (by omega : (q - 1) + p ≤ q + (p - 1))
  linarith

end SquareRootGrowth

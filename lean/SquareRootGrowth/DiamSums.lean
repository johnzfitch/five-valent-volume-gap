/-
"Square-root growth for four outer spins of bounded diameter", Section 7: sums of the inverse weights over bands and
strips, for both parities of `S`.
-/
import SquareRootGrowth.DiamFaces
import SquareRootGrowth.GrowthVolterra

namespace SquareRootGrowth.Diam

open Finset UniformGap

/-- `(2 x + 1)^{-1/2}`. -/
noncomputable def uu (x : ℕ) : ℝ := 1 / √(2 * (x : ℝ) + 1)

lemma uu_nonneg (x : ℕ) : 0 ≤ uu x := by unfold uu; positivity

lemma uu_anti {x y : ℕ} (h : x ≤ y) : uu y ≤ uu x := by
  have : (x : ℝ) ≤ y := by exact_mod_cast h
  unfold uu; gcongr

lemma uu_range (s : ℕ) : ∑ x ∈ range s, uu x ≤ 2 * √(s : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [sum_range_succ]
    have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h1 := Real.sqrt_nonneg (s : ℝ)
    have h2 : 0 < √((s : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
    have h3 := Real.sq_sqrt h0
    have h4 := Real.sq_sqrt (show (0 : ℝ) ≤ s + 1 by linarith)
    have h5 : √(s : ℝ) ≤ √((s : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have h6 : uu s ≤ 1 / √((s : ℝ) + 1) := by unfold uu; gcongr; linarith
    have h7 : 1 / √((s : ℝ) + 1) ≤ 2 * √((s : ℝ) + 1) - 2 * √(s : ℝ) := by
      rw [div_le_iff₀ h2]; nlinarith
    push_cast; linarith

/-- A sum of `u` over any finite set is at most the sum over an initial segment. -/
lemma uu_sum (A : Finset ℕ) : ∑ x ∈ A, uu x ≤ 2 * √(A.card : ℝ) := by
  refine le_trans ?_ (uu_range A.card)
  induction h : A.card generalizing A with
  | zero => rw [card_eq_zero.1 h]; simp
  | succ n ih =>
    have hne : A.Nonempty := card_pos.1 (by omega)
    have hm := A.max'_mem hne
    have hc : (A.erase (A.max' hne)).card = n := by rw [card_erase_of_mem hm, h]; rfl
    rw [← add_sum_erase A uu hm, sum_range_succ, add_comm]
    refine add_le_add (ih _ hc) (uu_anti ?_)
    have : A ⊆ range (A.max' hne + 1) := fun x hx => mem_range.2 (Nat.lt_succ_of_le (A.le_max' x hx))
    have := card_le_card this
    rw [h, card_range] at this
    omega

lemma uu_sum_inj {A : Finset ℕ} {f : ℕ → ℕ} (hf : Set.InjOn f A) : ∑ x ∈ A, uu (f x) ≤ 2 * √(A.card : ℝ) := by
  rw [← sum_image (f := uu) hf, ← card_image_of_injOn hf]; exact uu_sum _

/-- The product of the two weights in `l`. -/
lemma two_ends {x y S : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x + y = S) : 1 / √(x * y) ≤ 1 / √S * (1 / √x + 1 / √y) := by
  have hS : 0 < S := by linarith
  have h1 : √x * √x = x := Real.mul_self_sqrt hx.le
  have h2 : √y * √y = y := Real.mul_self_sqrt hy.le
  have h3 : √S * √S = S := Real.mul_self_sqrt hS.le
  have p1 := Real.sqrt_pos.2 hx; have p2 := Real.sqrt_pos.2 hy; have p3 := Real.sqrt_pos.2 hS
  have h4 : √S ≤ √x + √y := by nlinarith [mul_pos p1 p2]
  rw [Real.sqrt_mul hx.le, show 1 / √S * (1 / √x + 1 / √y) = (√x + √y) / (√S * (√x * √y)) by field_simp; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos p1 p2]

lemma inv_dd {r s t S : ℕ} (hS : s + t = S) (hS1 : 1 ≤ S) {i m m' : ℕ} (hi : 2 * i ≤ r) (hm : 2 * m ≤ t) (hm' : 2 * m' ≤ s) :
    1 / dd r s t ≤ 2 / S * (uu i * (uu m + uu m')) := by
  have h := (dd_two r s t (by omega)).1
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS1
  have e : (s : ℝ) + t = S := by exact_mod_cast hS
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hi' : (2 : ℝ) * i ≤ r := by exact_mod_cast hi
  have hm1 : (2 : ℝ) * m ≤ t := by exact_mod_cast hm
  have hm2 : (2 : ℝ) * m' ≤ s := by exact_mod_cast hm'
  have h1 : √((r : ℝ) + 1) * √(S : ℝ) * √(((t : ℝ) + 1) * (s + 1)) ≤ √(((r : ℝ) + 1) * (r + s + t + 2) * (s + 1) * (t + 1)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc ((r : ℝ) + 1) * S * ((t + 1) * (s + 1)) ≤ ((r : ℝ) + 1) * (r + s + t + 2) * ((t + 1) * (s + 1)) := by
          gcongr; linarith
      _ = _ := by ring
  have p1 : 0 < √((r : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have p2 : 0 < √(S : ℝ) := Real.sqrt_pos.2 hSr
  have p3 : 0 < √(((t : ℝ) + 1) * (s + 1)) := Real.sqrt_pos.2 (by positivity)
  have h2 := two_ends (x := (t : ℝ) + 1) (y := (s : ℝ) + 1) (S := S + 2) (by positivity) (by positivity) (by linarith)
  have h3 : 1 / √((S : ℝ) + 2) ≤ 1 / √(S : ℝ) := by gcongr; linarith
  have h4 : 1 / √((t : ℝ) + 1) ≤ uu m := by unfold uu; gcongr
  have h5 : 1 / √((s : ℝ) + 1) ≤ uu m' := by unfold uu; gcongr
  have h6 : 1 / √((r : ℝ) + 1) ≤ uu i := by unfold uu; gcongr
  have um := uu_nonneg m; have um' := uu_nonneg m'; have ui := uu_nonneg i
  calc 1 / dd r s t ≤ 1 / (√((r : ℝ) + 1) * √(S : ℝ) * √(((t : ℝ) + 1) * (s + 1)) / 2) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ = 2 * (1 / √((r : ℝ) + 1)) * (1 / √(S : ℝ)) * (1 / √(((t : ℝ) + 1) * (s + 1))) := by field_simp
    _ ≤ 2 * uu i * (1 / √(S : ℝ)) * (1 / √(S : ℝ) * (uu m + uu m')) := by
        have : 1 / √(((t : ℝ) + 1) * (s + 1)) ≤ 1 / √(S : ℝ) * (uu m + uu m') :=
          h2.trans (mul_le_mul h3 (add_le_add h4 h5) (by positivity) (by positivity))
        gcongr
    _ = _ := by
        have e2 : √(S : ℝ) * √(S : ℝ) = S := Real.mul_self_sqrt hSr.le
        field_simp; rw [sq, e2]; ring

/-- The number of the columns `l`. -/
def LL (S : ℕ) : ℕ := (S + 1) / 2

lemma inv_Ds {S i l : ℕ} (hS : 1 ≤ S) (hl : l < LL S) :
    1 / Ds S (i + 1) (l + 1) ≤ 2 / S * (uu i * (uu l + uu (LL S - 1 - l))) := by
  unfold LL at *
  exact inv_dd (by omega) hS (by omega) (by omega) (by omega)

lemma inv_Do {S i l : ℕ} (hS : 1 ≤ S) (hl : l < LL S) :
    1 / Do S i l ≤ 2 / S * (uu i * (uu l + uu (LL S - 1 - l))) := by
  unfold LL at *
  exact inv_dd (by omega) hS (by omega) (by omega) (by omega)

/-- The sum of the majorant over a product of a set of rows and a set of columns. -/
lemma sum_maj {S : ℕ} (I M : Finset ℕ) (hM : M ⊆ range (LL S)) :
    ∑ i ∈ I, ∑ l ∈ M, 2 / (S : ℝ) * (uu i * (uu l + uu (LL S - 1 - l))) ≤
      16 / S * (√(I.card : ℝ) * √(M.card : ℝ)) := by
  have h1 := uu_sum I
  have h2 := uu_sum M
  have h3 : ∑ l ∈ M, uu (LL S - 1 - l) ≤ 2 * √(M.card : ℝ) := uu_sum_inj fun x hx y hy h => by
    have := mem_range.1 (hM hx); have := mem_range.1 (hM hy)
    omega
  simp_rw [← mul_sum]
  rw [← sum_mul, sum_add_distrib]
  have p1 : 0 ≤ ∑ i ∈ I, uu i := sum_nonneg fun i _ => uu_nonneg i
  have p2 : 0 ≤ ∑ l ∈ M, uu l + ∑ l ∈ M, uu (LL S - 1 - l) :=
    add_nonneg (sum_nonneg fun i _ => uu_nonneg i) (sum_nonneg fun i _ => uu_nonneg _)
  calc 2 / (S : ℝ) * ((∑ i ∈ I, uu i) * (∑ l ∈ M, uu l + ∑ l ∈ M, uu (LL S - 1 - l)))
      ≤ 2 / (S : ℝ) * (2 * √(I.card : ℝ) * (2 * √(M.card : ℝ) + 2 * √(M.card : ℝ))) := by gcongr
    _ = _ := by ring

end SquareRootGrowth.Diam

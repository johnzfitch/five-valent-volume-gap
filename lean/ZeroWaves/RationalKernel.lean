/-
The product of two source solutions as a polynomial in `1 / (X - c)` and `1 / (X + c)`, and the same function in the variables
`ε = 1 / X` and `c`, in which it is regular at `ε = 0` and `ε = 1`.
-/
import ZeroWaves.RationalRep
import ZeroWaves.RationalNonvan

namespace ZeroWaves

open Polynomial Real

/-- The powers of `B` in both cases. -/
noncomputable def bb (dn : ℕ) (x ξ η : ℝ) : ℝ := if Even dn then (x ^ 2 - 1) * (1 - (x ^ 2 - 1) * (ξ * η)) else (x - 1) - (x - 1) ^ 2 * ξ

/-- The source solution without the factor `√B`. -/
noncomputable def srcF (m dn : ℕ) (c : ℕ → ℚ) (x ξ η : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (c j : ℝ) * (bb dn x ξ η ^ j * (aeval (x - (x ^ 2 - 1) * ξ) (aP m j) * aeval (x - (x ^ 2 - 1) * η) (cP dn j)))

/-- The factor from the normalisation. -/
noncomputable def kap (dn : ℕ) : ℚ := if Even dn then 2 else 1

/-- `π` times the product of two source solutions. -/
noncomputable def kerF (m dn : ℕ) (c d : ℕ → ℚ) (x ξ η : ℝ) : ℝ := (kap dn : ℝ) * (bb dn x ξ η * (srcF m dn c x ξ η * srcF m dn d x ξ η))

/-- The coefficient at the corner `(0, 0)`. -/
noncomputable def lam (m dn : ℕ) (c : ℕ → ℚ) : ℚ :=
  ∑ j ∈ Finset.range m, c j * ((-1) ^ j * (aL m j * (cP dn j).coeff (if Even dn then dn / 2 - 1 - j else dn / 2)))

lemma Rep.of_eq {a b : ℕ} {c c' : ℚ[X]} {t t' : ℚ} {F G : ℝ → ℝ → ℝ → ℝ} (h : Rep a b c t F) (hc : c = c') (ht : t = t')
    (e : ∀ x ξ η, G x ξ η = F x ξ η) : Rep a b c' t' G := by subst hc; subst ht; exact h.congr e

lemma rep_xi : Rep 1 0 0 1 fun _ ξ _ => ξ :=
  ⟨C X, by simp, fun j => by rw [coeff_C]; split_ifs <;> simp, by simp, by simp, fun x ξ η => by simp [ev]⟩

lemma rep_eta : Rep 0 1 0 1 fun _ _ η => η :=
  ⟨X, by simp, fun j => by rw [coeff_X]; split_ifs <;> simp, by simp, by simp, fun x ξ η => by simp [ev]⟩

lemma rep_u : Rep 1 0 X 1 fun x ξ _ => x - (x ^ 2 - 1) * ξ :=
  (((Rep.const X).lift (Nat.zero_le 1) le_rfl (by norm_num)).add ((Rep.const (1 - X ^ 2)).mul rep_xi)).of_eq (by simp) (by simp)
    fun x ξ η => by simp only [aeval_X, map_sub, map_pow, map_one]; ring

lemma rep_w : Rep 0 1 X 1 fun x _ η => x - (x ^ 2 - 1) * η :=
  (((Rep.const X).lift le_rfl (Nat.zero_le 1) (by norm_num)).add ((Rep.const (1 - X ^ 2)).mul rep_eta)).of_eq (by simp) (by simp)
    fun x ξ η => by simp only [aeval_X, map_sub, map_pow, map_one]; ring

lemma rep_b_half : Rep 1 0 (X - 1) (-1) fun x ξ _ => (x - 1) - (x - 1) ^ 2 * ξ :=
  (((Rep.const (X - 1)).lift (Nat.zero_le 1) le_rfl (by norm_num)).add ((Rep.const (-(X - 1) ^ 2)).mul rep_xi)).of_eq (by simp) (by simp)
    fun x ξ η => by simp only [aeval_X, map_sub, map_neg, map_pow, map_one]; ring

lemma rep_b_int : Rep 1 1 (X ^ 2 - 1) (-1) fun x ξ η => (x ^ 2 - 1) * (1 - (x ^ 2 - 1) * (ξ * η)) :=
  (((Rep.const (X ^ 2 - 1)).lift (Nat.zero_le 1) (Nat.zero_le 1) (by norm_num)).add ((Rep.const (-(X ^ 2 - 1) ^ 2)).mul (rep_xi.mul rep_eta))).of_eq
    (by simp) (by simp) fun x ξ η => by simp only [aeval_X, map_sub, map_neg, map_pow, map_one]; ring

lemma rep_term {m dn j : ℕ} (hi : Even dn → 2 * m ≤ dn) (hj : j < m) :
    Rep (m - 1) (if Even dn then dn / 2 - 1 else dn / 2) (tP m dn j)
      ((-1) ^ j * (aL m j * (cP dn j).coeff (if Even dn then dn / 2 - 1 - j else dn / 2)))
      fun x ξ η => bb dn x ξ η ^ j * (aeval (x - (x ^ 2 - 1) * ξ) (aP m j) * aeval (x - (x ^ 2 - 1) * η) (cP dn j)) := by
  have h1 := rep_u.poly (by norm_num) (p := aP m j) (k := m - 1 - j) (gA_natDegree _ _).1
  have h2 := rep_w.poly (by norm_num) (cP_natDegree dn j)
  by_cases he : Even dn
  · have := hi he
    have h3 := (rep_b_int.pow j).mul (h1.mul h2)
    simp only [he, ite_true, one_pow, mul_one, mul_zero, zero_add, add_zero, bb, tP, bP, aL] at h3 ⊢
    rwa [show j + (m - 1 - j) = m - 1 by omega, show j + (dn / 2 - 1 - j) = dn / 2 - 1 by omega] at h3
  · have h3 := (rep_b_half.pow j).mul (h1.mul h2)
    simp only [he, ite_false, one_pow, mul_one, mul_zero, zero_add, add_zero, bb, tP, bP, aL] at h3 ⊢
    rwa [show j + (m - 1 - j) = m - 1 by omega] at h3

lemma rep_src {m dn : ℕ} (hi : Even dn → 2 * m ≤ dn) (c : ℕ → ℚ) :
    Rep (m - 1) (if Even dn then dn / 2 - 1 else dn / 2) (∑ j ∈ Finset.range m, C (c j) * tP m dn j) (lam m dn c) (srcF m dn c) :=
  Rep.sum _ fun j hj => (rep_term hi (Finset.mem_range.mp hj)).smul (c j)

/-- The product has the bidegree `(2m - 1, 2n - 1)`. -/
lemma rep_ker {m dn : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ dn) (hi : Even dn → 2 * m ≤ dn) (c d : ℕ → ℚ) :
    Rep (2 * m - 1) (dn - 1) (C (kap dn) * (bP dn * ((∑ j ∈ Finset.range m, C (c j) * tP m dn j) * ∑ j ∈ Finset.range m, C (d j) * tP m dn j)))
      (kap dn * (-1 * (lam m dn c * lam m dn d))) (kerF m dn c d) := by
  have h := (rep_src hi c).mul (rep_src hi d)
  by_cases he : Even dn
  · obtain ⟨n, hn'⟩ := he
    have h3 := (rep_b_int.mul h).smul (kap dn)
    have he : Even dn := ⟨n, hn'⟩
    simp only [he, ite_true] at h3
    rw [show 1 + (m - 1 + (m - 1)) = 2 * m - 1 by omega, show 1 + (dn / 2 - 1 + (dn / 2 - 1)) = dn - 1 by omega] at h3
    simp only [bP, he, ite_true]
    exact h3.congr fun x ξ η => by simp only [kerF, bb, he, ite_true]
  · obtain ⟨n, hn'⟩ := Nat.not_even_iff_odd.mp he
    have h3 := (rep_b_half.mul h).smul (kap dn)
    simp only [he, ite_false] at h3
    rw [show 1 + (m - 1 + (m - 1)) = 2 * m - 1 by omega, show 0 + (dn / 2 + dn / 2) = dn - 1 by omega] at h3
    simp only [bP, he, ite_false]
    exact h3.congr fun x ξ η => by simp only [kerF, bb, he, ite_false]

/-! ### The variables `ε = 1 / X` and `c` -/

noncomputable def ue (ε c : ℝ) : ℝ := (ε - c) / (1 - ε * c)

noncomputable def we (ε c : ℝ) : ℝ := (ε + c) / (1 + ε * c)

/-- `B / (1 - ε)`. -/
noncomputable def b1 (dn : ℕ) (ε c : ℝ) : ℝ := if Even dn then (1 + ε) * (1 - c ^ 2) / ((1 - ε * c) * (1 + ε * c)) else (1 - c) / (1 - ε * c)

noncomputable def be (dn : ℕ) (ε c : ℝ) : ℝ := (1 - ε) * b1 dn ε c

noncomputable def srcE (m dn : ℕ) (c : ℕ → ℚ) (ε y : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (c j : ℝ) * (be dn ε y ^ j * (aeval (ue ε y) (aP m j) * aeval (we ε y) (cP dn j)))

/-- `1 / X`. -/
noncomputable def eq' (q : ℝ) : ℝ := 2 * q / (1 + q ^ 2)

lemma eps_eq {q : ℝ} (hq : q ≠ 0) : eq' q = 1 / xq q := by unfold eq' xq; field_simp

lemma eps_abs {q : ℝ} (h : |q| < 1) : |eq' q| < 1 := by
  rw [eq', abs_div, abs_of_pos (show 0 < 1 + q ^ 2 by positivity), div_lt_one (by positivity), abs_mul, abs_two]
  have : 0 < (1 - |q|) ^ 2 := by have : 0 < 1 - |q| := by linarith
                                 positivity
  nlinarith [sq_abs q]

lemma one_sub_pos {ε c : ℝ} (h : |ε| < 1) (hc : |c| ≤ 1) : 0 < 1 - ε * c ∧ 0 < 1 + ε * c := by
  have : |ε * c| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg ε, abs_nonneg c]
  have := abs_lt.mp this
  constructor <;> linarith

lemma ker_eq {m dn : ℕ} (c d : ℕ → ℚ) {q : ℝ} (hq : q ≠ 0) (h1 : |q| < 1) {y : ℝ} (hy : |y| ≤ 1) :
    kerF m dn c d (xq q) (1 / (xq q - y)) (1 / (xq q + y)) = (kap dn : ℝ) * (be dn (eq' q) y * (srcE m dn c (eq' q) y * srcE m dn d (eq' q) y)) := by
  have hx := xq_ne hq
  have h2 := xq_sub_ne hq h1 hy
  have h3 := xq_add_ne hq h1 hy
  have e1 : 1 - 1 / xq q * y = (xq q - y) / xq q := by field_simp
  have e2 : 1 + 1 / xq q * y = (xq q + y) / xq q := by field_simp
  have hu : xq q - (xq q ^ 2 - 1) * (1 / (xq q - y)) = ue (eq' q) y := by
    rw [ue, eps_eq hq, e1]; field_simp; ring
  have hw : xq q - (xq q ^ 2 - 1) * (1 / (xq q + y)) = we (eq' q) y := by
    rw [we, eps_eq hq, e2]; field_simp; ring
  have hb : bb dn (xq q) (1 / (xq q - y)) (1 / (xq q + y)) = be dn (eq' q) y := by
    unfold bb be b1
    rw [eps_eq hq, e1, e2]
    split_ifs <;> field_simp <;> ring
  simp only [kerF, srcF, srcE, hu, hw, hb]

lemma mean_ker (m dn : ℕ) (c d : ℕ → ℚ) {q : ℝ} (hq : q ≠ 0) (h1 : |q| < 1) : mean (kerF m dn c d) q =
    avg fun y => (kap dn : ℝ) * (be dn (eq' q) y * (srcE m dn c (eq' q) y * srcE m dn d (eq' q) y)) := by
  unfold mean avg
  congr 1
  exact intervalIntegral.integral_congr fun t _ => ker_eq c d hq h1 (abs_cos_le_one t)

end ZeroWaves

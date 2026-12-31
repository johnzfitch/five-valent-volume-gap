/-
"The Volume Gap at Five-Valent Vertices", Appendix B: the window `[0, N - 2]` of `H - 1` for every
`N ≠ 1, 3`, with the constant `169/196 = (13/14)² > c_*²`.

The bound is an inequality between two end-weighted resolvent sums. The two end weights are ordered
in the same way, so Chebyshev's sum inequality bounds their product by a sum over
`w₀ w_N = G² / P'(λ)²`, in which the parameter `m` occurs only in the common factor `G²`. This
replaces the paper's bisection in `m`; what is left are the numbers of `StarkWindowsNumeric`.
-/
import VolumeGap.StarkWindowsNumeric
import Mathlib.LinearAlgebra.Lagrange

namespace VolumeGap

open Matrix Finset Module.End

/-! ### Two lemmas on quadratic forms -/

section Forms

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {q a b c : ι → ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma cs_weighted {s : Finset ι} {q c a : ι → ℝ} (hq : ∀ k ∈ s, 0 < q k) :
    (∑ k ∈ s, c k * a k) ^ 2 ≤ (∑ k ∈ s, q k * c k ^ 2) * ∑ k ∈ s, a k ^ 2 / q k :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun k hk => mul_nonneg (hq k hk).le (sq_nonneg _))
    (fun k hk => div_nonneg (sq_nonneg _) (hq k hk).le)
    (fun k hk => by have := (hq k hk).ne'; exact le_of_eq (by field_simp))

omit [Fintype ι] [DecidableEq ι] in
lemma sum_comb_sq (s : Finset ι) (q a b : ι → ℝ) (x y : ℝ) :
    ∑ k ∈ s, (x * a k + y * b k) ^ 2 / q k = x ^ 2 * ∑ k ∈ s, a k ^ 2 / q k +
      2 * x * y * ∑ k ∈ s, a k * b k / q k + y ^ 2 * ∑ k ∈ s, b k ^ 2 / q k := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

omit [DecidableEq ι] in
/-- A positive form on a hyperplane. -/
lemma cut_pos (hq : ∀ k, 0 < q k) (hc : ∑ k, c k * b k = 0) (hB : 0 < ∑ k, b k ^ 2 / q k)
    (h : (∑ k, a k ^ 2 / q k - 1) * ∑ k, b k ^ 2 / q k ≤ (∑ k, a k * b k / q k) ^ 2) :
    (∑ k, c k * a k) ^ 2 ≤ ∑ k, q k * c k ^ 2 := by
  classical
  set A := ∑ k, a k ^ 2 / q k with hA
  set B := ∑ k, b k ^ 2 / q k with hB'
  set C := ∑ k, a k * b k / q k with hC
  have cs := cs_weighted (s := univ) (q := q) (c := c) (a := fun k => 1 * a k + -(C / B) * b k)
    fun k _ => hq k
  rw [sum_comb_sq] at cs
  have e : ∑ k, c k * (1 * a k + -(C / B) * b k) = ∑ k, c k * a k := by
    have : ∀ k, c k * (1 * a k + -(C / B) * b k) = c k * a k - C / B * (c k * b k) := fun k => by ring
    rw [sum_congr rfl fun k _ => this k, sum_sub_distrib, ← mul_sum, hc]; ring
  rw [e, ← hA, ← hB', ← hC] at cs
  have e2 : 1 ^ 2 * A + 2 * 1 * -(C / B) * C + (-(C / B)) ^ 2 * B = A - C ^ 2 / B := by
    field_simp; ring
  rw [e2] at cs
  have : A - C ^ 2 / B ≤ 1 := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hB]; exact h
  exact cs.trans (mul_le_of_le_one_right
    (sum_nonneg fun k _ => mul_nonneg (hq k).le (sq_nonneg _)) this)

/-- A form with one negative eigenvalue, at `k₀`, on a hyperplane; the functional `a` does not see
the negative direction. -/
lemma cut_neg (k₀ : ι) (h0 : q k₀ < 0) (hq : ∀ k, k ≠ k₀ → 0 < q k) (ha : a k₀ = 0)
    (hb : b k₀ ≠ 0) (hc : ∑ k, c k * b k = 0) (hA : ∑ k, a k ^ 2 / q k ≤ 1)
    (hB : ∑ k, b k ^ 2 / q k ≤ 0)
    (h : (∑ k, a k * b k / q k) ^ 2 ≤ (1 - ∑ k, a k ^ 2 / q k) * -∑ k, b k ^ 2 / q k) :
    (∑ k, c k * a k) ^ 2 ≤ ∑ k, q k * c k ^ 2 := by
  set B := ∑ k, b k ^ 2 / q k with hB'
  rw [← add_sum_erase _ (fun k => a k ^ 2 / q k) (mem_univ k₀)] at h hA
  rw [← add_sum_erase _ (fun k => a k * b k / q k) (mem_univ k₀)] at h
  rw [← add_sum_erase _ _ (mem_univ k₀)] at hc hB' ⊢
  rw [← add_sum_erase univ (fun k => q k * c k ^ 2) (mem_univ k₀)]
  simp only [ha, zero_mul, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add] at hA h ⊢
  have hq' : ∀ k ∈ univ.erase k₀, 0 < q k := fun k hk => hq k (ne_of_mem_erase hk)
  have cs := fun x y => cs_weighted (s := univ.erase k₀) (q := q) (c := c)
    (a := fun k => x * a k + y * b k) hq'
  simp only [sum_comb_sq] at cs
  have hE : 0 ≤ ∑ k ∈ univ.erase k₀, q k * c k ^ 2 :=
    sum_nonneg fun k hk => mul_nonneg (hq' k hk).le (sq_nonneg _)
  have e : ∀ x y, ∑ k ∈ univ.erase k₀, c k * (x * a k + y * b k) =
      x * ∑ k ∈ univ.erase k₀, c k * a k + y * ∑ k ∈ univ.erase k₀, c k * b k := fun x y => by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  simp only [e] at cs
  generalize ∑ k ∈ univ.erase k₀, c k * a k = X at *
  generalize ∑ k ∈ univ.erase k₀, c k * b k = V at *
  generalize ∑ k ∈ univ.erase k₀, q k * c k ^ 2 = E at *
  generalize ∑ k ∈ univ.erase k₀, a k ^ 2 / q k = A at *
  generalize ∑ k ∈ univ.erase k₀, a k * b k / q k = C at *
  generalize ∑ k ∈ univ.erase k₀, b k ^ 2 / q k = B' at *
  have hb2 : 0 < b k₀ ^ 2 := by positivity
  set κ := -q k₀ / b k₀ ^ 2 with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) hb2
  have hU : q k₀ * c k₀ ^ 2 = -(κ * V ^ 2) := by
    rw [show V = -(c k₀ * b k₀) by linarith, hκ]; field_simp
  have hB2 : B' * κ = B * κ + 1 := by
    have h0' := h0.ne
    rw [hB', hκ]; field_simp; ring
  have cs1 := cs X (κ * V)
  set U := κ * V ^ 2 with hUdef
  have hU0 : 0 ≤ U := by positivity
  have key : X ^ 2 * A + 2 * X * (κ * V) * C + (κ * V) ^ 2 * B' ≤ X ^ 2 + U := by
    have e1 : (κ * V) ^ 2 * B' = U + (κ * V) ^ 2 * B := by
      rw [hUdef]; linear_combination (κ * V ^ 2) * hB2
    rw [e1]
    have : 0 ≤ (1 - A) * X ^ 2 - 2 * X * (κ * V) * C + -B * (κ * V) ^ 2 := by
      have h1 : 0 ≤ 1 - A := by linarith
      have h2 : 0 ≤ -B := by linarith
      generalize κ * V = y at *
      generalize 1 - A = α at *
      generalize -B = β at *
      rcases h1.eq_or_lt with h3 | h3
      · rw [← h3, zero_mul] at h
        have : C = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
        rw [← h3, this]
        have := mul_nonneg h2 (sq_nonneg y)
        linarith
      · refine nonneg_of_mul_nonneg_right ?_ h3
        have := mul_nonneg (sub_nonneg.2 h) (sq_nonneg y)
        nlinarith [sq_nonneg (α * X - C * y)]
    linarith
  have h1 : (X ^ 2 + U) ^ 2 ≤ E * (X ^ 2 + U) := by
    have e3 : X * X + κ * V * V = X ^ 2 + U := by rw [hUdef]; ring
    rw [e3] at cs1
    exact cs1.trans (mul_le_mul_of_nonneg_left key hE)
  have h2 : X ^ 2 + U ≤ E := by
    rcases (add_nonneg (sq_nonneg X) hU0).eq_or_lt with h3 | h3
    · rw [← h3]; exact hE
    · rw [sq] at h1; exact le_of_mul_le_mul_right h1 h3
  rw [hU]; linarith

end Forms

/-! ### Sums and products over the nodes -/

lemma starkNode_zero_succ (N : ℕ) : starkNode (N + 2) 0 = -((N : ℝ) + 1) := by
  rw [starkNode]; push_cast; ring

lemma starkNode_succ_succ (N k : ℕ) : starkNode (N + 2) (k + 1) = starkNode N k := by
  rw [starkNode, starkNode]; push_cast; ring

lemma starkNode_last (N : ℕ) : starkNode (N + 2) (N + 1) = N + 1 := by
  rw [starkNode]; push_cast; ring

lemma sum_node (f : ℝ → ℝ) (N : ℕ) : ∑ k ∈ range (N + 2), f (starkNode (N + 2) k) =
    f (-((N : ℝ) + 1)) + ∑ k ∈ range N, f (starkNode N k) + f (N + 1) := by
  rw [sum_range_succ, sum_range_succ', starkNode_last, starkNode_zero_succ]
  simp only [starkNode_succ_succ]
  ring

lemma prod_node (f : ℝ → ℝ) (N : ℕ) : ∏ k ∈ range (N + 2), f (starkNode (N + 2) k) =
    f (-((N : ℝ) + 1)) * (∏ k ∈ range N, f (starkNode N k)) * f (N + 1) := by
  rw [prod_range_succ, prod_range_succ', starkNode_last, starkNode_zero_succ]
  simp only [starkNode_succ_succ]
  rw [mul_comm (∏ k ∈ range N, f (starkNode N k))]

/-- `ρ(λ) = 1 / ((λ - 1)² - θ²)`. -/
noncomputable def rho (x : ℝ) : ℝ := 1 / ((x - 1) ^ 2 - 169 / 196)

lemma sum_rho_odd (J : ℕ) : ∑ k ∈ range (2 * J + 1), rho (starkNode (2 * J + 1) k) = oddS ℝ J := by
  induction J with
  | zero => norm_num [rho, starkNode, oddS]
  | succ J ih =>
    rw [show 2 * (J + 1) + 1 = 2 * J + 1 + 2 by ring, sum_node, ih, oddS, oddC, rho, rho]
    push_cast; ring_nf

lemma sum_rho_even (K : ℕ) :
    ∑ k ∈ range (2 * K + 2), rho (starkNode (2 * K + 2) k) = -evenR K := by
  induction K with
  | zero => norm_num [rho, starkNode, evenR, sum_range_succ]
  | succ K ih =>
    rw [show 2 * (K + 1) + 2 = 2 * K + 2 + 2 by ring, sum_node, ih, evenR, rho, rho]
    push_cast; ring_nf

/-- The node polynomial. -/
noncomputable def nodeP (N : ℕ) (z : ℝ) : ℝ := ∏ k ∈ range N, (z - starkNode N k)

lemma nodeP_add_two (N : ℕ) (z : ℝ) : nodeP (N + 2) z = nodeP N z * (z ^ 2 - ((N : ℝ) + 1) ^ 2) := by
  rw [nodeP, prod_node (fun x => z - x)]
  change (z - -((N : ℝ) + 1)) * nodeP N z * (z - (N + 1)) = _
  ring

lemma nodeP_odd (J : ℕ) {x : ℝ} (hx : x ^ 2 = 169 / 196) : nodeP (2 * J + 1) (1 + x) =
    (-1) ^ J * (x + 2 * J + 1) * ∏ i ∈ range J, ((2 * (i : ℝ) + 1) ^ 2 - 169 / 196) := by
  induction J with
  | zero => simp [nodeP, starkNode]; ring
  | succ J ih =>
    rw [show 2 * (J + 1) + 1 = 2 * J + 1 + 2 by ring, nodeP_add_two, ih, prod_range_succ, ← hx]
    push_cast; ring

lemma nodeP_even (K : ℕ) {x : ℝ} (hx : x ^ 2 = 169 / 196) : nodeP (2 * K + 2) (1 + x) =
    (-1) ^ K * (x * (x + 2 * K + 2)) * ∏ i ∈ range K, ((2 * (i : ℝ) + 2) ^ 2 - 169 / 196) := by
  induction K with
  | zero => simp [nodeP, starkNode, prod_range_succ]; ring
  | succ K ih =>
    rw [show 2 * (K + 1) + 2 = 2 * K + 2 + 2 by ring, nodeP_add_two, ih, prod_range_succ, ← hx]
    push_cast; ring

/-- The cross resolvent `∑ (λ - 1) ρ(λ) / P'(λ)`. -/
noncomputable def crossZ (N : ℕ) : ℝ := -(1 / 2) * (1 / nodeP N (1 + 13 / 14) + 1 / nodeP N (1 + -(13 / 14)))

lemma prod_odd_pos (J : ℕ) : 0 < ∏ i ∈ range J, ((2 * (i : ℝ) + 1) ^ 2 - 169 / 196) :=
  prod_pos fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; nlinarith

lemma prod_even_pos (J : ℕ) : 0 < ∏ i ∈ range J, ((2 * (i : ℝ) + 2) ^ 2 - 169 / 196) :=
  prod_pos fun i _ => by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; nlinarith

lemma oddU_eq (J : ℕ) : (4 : ℝ) ^ J * (J.factorial : ℝ) ^ 2 * (2 * J + 1) =
    oddU ℝ J * (∏ i ∈ range J, ((2 * (i : ℝ) + 1) ^ 2 - 169 / 196)) *
      ((2 * J + 1) ^ 2 - 169 / 196) := by
  induction J with
  | zero => norm_num [oddU]
  | succ J ih =>
    have hj : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h2 : (2 * (J : ℝ) + 3) ^ 2 - 169 / 196 ≠ 0 := by nlinarith
    rw [prod_range_succ, oddU, Nat.factorial_succ, pow_succ]
    push_cast
    rw [show 2 * ((J : ℝ) + 1) + 1 = 2 * J + 3 by ring]
    rw [show ∀ u p r f g : ℝ, u * (r / (g * f)) * p * f = u * p * r / g * (f / f) by
      intros; ring]
    rw [div_self h2, mul_one, eq_div_iff (by positivity)]
    linear_combination (2 * (J : ℝ) + 2) ^ 2 * (2 * J + 3) * ih

lemma evenV_eq (K : ℕ) : (2 : ℝ) ^ (2 * K + 1) * ((K + 1).factorial * K.factorial : ℝ) =
    evenV K * (∏ i ∈ range K, ((2 * (i : ℝ) + 2) ^ 2 - 169 / 196)) *
      ((2 * K + 2) ^ 2 - 169 / 196) := by
  induction K with
  | zero => norm_num [evenV]
  | succ K ih =>
    have hj : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h2 : (2 * (K : ℝ) + 4) ^ 2 - 169 / 196 ≠ 0 := by nlinarith
    rw [prod_range_succ, evenV, Nat.factorial_succ (K + 1), Nat.factorial_succ K,
      show 2 * (K + 1) + 1 = 2 * K + 1 + 2 by ring, pow_add]
    rw [Nat.factorial_succ K] at ih
    push_cast at ih ⊢
    rw [show 2 * ((K : ℝ) + 1) + 2 = 2 * K + 4 by ring]
    rw [show ∀ u p r f : ℝ, u * (r / f) * p * f = u * p * r * (f / f) by intros; ring]
    rw [div_self h2, mul_one]
    linear_combination (2 * (K : ℝ) + 2) * (2 * K + 4) * ih

lemma cross_aux_odd {f s Q a b u : ℝ} (hs : s ^ 2 = 1) (hQ : Q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (e : f * (a + b) = 2 * (u * Q * (a * b))) :
    (f * (-(1 / 2) * (1 / (s * a * Q) + 1 / (s * b * Q)))) ^ 2 = u ^ 2 := by
  have h : f * (-(1 / 2) * (1 / (a * Q) + 1 / (b * Q))) = -u := by
    field_simp
    linear_combination -e
  rcases (by simpa using sq_eq_sq_iff_eq_or_eq_neg.1 (hs.trans (one_pow 2).symm) : s = 1 ∨ s = -1) with rfl | rfl
  · rw [one_mul, one_mul, h, neg_sq]
  · have n : ∀ y : ℝ, 1 / (-1 * y * Q) = -(1 / (y * Q)) := fun y => by
      rw [show -1 * y * Q = -(y * Q) by ring, one_div_neg_eq_neg_one_div]
    rw [n, n, ← neg_add, mul_neg, mul_neg, h, neg_neg]

lemma cross_aux_even {f s Q a b u θ : ℝ} (hs : s ^ 2 = 1) (hQ : Q ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hθ : θ ≠ 0) (hab : a - b = 2 * θ) (e : f = u * Q * (a * b)) :
    (f * (-(1 / 2) * (1 / (s * (θ * a) * Q) + 1 / (s * (-θ * b) * Q)))) ^ 2 = u ^ 2 := by
  have n : ∀ y : ℝ, 1 / (-1 * y * Q) = -(1 / (y * Q)) := fun y => by
    rw [show -1 * y * Q = -(y * Q) by ring, one_div_neg_eq_neg_one_div]
  have h : f * (-(1 / 2) * (1 / (θ * a * Q) + 1 / (-θ * b * Q))) = u := by
    rw [show -θ * b * Q = -1 * (θ * b) * Q by ring, n, e]
    field_simp
    linear_combination u * hab
  rcases (by simpa using sq_eq_sq_iff_eq_or_eq_neg.1 (hs.trans (one_pow 2).symm) :
    s = 1 ∨ s = -1) with rfl | rfl
  · rw [one_mul, one_mul, h]
  · rw [n, n, ← neg_add, mul_neg, mul_neg, h, neg_sq]

lemma crossZ_odd (J : ℕ) : ((4 : ℝ) ^ J * (J.factorial : ℝ) ^ 2 * crossZ (2 * J + 1)) ^ 2 =
    oddU ℝ J ^ 2 := by
  have hj : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have hs : ((-1 : ℝ) ^ J) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [crossZ, nodeP_odd J (by norm_num), nodeP_odd J (by norm_num)]
  exact cross_aux_odd hs (prod_odd_pos J).ne' (by positivity) (by linarith)
    (by linear_combination 2 * oddU_eq J)

lemma crossZ_even (K : ℕ) : ((2 : ℝ) ^ (2 * K + 1) * ((K + 1).factorial * K.factorial : ℝ) *
    crossZ (2 * K + 2)) ^ 2 = evenV K ^ 2 := by
  have hj : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hs : ((-1 : ℝ) ^ K) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [crossZ, nodeP_even K (by norm_num), nodeP_even K (by norm_num)]
  exact cross_aux_even hs (prod_even_pos K).ne' (by positivity) (by linarith) (by norm_num)
    (by ring) (by linear_combination evenV_eq K)

/-! ### The binomial sum -/

lemma sum_center (f : ℕ → ℝ) (J : ℕ) : ∑ k ∈ range (2 * J + 1), f k =
    f J + ∑ j ∈ range J, (f (J + 1 + j) + f (J - 1 - j)) := by
  rw [show 2 * J + 1 = J + 1 + J by ring, sum_range_add, sum_range_succ, sum_add_distrib,
    sum_range_reflect f J]
  ring

lemma oddB_fst (J j : ℕ) (hj : j ≤ J) :
    (oddB ℝ J j).1 * (((J + j).factorial : ℝ) * (J - j).factorial) ^ 2 = ((J.factorial : ℝ) ^ 2) ^ 2 := by
  induction j with
  | zero => simp [oddB]; ring
  | succ j ih =>
    have h := ih (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, J = j + 1 + d := ⟨J - (j + 1), by omega⟩
    rw [← h, show j + 1 + d - (j + 1) = d by omega, show j + 1 + d - j = d + 1 by omega,
      show j + 1 + d + (j + 1) = j + 1 + d + j + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ d]
    simp only [oddB]
    push_cast
    have : ((j : ℝ) + 1 + d + j + 1) ≠ 0 := by positivity
    field_simp
    ring

lemma oddB_snd (J : ℕ) (j : ℕ) :
    (oddB ℝ J j).2 = 1 / (1 - 169 / 196) + ∑ i ∈ range j, oddC ℝ i * (oddB ℝ J (i + 1)).1 := by
  induction j with
  | zero => simp [oddB]
  | succ j ih => rw [sum_range_succ, ← add_assoc, ← ih]; simp only [oddB]

lemma sum_rho_dq (J : ℕ) :
    ∑ k ∈ range (2 * J + 1), rho (starkNode (2 * J + 1) k) *
      (((J.factorial : ℝ) ^ 2) ^ 2 / starkDq (2 * J + 1) k ^ 2) = (oddB ℝ J J).2 := by
  rw [sum_center, oddB_snd]
  congr 1
  · have hf : (0 : ℝ) < J.factorial := by positivity
    rw [starkDq, show 2 * J + 1 - 1 - J = J by omega, ← sq, div_self (by positivity), rho, starkNode]
    push_cast
    norm_num
  · refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    have h := oddB_fst J (j + 1) (by omega)
    have d1 : starkDq (2 * J + 1) (J + 1 + j) = ((J + (j + 1)).factorial : ℝ) * (J - (j + 1)).factorial := by
      rw [starkDq]; congr 3 <;> omega
    have d2 : starkDq (2 * J + 1) (J - 1 - j) = ((J + (j + 1)).factorial : ℝ) * (J - (j + 1)).factorial := by
      rw [starkDq, mul_comm]; congr 3 <;> omega
    rw [d1, d2, ← h, mul_div_cancel_right₀ _ (by positivity), ← add_mul]
    congr 1
    have hc : ((J - 1 - j : ℕ) : ℝ) = J - 1 - j := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    rw [rho, rho, starkNode, starkNode, hc, oddC]
    push_cast
    congr 2 <;> ring

end VolumeGap

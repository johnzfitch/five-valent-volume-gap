/-
The nodes `-b, -b + 2, …, b`, the weights `rayW`, `rayZ`, `restWeight` on them, and the comparison of
monic orthogonal polynomials on two grids that are shifted by one.
-/
import SharpSlope.ExtRatio

namespace SharpSlope

open Finset Polynomial ThreeSpin

theorem sum_nodes (a : ℕ) (f : ℤ → ℚ) : ∑ y ∈ nodes a, f y = ∑ i ∈ range (a + 1), f (2 * i - a) := by
  symm
  refine sum_nbij' (fun i : ℕ => 2 * (i : ℤ) - a) (fun y => ((y + a) / 2).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [nodes, mem_filter, mem_Icc, mem_range] at *; omega
  · intro i hi; simp only [nodes, mem_filter, mem_Icc, mem_range] at *; omega
  · intro i hi; simp only [mem_range] at *; omega
  · intro i hi; simp only [nodes, mem_filter, mem_Icc] at *; omega
  · intro i _; rfl

theorem mem_nodes {a : ℕ} {y : ℤ} : y ∈ nodes a ↔ -(a : ℤ) ≤ y ∧ y ≤ a ∧ (y - a) % 2 = 0 := by
  simp only [nodes, mem_filter, mem_Icc, and_assoc]

theorem exists_of_mem_nodes {a : ℕ} {y : ℤ} (hy : y ∈ nodes a) : ∃ i ≤ a, y = 2 * (i : ℤ) - a := by
  rw [mem_nodes] at hy; exact ⟨((y + a) / 2).toNat, by omega, by omega⟩

theorem card_nodes (a : ℕ) : (nodes a).card = a + 1 := by
  have := sum_nodes a (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_range] at this
  exact_mod_cast this

theorem nodes_subset {a b : ℕ} (hab : a ≤ b) (hpar : a % 2 = b % 2) : nodes a ⊆ nodes b := by
  intro y hy; rw [mem_nodes] at *; omega

theorem rayZ_node {a i : ℕ} : rayZ a (2 * (i : ℤ) - a) = (a.choose i : ℚ) := by
  unfold rayZ; congr 2; omega

theorem quad_pos {a b j : ℕ} (hab : a ≤ b) (hj : 1 ≤ j) {y : ℤ} (hy : y ∈ nodes a) :
    0 < ((b : ℚ) + 2 * j) ^ 2 - (y : ℚ) ^ 2 := by
  rw [mem_nodes] at hy
  have h1 : (y : ℚ) ≤ a := by exact_mod_cast hy.2.1
  have h2 : -(a : ℚ) ≤ y := by exact_mod_cast hy.1
  have h3 : (a : ℚ) ≤ b := by exact_mod_cast hab
  have h4 : (1 : ℚ) ≤ j := by exact_mod_cast hj
  nlinarith

theorem evenW_restWeight {a b : ℕ} (hab : a ≤ b) (m k : ℕ) : EvenW (nodes a) (restWeight b m a k) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [mem_nodes] at *; omega
  · obtain ⟨i, hi, rfl⟩ := exists_of_mem_nodes hy
    unfold restWeight
    rw [show -(2 * (i : ℤ) - a) = 2 * ((a - i : ℕ) : ℤ) - a by omega, rayZ_node, rayZ_node,
      Nat.choose_symm hi]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    push_cast [hi]; ring
  · obtain ⟨i, hi, rfl⟩ := exists_of_mem_nodes hy
    unfold restWeight
    rw [rayZ_node]
    refine mul_pos (by exact_mod_cast Nat.choose_pos hi) (prod_pos fun j hj => ?_)
    rw [mem_Ioc] at hj
    exact quad_pos hab (by omega) hy

theorem evenW_rayW (b m : ℕ) : EvenW (nodes b) (rayW b m) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · rw [mem_nodes] at *; omega
  · unfold rayW; refine prod_congr rfl fun j _ => ?_
    push_cast; ring
  · unfold rayW
    refine prod_pos fun j hj => ?_
    rw [mem_Icc] at hj
    exact quad_pos le_rfl hj.1 hy

theorem restWeight_succ {b m a k : ℕ} (hkm : k ≤ m) (y : ℤ) : restWeight b (m + 1) a k y =
    restWeight b m a k y * (((b : ℚ) + 2 * (m + 1)) ^ 2 - (y : ℚ) ^ 2) := by
  unfold restWeight
  rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hkm, prod_insert (by simp)]
  push_cast; ring

theorem restWeight_self {b a k : ℕ} (y : ℤ) : restWeight b k a k y = rayZ a y := by
  simp [restWeight]

theorem le_of_mem_nodes {a : ℕ} {d : ℚ} (h : (a : ℚ) ≤ d) : ∀ y ∈ nodes a, (y : ℚ) ≤ d := by
  intro y hy; rw [mem_nodes] at hy
  exact le_trans (by exact_mod_cast hy.2.1) h

theorem lt_of_mem_nodes {a : ℕ} {d : ℚ} (h : (a : ℚ) < d) : ∀ y ∈ nodes a, (y : ℚ) < d := by
  intro y hy; rw [mem_nodes] at hy
  exact lt_of_le_of_lt (by exact_mod_cast hy.2.1) h

/-- All nodes but the last are to the left of it. -/
theorem card_filter_nodes (a : ℕ) : a ≤ ((nodes a).filter fun y : ℤ => (y : ℚ) < (a : ℚ)).card := by
  have : (nodes a).erase a ⊆ (nodes a).filter fun y : ℤ => (y : ℚ) < (a : ℚ) := by
    intro y hy
    rw [mem_erase, mem_nodes] at hy
    rw [mem_filter, mem_nodes]
    refine ⟨hy.2, ?_⟩
    exact_mod_cast lt_of_le_of_ne hy.2.2.1 hy.1
  have h2 := card_le_card this
  rw [card_erase_of_mem (by rw [mem_nodes]; omega), card_nodes] at h2
  omega

/-- The next coefficient after a shift of the argument. -/
theorem taylor_next {r : ℚ[X]} {i : ℕ} (hm : r.Monic) (hd : r.natDegree = i + 1) (t : ℚ) :
    (taylor t r).coeff i = r.coeff i + t * (i + 1) := by
  have h1 : r.coeff (i + 1) = 1 := by have := hm.coeff_natDegree; rwa [hd] at this
  rw [taylor_coeff, eval_eq_sum_range' (n := 2)]
  · simp only [sum_range_succ, sum_range_zero, hasseDeriv_coeff]
    rw [show 1 + i = i + 1 by ring, h1]
    simp; ring
  · have := natDegree_hasseDeriv_le r i
    omega

/-- Two grids that are shifted by `t`: the monic orthogonal polynomials agree. -/
theorem shift_coeff {N N' : Finset ℤ} {W W' : ℤ → ℚ} (hW : ∀ y ∈ N, 0 < W y) {j : ℕ}
    (hj : j ≤ N.card) {p r : ℚ[X]} (hp : IsOP N W j p) (hr : IsOP N' W' j r) {c : ℚ} (hc : c ≠ 0)
    (t : ℤ) (hs : ∀ f : ℤ → ℚ, ∑ y ∈ N', W' y * f y = c * ∑ x ∈ N, W x * f (x + t)) {i : ℕ}
    (hi : j = i + 1) : p.coeff i = r.coeff i + t * (i + 1) := by
  have h : IsOP N W j (taylor (t : ℚ) r) := by
    refine ⟨?_, by rw [natDegree_taylor, hr.deg], fun q hq => ?_⟩
    · have := hr.monic; unfold Monic at *; rwa [leadingCoeff_taylor]
    · have h1 := hr.orth (taylor (-(t : ℚ)) q) (by rwa [degree_taylor])
      unfold ip at h1 ⊢
      rw [hs] at h1
      rw [← (mul_eq_zero.1 h1).resolve_left hc]
      refine sum_congr rfl fun x _ => ?_
      simp only [taylor_eval]
      push_cast
      rw [show ((x : ℚ) + t + -t) = x by ring]
  rw [hp.unique hW hj h, taylor_next hr.monic (by rw [hr.deg, hi])]

/-- `(a+1+y) Z_{a+1}(y) = 2(a+1) Z_a(y-1)` and the mirror image, summed over the grids. -/
theorem sum_shift_up (a : ℕ) (g : ℤ → ℚ) (hg : g (-((a : ℤ) + 1)) = 0) :
    ∑ y ∈ nodes (a + 1), g y = ∑ x ∈ nodes a, g (x + 1) := by
  rw [sum_nodes, sum_nodes, sum_range_succ']
  rw [show 2 * ((0 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ) = -((a : ℤ) + 1) by push_cast; ring, hg, add_zero]
  exact sum_congr rfl fun i _ => by congr 1; push_cast; ring

theorem sum_shift_down (a : ℕ) (g : ℤ → ℚ) (hg : g ((a : ℤ) + 1) = 0) :
    ∑ y ∈ nodes (a + 1), g y = ∑ x ∈ nodes a, g (x + -1) := by
  rw [sum_nodes, sum_nodes, sum_range_succ]
  rw [show 2 * ((a + 1 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 by push_cast; ring, hg, add_zero]
  exact sum_congr rfl fun i _ => by congr 1; push_cast; ring

theorem rayZ_up {a : ℕ} {x : ℤ} (hx : x ∈ nodes a) :
    ((a : ℚ) + 1 + (x + 1)) * rayZ (a + 1) (x + 1) = 2 * (a + 1) * rayZ a x := by
  obtain ⟨i, hi, rfl⟩ := exists_of_mem_nodes hx
  rw [show 2 * (i : ℤ) - a + 1 = 2 * ((i + 1 : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ) by push_cast; ring,
    rayZ_node, rayZ_node]
  have := Nat.add_one_mul_choose_eq a i
  have : ((a : ℚ) + 1) * (a.choose i) = ((a + 1).choose (i + 1)) * (i + 1) := by exact_mod_cast this
  push_cast; linear_combination (-2 : ℚ) * this

theorem rayZ_down {a : ℕ} {x : ℤ} (hx : x ∈ nodes a) :
    ((a : ℚ) + 1 - (x + -1)) * rayZ (a + 1) (x + -1) = 2 * (a + 1) * rayZ a x := by
  obtain ⟨i, hi, rfl⟩ := exists_of_mem_nodes hx
  rw [show 2 * (i : ℤ) - a + -1 = 2 * ((i : ℕ) : ℤ) - ((a + 1 : ℕ) : ℤ) by push_cast; ring,
    rayZ_node, rayZ_node]
  have := Nat.choose_mul_succ_eq a i
  have h2 : ((a.choose i : ℕ) : ℚ) * (a + 1) = ((a + 1).choose i) * ((a + 1 - i : ℕ) : ℚ) := by
    exact_mod_cast this
  rw [Nat.cast_sub (by omega)] at h2
  push_cast at *; linear_combination (-2 : ℚ) * h2

end SharpSlope

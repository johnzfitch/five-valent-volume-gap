/-
Helper for Section 4.1 of "The Three-Spin Limit of the Five-Valent Volume Operator": the solution with
a zero first row, and the case in which the full rectangle is retained.

* `rayR_eq`: `rayR` as a sum over the indices of the nodes;
* `zeroRow`: the resonant part that makes the first row vanish, `∑ h² ≤ R ‖r‖²`;
* `ray_row`: the bound (11), `2m + 1 ≤ (R + 1/4) μ²`;
* `ray_full`: `8 ≤ μ²` for `a + |M| ≤ 2m`;
* `rayR_le_wedge`: `R ≤ (π²/12) w(0)/w(A)`.
-/
import ThreeSpin.InverseBasis

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

lemma mem_nodes {b : ℕ} {x : ℤ} : x ∈ nodes b ↔ (-(b : ℤ) ≤ x ∧ x ≤ b) ∧ (x - b) % 2 = 0 := by
  unfold nodes; rw [mem_filter, mem_Icc]

/-- A sum over the nodes in indices. -/
lemma inv_sum_nodes {b : ℕ} (f : ℤ → ℝ) :
    ∑ x ∈ nodes b, f x = ∑ k : Fin (b + 1), f (2 * (k : ℕ) - b) := by
  refine (sum_nbij (fun k : Fin (b + 1) => (2 * (k : ℕ) - b : ℤ)) (fun k _ => ?_)
    (fun k _ l _ h => Fin.ext (by dsimp only at h; omega)) (fun x hx => ?_) fun _ _ => rfl).symm
  · have := k.2; rw [mem_nodes]; omega
  · have := mem_nodes.1 (mem_coe.1 hx)
    exact ⟨⟨((x + b) / 2).toNat, by omega⟩, mem_coe.2 (mem_univ _), by dsimp only; omega⟩

lemma nd_cast (b k : ℕ) : ((2 * (k : ℕ) - b : ℤ) : ℝ) = nd b k := by unfold nd; push_cast; ring

lemma rayR_eq (b m : ℕ) (k₀ : Fin (b + 1)) : ((rayR b m (2 * (k₀ : ℕ) - b) : ℚ) : ℝ) =
    ∑ k ∈ univ.erase k₀, wR b m (nd b k) / ((nd b k - nd b k₀) ^ 2 * wR b m (nd b k₀)) := by
  unfold rayR
  rw [Rat.cast_sum]
  refine (sum_nbij (fun k : Fin (b + 1) => (2 * (k : ℕ) - b : ℤ)) (fun k hk => ?_)
    (fun k _ l _ h => Fin.ext (by dsimp only at h; omega)) (fun x hx => ?_) fun k _ => ?_).symm
  · have := k.2
    rw [mem_erase, mem_nodes]
    exact ⟨fun h => (mem_erase.1 hk).1 (Fin.ext (by omega)), by omega⟩
  · have hx := mem_erase.1 (mem_coe.1 hx)
    have := mem_nodes.1 hx.2
    refine ⟨⟨((x + b) / 2).toNat, by omega⟩, mem_coe.2 (mem_erase.2 ⟨fun h => hx.1 ?_, mem_univ _⟩),
      by dsimp only; omega⟩
    rw [← h]; dsimp only; omega
  · rw [← nd_cast, ← nd_cast, ← rayW_cast, ← rayW_cast]; push_cast; rfl

section Row

variable {a b m : ℕ}

/-- **The solution with a zero first row.** -/
theorem zeroRow (hab : a < b) (hpar : a % 2 = b % 2) {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
    {c : ℝ} (hc : 0 < c) (h0 : ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b m (nd b k)) {R : ℝ}
    (hR : ∀ y ∈ nodes a, (rayR b m y : ℝ) ≤ R) (q : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    ∃ h : Fin (a + 1) → ℝ, (∀ l, ξ (matchIx hab l) 0 * h l + ∑ k ∈ univ.erase (matchIx hab l),
      ξ k 0 * (q k l / (nd b k + nd a l)) = 0) ∧ ∑ l, h l ^ 2 ≤ R * sqn q := by
  refine ⟨fun l => -(∑ k ∈ univ.erase (matchIx hab l), ξ k 0 * (q k l / (nd b k + nd a l))) /
    ξ (matchIx hab l) 0, fun l => ?_, ?_⟩
  · have := (h0 (matchIx hab l)).1.ne'
    field_simp; ring
  unfold sqn
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun l _ => ?_
  set ν := matchIx hab l with hν
  have hy : nd a l = -nd b ν := by rw [nd_matchIx hab hpar, neg_neg]
  have hR' : ∑ k ∈ univ.erase ν, (ξ k 0 / (nd b k + nd a l)) ^ 2 ≤ R * ξ ν 0 ^ 2 := by
    have h1 := hR (2 * (ν : ℕ) - b) (by
      rw [mem_nodes, hν]; unfold matchIx; have := l.2; dsimp only; omega)
    rw [rayR_eq] at h1
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
    rw [sum_mul]
    refine sum_congr rfl fun k _ => ?_
    have := (wR_pos (b := b) (m := m) (nd_abs_le ν.2)).ne'
    rw [div_pow, (h0 k).2, (h0 ν).2, hy, ← sub_eq_add_neg, div_mul_eq_div_div]
    field_simp
  have hcs := sum_mul_sq_le_sq_mul_sq (univ.erase ν) (fun k => ξ k 0 / (nd b k + nd a l))
    (fun k => q k l)
  have hν0 := pow_pos (h0 ν).1 2
  beta_reduce
  rw [neg_div, neg_sq, div_pow, div_le_iff₀ hν0]
  have hsub : ∑ k ∈ univ.erase ν, q k l ^ 2 ≤ ∑ k, q k l ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => sq_nonneg _
  calc (∑ k ∈ univ.erase ν, ξ k 0 * (q k l / (nd b k + nd a l))) ^ 2
      = (∑ k ∈ univ.erase ν, ξ k 0 / (nd b k + nd a l) * q k l) ^ 2 := by
        congr 1; exact sum_congr rfl fun k _ => by ring
    _ ≤ _ := hcs
    _ ≤ (R * ξ ν 0 ^ 2) * ∑ k, q k l ^ 2 :=
      mul_le_mul hR' hsub (sum_nonneg fun _ _ => sq_nonneg _)
        ((sum_nonneg fun _ _ => sq_nonneg _).trans hR')
    _ = _ := by ring

/-- The solution on the rectangle, with the resonant part `h`. -/
noncomputable def raySolve (hab : a < b) (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ)
    (χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) (r : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ)
    (h : Fin (a + 1) → ℝ) : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ :=
  solve (fun k : Fin (b + 1) => nd b k) (fun l : Fin (a + 1) => nd a l) (matchIx hab) ξ χ r h

lemma rayZ'_raySolve (hab : a < b) (hpar : a % 2 = b % 2)
    {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ} {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (ψ₀ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (h : Fin (a + 1) → ℝ) :
    rayZ' b m a (raySolve hab ξ χ (rayZ' b m a ψ₀) h) = rayZ' b m a ψ₀ :=
  sumOp_solve hξ hχ (nodeMatch hab hpar) ψ₀ h

lemma sqn_raySolve_le (hab : a < b) (hpar : a % 2 = b % 2)
    {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ} {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (r : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (h : Fin (a + 1) → ℝ) :
    sqn (raySolve hab ξ χ r h) ≤ 1 / 4 * sqn r + ∑ l, h l ^ 2 :=
  sqn_solve_le hξ hχ (nodeMatch hab hpar) r h

lemma sqn_le_of_sq_le {ψ φ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ}
    (h : ∀ i j, φ i j ^ 2 ≤ ψ i j ^ 2) : sqn φ ≤ sqn ψ :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

/-- **The bound (11).** -/
theorem ray_row (hab : a < b) (hpar : a % 2 = b % 2) {M : ℤ} {R : ℝ}
    (hR : ∀ y ∈ nodes a, (rayR b m y : ℝ) ≤ R) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * m) a M)) μ) (h0 : μ ≠ 0) :
    2 * (m : ℝ) + 1 ≤ (R + 1 / 4) * μ ^ 2 := by
  have hM := ray_parity hμ
  obtain ⟨ξ, hξ, c, hc, hξ0⟩ := inv_ray_basis b m
  obtain ⟨χ, hχ⟩ := spin_basis a
  have hR0 : 0 ≤ R := by
    refine le_trans ?_ (hR a (by rw [mem_nodes]; omega))
    have := rayR_eq b m ⟨(a + b) / 2, by omega⟩
    rw [show (2 * (((⟨(a + b) / 2, by omega⟩ : Fin (b + 1)) : ℕ) : ℤ) - b) = a by
      dsimp only; omega] at this
    rw [this]
    exact sum_nonneg fun k _ => div_nonneg (wR_pos (nd_abs_le k.2)).le
      (mul_nonneg (sq_nonneg _) (wR_pos (nd_abs_le (by omega))).le)
  rw [← sizeP_mul_sizeS_succ]
  refine ray_bound (by linarith) (sizeS_pos (by omega)) (fun ψ₀ hψ₀ => ?_) hμ h0
  obtain ⟨h, h1, h2⟩ := zeroRow hab hpar hc hξ0 hR (invHat ξ χ (rayZ' b m a ψ₀))
  set ψ := raySolve hab ξ χ (rayZ' b m a ψ₀) h with hψ
  have hrow : ∀ j, ψ 0 j = 0 := fun j => by
    rw [hψ, raySolve, solve_apply]
    exact sum_eq_zero fun l _ => by rw [h1 l, mul_zero]
  obtain ⟨φ, p1, p2, p3⟩ := ray_solution hM hψ₀ (rayZ'_raySolve hab hpar hξ hχ ψ₀ h) fun j _ _ => hrow j
  refine ⟨φ, p1, p2, fun i j hij => ?_, ?_⟩
  · have hs : Src m a M i j := by by_contra hs; exact hij (p1 i j hs)
    have hi : i ≠ 0 := fun hi => hij (by
      have := p3 0 j; rw [← hψ, hrow j, zero_pow two_ne_zero] at this; rw [hi]; exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
    have hi' : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.2 fun h => hi (Fin.ext h)
    exact (sizeS_mono (by omega) (by omega)).trans (wt_src_ge hM hs).2
  · refine (sqn_le_of_sq_le p3).trans ((sqn_raySolve_le hab hpar hξ hχ _ h).trans ?_)
    rw [sqn_hat hξ hχ] at h2
    linarith

/-- **The full rectangle.** -/
theorem ray_full (hab : a < b) (hpar : a % 2 = b % 2) (hm : 1 ≤ m) {M : ℤ}
    (h : (a : ℤ) + |M| ≤ 2 * m) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * m) a M)) μ) (h0 : μ ≠ 0) : 8 ≤ μ ^ 2 := by
  have hM := ray_parity hμ
  obtain ⟨ξ, hξ, -⟩ := inv_ray_basis b m
  obtain ⟨χ, hχ⟩ := spin_basis a
  have key := ray_bound (K := 1 / 4) (s := sizeS m) (by norm_num) (sizeS_pos hm)
    (fun ψ₀ hψ₀ => ?_) hμ h0
  · rw [sizeP_mul_sizeS hm] at key
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨φ, p1, p2, p3⟩ := ray_solution hM hψ₀ (rayZ'_raySolve hab hpar hξ hχ ψ₀ 0) fun j ho hs =>
    absurd ⟨by unfold rL idxG; have := abs_le.1 (show |M| ≤ 2 * m - a by linarith); omega,
      by unfold rL idxG; have := abs_le.1 (show |M| ≤ 2 * m - a by linarith); omega, ho⟩ hs
  refine ⟨φ, p1, p2, fun i j hij => ?_, ?_⟩
  · have hs : Src m a M i j := by by_contra hs; exact hij (p1 i j hs)
    exact (sizeS_mono (by omega) (by omega)).trans (wt_src_ge hM hs).2
  · refine (sqn_le_of_sq_le p3).trans ((sqn_raySolve_le hab hpar hξ hχ _ 0).trans ?_)
    simp

end Row

/-! ### The implication (12) -/

lemma wR_anti {b m : ℕ} {x y : ℝ} (h : |x| ≤ |y|) (hy : |y| ≤ b) : wR b m y ≤ wR b m x :=
  prod_le_prod₀ (fun j hj => (wR_factor_pos (mem_Icc.1 hj).1 hy).le)
    fun j _ => by have := sq_le_sq.2 h; linarith

lemma rayR_le_wedge {a b m : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) {y : ℤ} (hy : y ∈ nodes a) :
    (rayR b m y : ℝ) ≤ Real.pi ^ 2 / 12 * (wR b m 0 / wR b m a) := by
  have h := mem_nodes.1 hy
  set k₀ : Fin (b + 1) := ⟨((y + b) / 2).toNat, by omega⟩ with hk₀
  have e : y = 2 * (k₀ : ℕ) - b := by rw [hk₀]; dsimp only; omega
  have hya : |nd b k₀| ≤ |(a : ℝ)| := by
    rw [← nd_cast, ← e, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a), abs_le]
    exact ⟨by exact_mod_cast h.1.1, by exact_mod_cast h.1.2⟩
  have hab' : |(a : ℝ)| ≤ b := by
    rw [abs_of_nonneg (Nat.cast_nonneg a)]; exact_mod_cast hab.le
  have hWa := wR_pos (m := m) hab'
  have hW0 : 0 < wR b m 0 := wR_pos (by simp)
  rw [e, rayR_eq, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_inv_sq_le k₀) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have h1 : wR b m (nd b k) ≤ wR b m 0 := wR_anti (by simp) (nd_abs_le k.2)
  have h2 := wR_anti (m := m) hya hab'
  have h3 : 0 < (nd b k - nd b k₀) ^ 2 := by
    have := nd_sub_sq_ge (b := b) fun h' => (mem_erase.1 hk).1 (Fin.ext h'); linarith
  calc _ ≤ wR b m 0 / ((nd b k - nd b k₀) ^ 2 * wR b m a) := by gcongr
    _ = _ := by field_simp

end ThreeSpin

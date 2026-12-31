/-
Helper for Sections 4 to 6 of "The Three-Spin Limit of the Five-Valent Volume Operator": the
eigenbases of the two chains, the match of their nodes, and the bound (11).

* `wR b m x = ∏ ((b + 2j)² - x²)`, the real form of `rayW`;
* `inv_ray_basis`: the eigenbasis of the first chain with positive first entries, whose squares are
  `c · wR` at the nodes `2k - b`;
* `spin_basis`: an eigenbasis of the second chain;
* `matchIx`, `nodeMatch`: the node `-y` of the first chain;
* `ray_bound`: `1 ≤ K / (sizeP m · s) μ²` from preimages with `‖ψ‖² ≤ K ‖r‖²` on sites with `D² ≥ s`;
* `sum_inv_sq_le`: `∑_{u ≠ v} 1/(2(u - v))² ≤ π²/12`.
-/
import ThreeSpin.InverseSize
import Mathlib.NumberTheory.ZetaValues

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

/-- The real form of `rayW`. -/
noncomputable def wR (b m : ℕ) (x : ℝ) : ℝ := ∏ j ∈ Icc 1 m, (((b : ℝ) + 2 * j) ^ 2 - x ^ 2)

lemma rayW_cast (b m : ℕ) (x : ℤ) : ((rayW b m x : ℚ) : ℝ) = wR b m x := by
  unfold rayW wR; push_cast; rfl

lemma wR_neg (b m : ℕ) (x : ℝ) : wR b m (-x) = wR b m x := by
  unfold wR; exact prod_congr rfl fun _ _ => by ring

lemma wR_factor_pos {b j : ℕ} {x : ℝ} (hj : 1 ≤ j) (hx : |x| ≤ b) :
    0 < ((b : ℝ) + 2 * j) ^ 2 - x ^ 2 := by
  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have := sq_abs x
  have := abs_nonneg x
  nlinarith

lemma wR_pos {b m : ℕ} {x : ℝ} (hx : |x| ≤ b) : 0 < wR b m x :=
  prod_pos fun _ hj => wR_factor_pos (mem_Icc.1 hj).1 hx

/-- The node `2k - b`. -/
noncomputable def nd (b k : ℕ) : ℝ := 2 * (k : ℝ) - b

lemma starkNode_eq_nd (b k : ℕ) : starkNode (b + 1) k = nd b k := by
  unfold starkNode nd; push_cast; ring

lemma nd_abs_le {b k : ℕ} (hk : k < b + 1) : |nd b k| ≤ b := by
  have : (k : ℝ) ≤ b := by exact_mod_cast (by omega : k ≤ b)
  have h0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold nd; rw [abs_le]; constructor <;> linarith

lemma nd_sub (b k k' : ℕ) : nd b k - nd b k' = 2 * ((k : ℝ) - k') := by unfold nd; ring

lemma stark_ratio {b m k : ℕ} (hk : k < b + 1) :
    starkDt (b + 1) m k / starkDq (b + 1) k = (1 / 4) ^ m * wR b m (nd b k) := by
  have hn := nd_abs_le hk
  rw [abs_le] at hn
  rw [starkDt_eq, starkDq_eq hk, starkNode_eq_nd]
  have e : (((b + 1 : ℕ) : ℝ) - 1) / 2 = b / 2 := by push_cast; ring
  rw [e, gammaPair_add (by linarith) (by linarith),
    mul_div_cancel_left₀ _ (gammaPair_pos (by linarith) (by linarith)).ne']
  unfold wR
  have : ∀ s : ℕ, ∏ j ∈ range s, (((b : ℝ) / 2 + 1 + j) ^ 2 - (nd b k / 2) ^ 2) =
      (1 / 4) ^ s * ∏ j ∈ Icc 1 s, (((b : ℝ) + 2 * j) ^ 2 - nd b k ^ 2) := fun s => by
    induction s with
    | zero => simp
    | succ s ih => rw [prod_range_succ, ih, prod_Icc_succ_top (by omega)]; push_cast; ring
  exact this m

/-- **The eigenbasis of the first chain** with positive first entries. -/
theorem inv_ray_basis (b m : ℕ) : ∃ ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ,
    EigBasis (stark (b + 1) m) (fun k => nd b k) ξ ∧
      ∃ c : ℝ, 0 < c ∧ ∀ k, 0 < ξ k 0 ∧ ξ k 0 ^ 2 = c * wR b m (nd b k) := by
  obtain ⟨ψ, h1, h2, ⟨c, hc, h3⟩, -⟩ :=
    stark_eigenbasis (N := b + 1) (by omega) (Nat.cast_nonneg (α := ℝ) m)
  have hcomp : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0 := fun i j => by
    have e : Matrix.of ψ * (Matrix.of ψ)ᵀ = 1 := by
      ext k l; rw [Matrix.mul_apply, Matrix.one_apply]; exact h2 k l
    have e' : (Matrix.of ψ)ᵀ * Matrix.of ψ = 1 := mul_eq_one_comm.1 e
    have := congrFun (congrFun e' i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  have hW : ∀ k : Fin (b + 1), 0 < c * (1 / 4) ^ m * wR b m (nd b k) := fun k =>
    mul_pos (by positivity) (wR_pos (nd_abs_le k.2))
  have h3' : ∀ k : Fin (b + 1), ψ k 0 ^ 2 = c * (1 / 4) ^ m * wR b m (nd b k) := fun k => by
    have := h3 k
    rw [stark_ratio k.2, ← mul_assoc] at this
    exact this
  have hne : ∀ k, ψ k 0 ≠ 0 := fun k h => by
    have h4 := h3' k; rw [h, zero_pow two_ne_zero] at h4; exact (hW k).ne h4
  set σ : Fin (b + 1) → ℝ := fun k => if 0 < ψ k 0 then 1 else -1 with hσ
  have hσ2 : ∀ k, σ k * σ k = 1 := fun k => by rw [hσ]; dsimp only; split_ifs <;> norm_num
  refine ⟨Matrix.of fun k => σ k • ψ k, EigBasis.of_family (jacobi_isHermitian _ _) (fun k => ?_)
    (fun k l => ?_) (fun i j => ?_), c * (1 / 4) ^ m, by positivity, fun k => ⟨?_, ?_⟩⟩
  · have := h1 k
    rw [starkNode_eq_nd] at this
    rw [mulVec_smul, this, smul_comm]
  · rw [smul_dotProduct, dotProduct_smul, h2]
    split_ifs with h
    · rw [h, smul_eq_mul, smul_eq_mul, mul_one, hσ2]
    · simp
  · rw [← hcomp]
    refine sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination ψ k i * ψ k j * hσ2 k
  · rw [of_apply, Pi.smul_apply, smul_eq_mul, hσ]
    dsimp only
    split_ifs with h
    · linarith
    · have := lt_of_le_of_ne (not_lt.1 h) (hne k); linarith
  · rw [of_apply, Pi.smul_apply, smul_eq_mul, mul_pow, sq (σ k), hσ2, one_mul, h3']

/-- An eigenbasis of the second chain. -/
theorem spin_basis (a : ℕ) : ∃ χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ,
    EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ := by
  obtain ⟨-, χ, h1, h2, h3⟩ := nodeChain_spin a
  exact ⟨_, EigBasis.of_family (jacobi_isHermitian _ _)
    (fun k => by rw [h1, starkNode_eq_nd]) h2 h3⟩

/-! ### The match of the nodes -/

/-- The index of the node `-y` in the first chain. -/
def matchIx {a b : ℕ} (hab : a < b) (l : Fin (a + 1)) : Fin (b + 1) :=
  ⟨(a + b) / 2 - l, by have := l.2; omega⟩

lemma nd_matchIx {a b : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) (l : Fin (a + 1)) :
    nd b (matchIx hab l) = -nd a l := by
  have h : 2 * ((matchIx hab l : ℕ) : ℝ) = a + b - 2 * l := by
    have : 2 * ((matchIx hab l : ℕ) : ℤ) = a + b - 2 * l := by
      unfold matchIx; have := l.2; dsimp only; omega
    exact_mod_cast this
  unfold nd; linarith

lemma nd_sub_sq_ge {b k k' : ℕ} (h : k ≠ k') : 4 ≤ (nd b k - nd b k') ^ 2 := by
  rw [nd_sub]
  have : (1 : ℝ) ≤ ((k : ℝ) - k') ^ 2 := by
    have h : (1 : ℤ) ≤ ((k : ℤ) - k') ^ 2 := by
      have : (k : ℤ) - k' ≠ 0 := by omega
      have := sq_pos_of_ne_zero this; omega
    exact_mod_cast h
  nlinarith

lemma nodeMatch {a b : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) :
    NodeMatch (fun k : Fin (b + 1) => nd b k) (fun l : Fin (a + 1) => nd a l) (matchIx hab) := by
  refine ⟨fun l => by rw [nd_matchIx hab hpar]; ring, fun k l h => ?_⟩
  have := nd_matchIx hab hpar l
  rw [show nd a l = -nd b (matchIx hab l) by linarith, ← sub_eq_add_neg]
  exact nd_sub_sq_ge fun h' => h (Fin.ext h')

/-! ### From norms on the rectangle to the eigenvalue -/

section Bound

variable {b m a : ℕ} {M : ℤ}

lemma sizeP_mul_sqn_le (hM : (a + M) % 2 = 0) {ψ₀ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ}
    (h : OnSrc m M ψ₀) : sizeP m * sqn (rayZ' b m a ψ₀) ≤
      ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), invWt m a M i j * rayZ' b m a ψ₀ i j ^ 2 := by
  unfold sqn
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases ht : Tgt m a M i j
  · exact mul_le_mul_of_nonneg_right ((sizeP_mono (by omega)).trans (wt_tgt_ge hM ht)) (sq_nonneg _)
  · rw [rayZ'_eq_zero_of_src hM h i j ht]; simp

lemma sum_div_wt_le {ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ} {s : ℝ} (hs : 0 < s)
    (h : ∀ (i : Fin (b + 1)) (j : Fin (a + 1)), ψ i j ≠ 0 → s ≤ invWt m a M i j) :
    ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), ψ i j ^ 2 / invWt m a M i j ≤ 1 / s * sqn ψ := by
  unfold sqn
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases h0 : ψ i j = 0
  · rw [h0]; simp
  · rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hs (h i j h0)) (sq_nonneg _)

theorem ray_bound {K s μ : ℝ} (hK : 0 ≤ K) (hs : 0 < s)
    (H : ∀ ψ₀ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, OnSrc m M ψ₀ →
      ∃ ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, OnSrc m M ψ ∧ rayZ' b m a ψ = rayZ' b m a ψ₀ ∧
        (∀ (i : Fin (b + 1)) (j : Fin (a + 1)), ψ i j ≠ 0 → s ≤ invWt m a M i j) ∧
        sqn ψ ≤ K * sqn (rayZ' b m a ψ₀))
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * m) a M)) μ) (h0 : μ ≠ 0) :
    sizeP m * s ≤ K * μ ^ 2 := by
  have hM := ray_parity hμ
  have hP := sizeP_pos m
  have := ray_inverse (κ := K / (sizeP m * s)) (fun ψ₀ h => by
    obtain ⟨ψ, h1, h2, h3, h4⟩ := H ψ₀ h
    refine ⟨ψ, h1, h2, (sum_div_wt_le hs h3).trans ?_⟩
    calc 1 / s * sqn ψ ≤ 1 / s * (K * sqn (rayZ' b m a ψ₀)) := by gcongr
      _ = K / (sizeP m * s) * (sizeP m * sqn (rayZ' b m a ψ₀)) := by field_simp
      _ ≤ _ := by gcongr; exact sizeP_mul_sqn_le hM h) hμ h0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  linarith

end Bound

/-! ### The sum of the inverse squares -/

lemma sum_range_inv_sq_le (n : ℕ) : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two
  have h1 : ∑ j ∈ range (n + 1), 1 / (j : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
    sum_le_hasSum _ (fun _ _ => by positivity) h
  rw [sum_range_succ'] at h1
  push_cast at h1
  simpa using h1

/-- A sum over the nodes other than `k₀`, by the distance on the two sides. -/
lemma sum_erase_sides {N k₀ : ℕ} (hk : k₀ < N) (f : ℕ → ℝ) :
    ∑ k ∈ (range N).erase k₀, f k =
      ∑ j ∈ range k₀, f (k₀ - 1 - j) + ∑ j ∈ range (N - 1 - k₀), f (k₀ + 1 + j) := by
  have h1 : (range N).erase k₀ = range k₀ ∪ (Ico (k₀ + 1) N) := by
    ext k; simp only [mem_erase, mem_range, mem_union, mem_Ico]; omega
  rw [h1, sum_union (by
    rw [Finset.disjoint_left]; intro k; simp only [mem_range, mem_Ico]; omega),
    sum_range_reflect, sum_Ico_eq_sum_range]
  congr 1
  rw [show N - (k₀ + 1) = N - 1 - k₀ by omega]

lemma sum_univ_erase {N : ℕ} (k₀ : Fin N) (f : ℕ → ℝ) :
    ∑ k ∈ univ.erase k₀, f k = ∑ k ∈ (range N).erase k₀, f k := by
  refine sum_nbij (fun k => (k : ℕ)) (fun k hk => ?_) (fun k _ l _ h => Fin.ext h) (fun k hk => ?_)
    fun _ _ => rfl
  · exact mem_erase.2 ⟨fun h => (mem_erase.1 hk).1 (Fin.ext h), mem_range.2 k.2⟩
  · have := mem_erase.1 (mem_coe.1 hk)
    exact ⟨⟨k, mem_range.1 this.2⟩, mem_coe.2 (mem_erase.2 ⟨fun h => this.1 (by rw [← h]),
      mem_univ _⟩), rfl⟩

lemma sum_inv_sq_le {b : ℕ} (k₀ : Fin (b + 1)) :
    ∑ k ∈ univ.erase k₀, 1 / (nd b k - nd b k₀) ^ 2 ≤ Real.pi ^ 2 / 12 := by
  rw [sum_univ_erase k₀ fun k => 1 / (nd b k - nd b k₀) ^ 2, sum_erase_sides k₀.2]
  have h1 := sum_range_inv_sq_le k₀
  have h2 := sum_range_inv_sq_le (b + 1 - 1 - k₀)
  have e1 : ∑ j ∈ range (k₀ : ℕ), 1 / (nd b ((k₀ : ℕ) - 1 - j) - nd b k₀) ^ 2 =
      1 / 4 * ∑ j ∈ range (k₀ : ℕ), 1 / ((j : ℝ) + 1) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.1 hj
    rw [nd_sub, Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * ((k₀ : ℝ) - (1 + j) - k₀) = -(2 * (j + 1)) by ring]
    field_simp; norm_num
  have e2 : ∑ j ∈ range (b + 1 - 1 - k₀), 1 / (nd b ((k₀ : ℕ) + 1 + j) - nd b k₀) ^ 2 =
      1 / 4 * ∑ j ∈ range (b + 1 - 1 - k₀), 1 / ((j : ℝ) + 1) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [nd_sub]
    push_cast
    have : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [show 2 * ((k₀ : ℝ) + 1 + j - k₀) = 2 * (j + 1) by ring]
    field_simp; norm_num
  rw [e1, e2]; linarith

end ThreeSpin

/-
Helper for Section 7 of "The Sharp Slope on Every Fixed-Difference Ray" (Theorem 1.2): the two ends of
a finite second chain and the lift from one end.

* `fin_entry_rev`: the entries of the eigenvectors from the last site;
* `dt_ratio`: the weights `starkDt` differ by a factor of at most `1.05` for `n ≥ 24 a²`;
* `fin_end_product`: the products of the two end entries, against those of the spin `a/2`;
* `endF`: the lift of a combination of the polynomials of the test, from an end with the first entries
  `f`; `endF_off`, `endF_img`, `endF_cost`: its support, its image and its cost.
-/
import SharpSlope.FiniteBasis
import ThreeSpin.WideFull

namespace SharpSlope

open Matrix Finset Module.End UniformGap ThreeSpin UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

/-! ### The last site -/

/-- The links read from the last site. -/
noncomputable def revLink (a : ℕ) (n : ℝ) (j : ℕ) : ℝ := starkLink (a + 1) n (a + 1 - j)

/-- Their squares. -/
noncomputable def revS (a : ℕ) (n : ℝ) (j : ℕ) : ℝ := revLink a n j ^ 2

lemma revS_zero (a : ℕ) (n : ℝ) : revS a n 0 = 0 := by
  unfold revS revLink starkLink starkSq
  rw [Nat.sub_zero, sub_self, zero_mul, zero_div, Real.sqrt_zero]; norm_num

lemma revLink_ne {a : ℕ} {n : ℝ} (hn : 1 ≤ n) (j : Fin (a + 1)) : linkProd (revLink a n) j ≠ 0 :=
  linkProd_ne_zero (N := a + 1) (fun k h1 h2 => by
    unfold revLink; exact starkLink_ne_zero (zero_le_one.trans hn) _ (by omega) (by omega)) j.2

section Chain

variable {a : ℕ} {n : ℝ} {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}

lemma eig_vec {y : ℕ → ℝ} (hχ : EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ) (l : Fin (a + 1)) :
    jacobi (a + 1) y *ᵥ χ l = nd a l • χ l := by
  funext i
  have h1 := congrFun (congrFun hχ.eig l) i
  rw [diagonal_mul, Matrix.mul_apply] at h1
  rw [Pi.smul_apply, smul_eq_mul, ← h1]
  change ∑ k, jacobi (a + 1) y i k * χ l k = _
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  congr 1
  exact congrFun (congrFun hχ.symm k) i

lemma eig_col_orth {y : ℕ → ℝ} (hχ : EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ)
    (i j : Fin (a + 1)) : ∑ l, χ l i * χ l j = if i = j then 1 else 0 := by
  have := congrFun (congrFun hχ.right i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  exact this

lemma fin_entry_rev (hχ : EigBasis (jacobi (a + 1) (starkLink (a + 1) n)) (fun k => nd a k) χ)
    (l j : Fin (a + 1)) :
    χ l j.rev * linkProd (revLink a n) j = χ l (Fin.last a) * pv (revS a n) j (nd a l) := by
  have h := jacobi_reverse (eig_vec hχ l)
  have := jacobi_eigenvector_entry (by omega) h j
  rw [show (Fin.rev ⟨0, by omega⟩ : Fin (a + 1)) = Fin.last a from Fin.ext (by simp)] at this
  exact this

/-- One step of the weights. -/
lemma dt_step (hn : 1 ≤ n) (ha : 1 ≤ a) (hna : 24 * (a : ℝ) ^ 2 ≤ n) {l : ℕ} (hl : l < a) :
    (1 - 1 / (24 * a)) * starkDt (a + 1) n l ≤ starkDt (a + 1) n (l + 1) ∧
      (1 - 1 / (24 * a)) * starkDt (a + 1) n (l + 1) ≤ starkDt (a + 1) n l := by
  have h := dt_succ hn hl
  have p1 := dt_pos hn (l := l) hl.le
  have p2 := dt_pos hn (l := l + 1) hl
  have hl' : (l : ℝ) + 1 ≤ a := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set δ : ℝ := 1 / (24 * a) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδn : (a : ℝ) ≤ δ * n := by
    rw [hδ, one_div, le_inv_mul_iff₀ (by positivity)]; linarith
  have k1 : (1 - δ) * (n + a - l) ≤ n + 1 + l := by
    nlinarith [mul_nonneg hδ0 (by linarith : (0 : ℝ) ≤ a - l)]
  have k2 : (1 - δ) * (n + 1 + l) ≤ n + a - l := by
    nlinarith [mul_nonneg hδ0 (by linarith : (0 : ℝ) ≤ 1 + l)]
  have q1 : 0 < n + a - l := by linarith
  have q2 : 0 < n + 1 + l := by linarith
  constructor
  · refine le_of_mul_le_mul_right ?_ q1
    rw [h]
    calc _ = starkDt (a + 1) n l * ((1 - δ) * (n + a - l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k1 p1.le
  · refine le_of_mul_le_mul_right ?_ q2
    rw [← h]
    calc _ = starkDt (a + 1) n (l + 1) * ((1 - δ) * (n + 1 + l)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k2 p2.le

theorem dt_ratio (hn : 1 ≤ n) (ha : 1 ≤ a) (hna : 24 * (a : ℝ) ^ 2 ≤ n) {l l' : ℕ} (hl : l ≤ a)
    (hl' : l' ≤ a) : starkDt (a + 1) n l ≤ 105 / 100 * starkDt (a + 1) n l' := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set δ : ℝ := 1 / (24 * a) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 / 24 := by
    rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have key : ∀ k, k ≤ a → ∀ l, l + k ≤ a →
      (1 - δ) ^ k * starkDt (a + 1) n l ≤ starkDt (a + 1) n (l + k) ∧
        (1 - δ) ^ k * starkDt (a + 1) n (l + k) ≤ starkDt (a + 1) n l := by
    intro k
    induction k with
    | zero => intro _ l _; simp
    | succ k ih =>
      intro hk l hlk
      obtain ⟨i1, i2⟩ := ih (by omega) l (by omega)
      obtain ⟨j1, j2⟩ := dt_step hn ha hna (l := l + k) (by omega)
      rw [← hδ] at j1 j2
      have p : 0 ≤ (1 - δ) ^ k := pow_nonneg (by linarith) k
      rw [pow_succ, ← add_assoc]
      constructor
      · calc _ = (1 - δ) * ((1 - δ) ^ k * starkDt (a + 1) n l) := by ring
          _ ≤ (1 - δ) * starkDt (a + 1) n (l + k) := mul_le_mul_of_nonneg_left i1 (by linarith)
          _ ≤ _ := j1
      · calc _ = (1 - δ) ^ k * ((1 - δ) * starkDt (a + 1) n (l + k + 1)) := by ring
          _ ≤ (1 - δ) ^ k * starkDt (a + 1) n (l + k) := mul_le_mul_of_nonneg_left j2 p
          _ ≤ _ := i2
  have hpow : ∀ k, k ≤ a → 23 / 24 ≤ (1 - δ) ^ k := fun k hk => by
    have h1 := one_add_mul_le_pow (a := -δ) (by linarith) k
    have h2 : (k : ℝ) * δ ≤ 1 / 24 := by
      have : (k : ℝ) ≤ a := by exact_mod_cast hk
      calc (k : ℝ) * δ ≤ a * δ := by gcongr
        _ = 1 / 24 := by rw [hδ]; field_simp
    rw [← sub_eq_add_neg] at h1
    linarith
  have p := dt_pos hn hl
  have fin : ∀ X Y : ℝ, 0 < X → ∀ k, k ≤ a → (1 - δ) ^ k * X ≤ Y → X ≤ 105 / 100 * Y :=
    fun X Y hX k hk h => by nlinarith [mul_le_mul_of_nonneg_right (hpow k hk) hX.le]
  rcases le_total l l' with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact fin _ _ p k (by omega) (key k (by omega) l hl').1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact fin _ _ p k (by omega) (key k (by omega) l' hl).2

/-- **The products of the two end entries** are proportional for two chains with the same nodes. -/
theorem fin_end_product {y y' : ℕ → ℝ} {χ' : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}
    (hχ : EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ)
    (hχ' : EigBasis (jacobi (a + 1) y') (fun k => nd a k) χ')
    (hy : ∀ i, 1 ≤ i → i < a + 1 → y' i ≠ 0) :
    ∃ κ : ℝ, ∀ l, χ l 0 * χ l (Fin.last a) = κ * (χ' l 0 * χ' l (Fin.last a)) := by
  refine ⟨linkProd y a / linkProd y' a, fun l => ?_⟩
  have h1 := jacobi_end_product (by omega) (eig_vec hχ) (eig_col_orth hχ) l
  have h2 := jacobi_end_product (by omega) (eig_vec hχ') (eig_col_orth hχ') l
  have h3 : linkProd y' a ≠ 0 := linkProd_ne_zero (N := a + 1) hy (by omega)
  change χ l 0 * χ l (Fin.last a) * _ = linkProd y a at h1
  change χ' l 0 * χ' l (Fin.last a) * _ = linkProd y' a at h2
  set P := ∏ k ∈ univ.erase l, (nd a l - nd a k)
  have hP : P ≠ 0 := fun h => h3 (by rw [← h2, h, mul_zero])
  refine mul_right_cancel₀ hP ?_
  rw [h1, mul_assoc, h2, div_mul_cancel₀ _ h3]

end Chain

/-! ### The lift from one end -/

section End

variable {a b m : ℕ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ η : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ} {f : Fin (a + 1) → ℝ} {Λ s s' : ℕ → ℝ}

/-- The polynomial of the second chain that belongs to the row `i`. -/
noncomputable def rowG (a : ℕ) (t : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (i : ℕ) (l : Fin (a + 1)) : ℝ :=
  ∑ r ∈ range (a + 1), if i ≤ r then α r * t r i * pv (spinS a) (r - i) (nd a l) else 0

/-- The lift from one end, in the basis `η` of the second chain with the first entries `f`. -/
noncomputable def endF (m : ℕ) (η : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) (f : Fin (a + 1) → ℝ)
    (t : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (i : Fin (b + 1)) (j : Fin (a + 1)) : ℝ :=
  (-1) ^ (i : ℕ) * LX b m i * ∑ l, η l j * (f l * rowG a t α i l)

lemma pair_poly (hc : ∀ i j, ∑ l, η l i * η l j = if i = j then 1 else 0)
    (he : ∀ l j, η l j * Λ j = f l * pv s' j (nd a l)) {R : ℕ} (hR : R ≤ a) {j : Fin (a + 1)}
    (hj : ¬((j : ℕ) ≤ R ∧ (j : ℕ) % 2 = R % 2)) {g : Fin (a + 1) → ℝ} (hg : g ∈ opU a s' R) :
    ∑ l, η l j * (f l * g l) = 0 := by
  refine Submodule.span_induction (p := fun g _ => ∑ l, η l j * (f l * g l) = 0) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨r, h1, h2, rfl⟩
    have e : ∀ l, η l j * (f l * pv s' r (nd a l)) = Λ r * (η l j * η l ⟨r, by omega⟩) := fun l => by
      rw [← he l ⟨r, by omega⟩]; ring
    simp only [e]
    rw [← mul_sum, hc, ite_eq_right (fun h => hj (by rw [h]; exact ⟨h1, h2⟩)), mul_zero]
  · simp
  · intro g g' _ _ h h'
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    rw [h, h', add_zero]
  · intro c g _ h
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_zero c, ← h, mul_sum]
    exact sum_congr rfl fun l _ => by ring

lemma endF_off (hc : ∀ i j, ∑ l, η l i * η l j = if i = j then 1 else 0)
    (he : ∀ l j, η l j * Λ j = f l * pv s' j (nd a l)) (h0 : s' 0 = 0) {t : ℕ → ℕ → ℝ} {α : ℕ → ℝ}
    {i : Fin (b + 1)} {j : Fin (a + 1)}
    (h : ∀ r ≤ a, (i : ℕ) + j ≤ r → ((i : ℕ) + j) % 2 = r % 2 → α r = 0) :
    endF m η f t α i j = 0 := by
  unfold endF rowG
  refine mul_eq_zero_of_right _ ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun r hr => ?_
  have hr' := mem_range.1 hr
  by_cases hi : (i : ℕ) ≤ r
  · by_cases hj : (j : ℕ) ≤ r - i ∧ (j : ℕ) % 2 = (r - i) % 2
    · rw [h r (by omega) (by omega) (by omega)]; simp
    · have := pair_poly hc he (R := r - i) (by omega) hj (op_span (s := spinS a) spinS_zero h0 (r - i))
      rw [← mul_zero (α r * t r i), ← this, mul_sum]
      exact sum_congr rfl fun l _ => by rw [ite_eq_left hi]; ring
  · exact sum_eq_zero fun l _ => by rw [ite_eq_right hi]; ring

/-- The rows of the lift, resolved in the basis. -/
lemma endF_row (hr : ∀ l l', ∑ j, η l j * η l' j = if l = l' then 1 else 0) (t : ℕ → ℕ → ℝ)
    (α : ℕ → ℝ) (i : Fin (b + 1)) (l : Fin (a + 1)) :
    ∑ j, endF m η f t α i j * η l j = (-1) ^ (i : ℕ) * LX b m i * (f l * rowG a t α i l) := by
  unfold endF
  simp_rw [mul_assoc, ← mul_sum]
  congr 2
  simp_rw [sum_mul]
  rw [sum_comm]
  calc _ = ∑ l', f l' * rowG a t α i l' * (if l' = l then 1 else 0) := by
        refine sum_congr rfl fun l' _ => ?_
        rw [← hr l' l, mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = _ := by simp

lemma endF_img (hab : a < b) (hpar : a % 2 = b % 2)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (hr : ∀ l l', ∑ j, η l j * η l' j = if l = l' then 1 else 0) {W : ℝ} {t : ℕ → ℕ → ℝ}
    (ht : ∀ r ≤ a, LiftData hab m ξ χ s W r (t r)) (α : ℕ → ℝ) (l : Fin (a + 1)) :
    ∑ i : Fin (b + 1), ∑ j, endF m η f t α i j * (ξ (matchIx hab l) i * η l j) =
      ξ (matchIx hab l) 0 * f l * ∑ r ∈ range (a + 1), α r * pv s r (nd a l) := by
  have e : ∀ i : Fin (b + 1), ∑ j, endF m η f t α i j * (ξ (matchIx hab l) i * η l j) =
      ξ (matchIx hab l) 0 * f l * (fun i : ℕ => pv (sX b m) i (nd a l) * rowG a t α i l) i :=
    fun i => by
    have h1 := stark_entry hξ (matchIx hab l) i
    rw [nd_matchIx hab hpar, pv_neg] at h1
    have : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; norm_num
    calc _ = ξ (matchIx hab l) i * ∑ j, endF m η f t α i j * η l j := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = (-1) ^ (i : ℕ) * (f l * rowG a t α i l) * (ξ (matchIx hab l) i * LX b m i) := by
          rw [endF_row hr]; ring
      _ = _ := by
          rw [h1]
          linear_combination (f l * rowG a t α i l * ξ (matchIx hab l) 0 *
            pv (sX b m) i (nd a l)) * this
  rw [sum_congr rfl fun i _ => e i, ← mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => pv (sX b m) i (nd a l) * rowG a t α i l) (b + 1)]
  unfold rowG
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_range.1 hr
  rw [(ht r (by omega)).1 l, mul_sum]
  symm
  refine sum_subset_zero_on_sdiff (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
  · have := mem_range.1 hi; exact mem_range.2 (by omega)
  · have := mem_sdiff.1 hi
    rw [mem_range, mem_range] at this
    rw [ite_eq_right (by omega), mul_zero]
  · have := mem_range.1 hi
    rw [ite_eq_left (by omega)]; ring

lemma rowG_norm (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ) (t : ℕ → ℕ → ℝ)
    (α : ℕ → ℝ) (i : ℕ) : ∑ l, χ l 0 ^ 2 * rowG a t α i l ^ 2 =
      ∑ r ∈ range (a + 1), if i ≤ r then (α r * t r i) ^ 2 * LY a (r - i) ^ 2 else 0 := by
  set c : ℕ → ℝ := fun r => if i ≤ r then α r * t r i * LY a (r - i) else 0 with hc
  have e : ∀ l, χ l 0 * rowG a t α i l =
      ∑ r ∈ range (a + 1), c r * (if h : r - i < a + 1 then χ l ⟨r - i, h⟩ else 0) := fun l => by
    unfold rowG
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.1 hr
    rw [hc]
    dsimp only
    split_ifs with h1 h2
    · have := spin_entry hχ l ⟨r - i, h2⟩
      dsimp only at this
      linear_combination (-(α r * t r i)) * this
    · omega
    · ring
    · ring
  simp_rw [← mul_pow, e, sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have hr' := mem_range.1 hr
  rw [sum_comm]
  have o : ∀ r' ∈ range (a + 1), ∑ l, c r * (if h : r - i < a + 1 then χ l ⟨r - i, h⟩ else 0) *
      (c r' * (if h : r' - i < a + 1 then χ l ⟨r' - i, h⟩ else 0)) = if r' = r then c r * c r else 0 :=
    fun r' hr2 => by
    have hr2' := mem_range.1 hr2
    have q : ∑ l, c r * (if h : r - i < a + 1 then χ l ⟨r - i, h⟩ else 0) *
        (c r' * (if h : r' - i < a + 1 then χ l ⟨r' - i, h⟩ else 0)) =
        c r * c r' * (if r - i = r' - i then 1 else 0) := by
      have := eig_col_orth hχ ⟨r - i, by omega⟩ ⟨r' - i, by omega⟩
      simp only [Fin.mk.injEq] at this
      rw [← this, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]; ring
    rw [q]
    by_cases h : r' = r
    · rw [h]; simp
    · rw [ite_eq_right h]
      by_cases k1 : i ≤ r
      · by_cases k2 : i ≤ r'
        · rw [ite_eq_right (by omega), mul_zero]
        · rw [show c r' = 0 from ite_eq_right k2]; ring
      · rw [show c r = 0 from ite_eq_right k1]; ring
  rw [sum_congr rfl o, sum_ite_eq' (range (a + 1)) r, ite_eq_left hr, hc]
  dsimp only
  split_ifs <;> ring

/-- The cost of the lift, if `f²` is at most `C₁` times the weight of the spin. -/
lemma endF_cost (hab : a < b) (hr : ∀ l l', ∑ j, η l j * η l' j = if l = l' then 1 else 0)
    (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ) {W C₁ : ℝ} (hC : 0 ≤ C₁)
    (hf : ∀ l, f l ^ 2 ≤ C₁ * χ l 0 ^ 2) {t : ℕ → ℕ → ℝ}
    (ht : ∀ r ≤ a, LiftData hab m ξ χ s W r (t r)) (α : ℕ → ℝ) :
    ∑ i : Fin (b + 1), ∑ j, cas m i * endF m η f t α i j ^ 2 ≤
      C₁ * (W * ∑ r ∈ range (a + 1), α r ^ 2 * opB (fun l => sg hab ξ χ l ^ 2) s r r) := by
  have hcas : ∀ i : ℕ, 0 ≤ cas m i := fun i => by unfold cas; positivity
  -- one row
  have e1 : ∀ i : Fin (b + 1), ∑ j, endF m η f t α i j ^ 2 =
      LX b m i ^ 2 * ∑ l, (f l * rowG a t α i l) ^ 2 := fun i => by
    have h1 : ∀ j, endF m η f t α i j ^ 2 =
        ∑ l, (-1) ^ (i : ℕ) * LX b m i * (f l * rowG a t α i l) * (endF m η f t α i j * η l j) :=
      fun j => by
      rw [sq]
      nth_rw 1 [endF]
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun l _ => by ring
    simp_rw [h1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [← mul_sum, endF_row hr]
    have : ((-1 : ℝ) ^ (i : ℕ)) * (-1) ^ (i : ℕ) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (LX b m i ^ 2 * (f l * rowG a t α i l) ^ 2) * this
  have e2 : ∀ i : Fin (b + 1), ∑ j, cas m i * endF m η f t α i j ^ 2 ≤
      (fun i : ℕ => C₁ * ∑ r ∈ range (a + 1), if i ≤ r then
        α r ^ 2 * (cas m i * t r i ^ 2 * (LX b m i ^ 2 * LY a (r - i) ^ 2)) else 0) i := fun i => by
    rw [← mul_sum, e1]
    have h1 : ∑ l, (f l * rowG a t α i l) ^ 2 ≤ C₁ * ∑ l, χ l 0 ^ 2 * rowG a t α i l ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hf l) (sq_nonneg _)
    rw [rowG_norm hχ] at h1
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (hcas i)).trans
      (le_of_eq ?_)
    dsimp only
    simp_rw [mul_sum]
    exact sum_congr rfl fun r _ => by split_ifs <;> ring
  refine (sum_le_sum fun i _ => e2 i).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => C₁ * ∑ r ∈ range (a + 1), if i ≤ r then
        α r ^ 2 * (cas m i * t r i ^ 2 * (LX b m i ^ 2 * LY a (r - i) ^ 2)) else 0) (b + 1), ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr' := mem_range.1 hr
  have := mul_le_mul_of_nonneg_left (ht r (by omega)).2 (sq_nonneg (α r))
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
  rw [mul_sum]
  symm
  refine sum_subset_zero_on_sdiff (fun i hi => ?_) (fun i hi => ?_) fun i hi => ?_
  · have := mem_range.1 hi; exact mem_range.2 (by omega)
  · have := mem_sdiff.1 hi
    rw [mem_range, mem_range] at this
    rw [ite_eq_right (by omega)]
  · have := mem_range.1 hi
    rw [ite_eq_left (by omega)]

end End

end SharpSlope

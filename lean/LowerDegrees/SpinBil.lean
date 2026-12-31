/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): the bounds (7.5)
and (7.6) for the inverse `R₀` of `Z` off the diagonal, as bounds on the bilinear form
`spinB x y = ⟨x, R₀ y⟩` by the forms `spinQ` and `spinL` of the two Casimir operators.
-/
import LowerDegrees.SpinForm
import LowerDegrees.SpinPrincipal
import LowerDegrees.SpinHilbert

namespace LowerDegrees

open Matrix Finset Module.End UniformGap ThreeSpin SharpSlope UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

/-- The two eigenbases with the hypotheses that are used throughout. -/
structure SpinData (a b m : ℕ) (n : ℝ) (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ)
    (χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) : Prop where
  hab : a < b
  hpar : a % 2 = b % 2
  hm : 1 ≤ m
  hn : 1 ≤ n
  hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ
  hξ0 : ∀ k, 0 < ξ k 0
  hχ : EigBasis (jacobi (a + 1) (starkLink (a + 1) n)) (fun k => nd a k) χ
  hχ0 : ∃ C : ℝ, 0 < C ∧ ∀ k, χ k 0 ^ 2 = C * (starkDt (a + 1) n k / starkDq (a + 1) k)
  hDy : (b : ℝ) + 1 ≤ spinDy a n

variable {a b m : ℕ} {n : ℝ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}

/-- `⟨x, ℓ(ℓ + 1) x⟩`. -/
noncomputable def spinQ (m : ℕ) (x : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) : ℝ :=
  ∑ i : Fin (b + 1), ∑ j, cas m i * x i j ^ 2
/-- `⟨x, k(k + 1) x⟩`. -/
noncomputable def spinL (n : ℝ) (x : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) : ℝ :=
  ∑ i, ∑ j : Fin (a + 1), spinLam n j * x i j ^ 2

/-- `⟨x, R₀ y⟩`. -/
noncomputable def spinB (hab : a < b) (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ)
    (χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) (x y : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) : ℝ :=
  ∑ l, ∑ k ∈ univ.erase (matchIx hab l), invHat ξ χ x k l * invHat ξ χ y k l / (nd b k + nd a l)

/-- The column `l` of the coefficients, as a function on `ℕ`. -/
noncomputable def spinCol (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ)
    (χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) (x : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ)
    (l : Fin (a + 1)) (k : ℕ) : ℝ := if h : k < b + 1 then invHat ξ χ x ⟨k, h⟩ l else 0

theorem spinCol_eq (x : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (l : Fin (a + 1)) (k : Fin (b + 1)) :
    spinCol ξ χ x l k = invHat ξ χ x k l := dite_eq_left k.2

namespace SpinData

variable (D : SpinData a b m n ξ χ) (x y : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ)

include D

theorem Dx_ge : (b : ℝ) + 1 ≤ Dlt b m := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast D.hm
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  unfold Dlt; nlinarith

theorem Dx_pos : 0 < Dlt b m := lt_of_lt_of_le (by positivity) D.Dx_ge
theorem Dy_pos : 0 < spinDy a n := lt_of_lt_of_le (by positivity) D.hDy

/-- The rows and the columns in the node coordinates of the other axis. -/
theorem row_norm (i : Fin (b + 1)) : ∑ j, x i j ^ 2 = ∑ l, (∑ k, ξ k i * invHat ξ χ x k l) ^ 2 := by
  have := sum_row_unhat (ξ := ξ) D.hχ (invHat ξ χ x) i
  rwa [unhat_hat D.hξ D.hχ] at this

omit D in
theorem hat_transpose : invHat χ ξ xᵀ = (invHat ξ χ x)ᵀ := by
  unfold invHat
  rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]

theorem col_norm (j : Fin (a + 1)) : ∑ i, x i j ^ 2 = ∑ k, (∑ l, χ l j * invHat ξ χ x k l) ^ 2 := by
  have := sum_row_unhat (ξ := χ) D.hξ (invHat χ ξ xᵀ) j
  rw [unhat_hat D.hχ D.hξ, hat_transpose] at this
  exact this

theorem spinQ_eq : spinQ m x = ∑ l, spinE b (Dlt b m) (spinCol ξ χ x l) := by
  unfold spinQ
  simp_rw [← mul_sum, D.row_norm x, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← spin_form_x D.hm D.hξ D.hξ0]
  refine sum_congr rfl fun i _ => ?_
  congr 2
  exact sum_congr rfl fun k _ => by rw [spinCol_eq, mul_comm]

/-- The form of the second Casimir on the row `k` of the coefficients. -/
theorem spinL_ge : ∃ F : Fin (b + 1) → ℝ, spinL n x = ∑ k, F k ∧ (∀ k, 0 ≤ F k) ∧
    ∀ k l, spinDy a n * invHat ξ χ x k l ^ 2 ≤ F k := by
  obtain ⟨C, hC, h0⟩ := D.hχ0
  refine ⟨fun k => ∑ j : Fin (a + 1), spinLam n j * (∑ l, invHat ξ χ x k l * χ l j) ^ 2, ?_, fun k => ?_,
    fun k l => ?_⟩
  · unfold spinL
    rw [sum_comm]
    simp_rw [← mul_sum, D.col_norm x, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    congr 2
    exact sum_congr rfl fun l _ => mul_comm _ _
  · exact sum_nonneg fun j _ => mul_nonneg (spinLam_pos D.hn j).le (sq_nonneg _)
  · set G : ℕ → ℝ := fun l => if h : l < a + 1 then invHat ξ χ x k ⟨l, h⟩ else 0 with hG
    have hGe : ∀ l : Fin (a + 1), G l = invHat ξ χ x k l := fun l => dite_eq_left l.2
    have := spin_form_y D.hn D.hχ hC h0 G (Nat.lt_succ_iff.1 l.2)
    simpa only [hGe] using this

theorem spinQ_nonneg : 0 ≤ spinQ m x := sum_nonneg fun i _ => sum_nonneg fun _ _ =>
  mul_nonneg (cas_pos D.hm i).le (sq_nonneg _)
theorem spinL_nonneg : 0 ≤ spinL n x := sum_nonneg fun _ _ => sum_nonneg fun j _ =>
  mul_nonneg (spinLam_pos D.hn j).le (sq_nonneg _)

theorem sup_x (k : Fin (b + 1)) (l : Fin (a + 1)) :
    Dlt b m * invHat ξ χ x k l ^ 2 ≤ spinE b (Dlt b m) (spinCol ξ χ x l) := by
  rw [← spinCol_eq]; exact spinE_sup D.Dx_pos (Nat.lt_succ_iff.1 k.2)

/-! ### The diagonal, the first part of (7.5) -/

theorem diag_x : ∑ l, invHat ξ χ x (matchIx D.hab l) l ^ 2 ≤ spinQ m x / Dlt b m := by
  rw [le_div_iff₀ D.Dx_pos, D.spinQ_eq x, sum_mul]
  exact sum_le_sum fun l _ => by rw [mul_comm]; exact D.sup_x x _ l

theorem match_injective : Function.Injective (matchIx D.hab) := fun l l' h => by
  have h1 := nd_matchIx D.hab D.hpar l
  rw [h, nd_matchIx D.hab D.hpar l'] at h1
  unfold nd at h1
  refine Fin.ext ?_
  exact_mod_cast (by linarith : (l : ℝ) = l')

theorem diag_y : ∑ l, invHat ξ χ x (matchIx D.hab l) l ^ 2 ≤ spinL n x / spinDy a n := by
  obtain ⟨F, h1, h2, h3⟩ := D.spinL_ge x
  rw [le_div_iff₀ D.Dy_pos, h1, sum_mul]
  calc _ ≤ ∑ l, F (matchIx D.hab l) := sum_le_sum fun l _ => by rw [mul_comm]; exact h3 _ l
    _ = ∑ k ∈ univ.map ⟨_, D.match_injective⟩, F k := by rw [sum_map]; rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => h2 _

/-! ### One weight, the second part of (7.5) -/

theorem node_sub (k : Fin (b + 1)) (l : Fin (a + 1)) :
    nd b k + nd a l = nd b k - nd b (matchIx D.hab l) := by rw [nd_matchIx D.hab D.hpar]; ring

theorem single_x : spinB D.hab ξ χ x y ^ 2 ≤ 1 / Dlt b m * (spinQ m x * sqn y) := by
  have hE : ∀ l, 0 ≤ spinE b (Dlt b m) (spinCol ξ χ x l) := fun l => spinE_nonneg D.Dx_pos.le
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have key : ∀ l ∈ (univ : Finset (Fin (a + 1))),
      (∑ k ∈ univ.erase (matchIx D.hab l), invHat ξ χ x k l * invHat ξ χ y k l / (nd b k + nd a l)) ^ 2 ≤
        (1 / Dlt b m * spinE b (Dlt b m) (spinCol ξ χ x l)) * ∑ k, invHat ξ χ y k l ^ 2 := fun l _ => by
    have cs := sum_mul_sq_le_sq_mul_sq (univ.erase (matchIx D.hab l))
      (fun k => invHat ξ χ x k l / (nd b k + nd a l)) fun k => invHat ξ χ y k l
    have e : ∀ k ∈ univ.erase (matchIx D.hab l), invHat ξ χ x k l / (nd b k + nd a l) * invHat ξ χ y k l =
      invHat ξ χ x k l * invHat ξ χ y k l / (nd b k + nd a l) := fun k _ => by ring
    rw [sum_congr rfl e] at cs
    refine cs.trans (mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      fun _ _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (one_div_nonneg.2 D.Dx_pos.le) (hE l)))
    calc _ ≤ ∑ k ∈ univ.erase (matchIx D.hab l), 1 / Dlt b m * spinE b (Dlt b m) (spinCol ξ χ x l) *
          (1 / (nd b k - nd b (matchIx D.hab l)) ^ 2) := by
          refine sum_le_sum fun k _ => ?_
          rw [div_pow, D.node_sub, mul_one_div]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          rw [one_div_mul_eq_div, le_div_iff₀ D.Dx_pos, mul_comm]
          exact D.sup_x x k l
      _ ≤ 1 / Dlt b m * spinE b (Dlt b m) (spinCol ξ χ x l) * 1 := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ((sum_inv_sq_le _).trans (by nlinarith))
            (mul_nonneg (one_div_nonneg.2 D.Dx_pos.le) (hE l))
      _ = _ := mul_one _
  have := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun l _ => mul_nonneg (one_div_nonneg.2 D.Dx_pos.le) (hE l))
    (fun l _ => sum_nonneg fun k _ => sq_nonneg _) key
  refine this.trans (le_of_eq ?_)
  rw [← mul_sum, ← D.spinQ_eq, ← sqn_hat D.hξ D.hχ y, mul_assoc]
  unfold sqn
  rw [sum_comm]

omit D in
/-- The same sum by rows. -/
theorem spinB_rows (hab : a < b) : spinB hab ξ χ x y = ∑ k, ∑ l, if k = matchIx hab l then 0 else
    invHat ξ χ x k l * invHat ξ χ y k l / (nd b k + nd a l) := by
  unfold spinB
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← add_sum_erase _ _ (mem_univ (matchIx hab l)), ite_eq_left rfl, zero_add]
  exact sum_congr rfl fun k hk => by rw [ite_eq_right (ne_of_mem_erase hk)]

theorem single_y : spinB D.hab ξ χ x y ^ 2 ≤ 1 / spinDy a n * (spinL n x * sqn y) := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  obtain ⟨F, h1, h2, h3⟩ := D.spinL_ge x
  have hD := one_div_nonneg.2 D.Dy_pos.le
  rw [spinB_rows]
  have key : ∀ k ∈ (univ : Finset (Fin (b + 1))), (∑ l, if k = matchIx D.hab l then 0 else
      invHat ξ χ x k l * invHat ξ χ y k l / (nd b k + nd a l)) ^ 2 ≤
        (1 / spinDy a n * F k) * ∑ l, invHat ξ χ y k l ^ 2 := fun k _ => by
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun l => if k = matchIx D.hab l then 0 else
      invHat ξ χ x k l / (nd b k + nd a l)) fun l => invHat ξ χ y k l
    have e : ∀ l ∈ (univ : Finset (Fin (a + 1))), (if k = matchIx D.hab l then 0 else
      invHat ξ χ x k l / (nd b k + nd a l)) * invHat ξ χ y k l = if k = matchIx D.hab l then 0 else
      invHat ξ χ x k l * invHat ξ χ y k l / (nd b k + nd a l) := fun l _ => by split_ifs <;> ring
    rw [sum_congr rfl e] at cs
    refine cs.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    set f : Fin (b + 1) → ℝ := fun k' => if k = k' then 0 else 1 / (nd b k' - nd b k) ^ 2 with hf
    calc _ ≤ ∑ l, 1 / spinDy a n * F k * f (matchIx D.hab l) := by
          refine sum_le_sum fun l _ => ?_
          rw [hf]; dsimp only
          split_ifs with h
          · simp
          · rw [div_pow, D.node_sub, mul_one_div,
              show (nd b k - nd b (matchIx D.hab l)) ^ 2 = (nd b (matchIx D.hab l) - nd b k) ^ 2 by ring]
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            rw [one_div_mul_eq_div, le_div_iff₀ D.Dy_pos, mul_comm]
            exact h3 k l
      _ = 1 / spinDy a n * F k * ∑ k' ∈ univ.map ⟨_, D.match_injective⟩, f k' := by
          rw [← mul_sum, sum_map]; rfl
      _ ≤ 1 / spinDy a n * F k * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hD (h2 k))
          refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k' _ _ => ?_).trans ?_
          · rw [hf]; dsimp only; split_ifs <;> positivity
          · rw [← add_sum_erase _ _ (mem_univ k)]
            have : ∑ k' ∈ univ.erase k, f k' = ∑ k' ∈ univ.erase k, 1 / (nd b k' - nd b k) ^ 2 :=
              sum_congr rfl fun k' hk => ite_eq_right (ne_of_mem_erase hk).symm
            rw [this, show f k = 0 from ite_eq_left rfl, zero_add]
            exact (sum_inv_sq_le _).trans (by nlinarith)
      _ = _ := mul_one _
  have := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun k _ => mul_nonneg hD (h2 k))
    (fun l _ => sum_nonneg fun k _ => sq_nonneg _) key
  refine this.trans (le_of_eq ?_)
  rw [← mul_sum, ← h1, ← sqn_hat D.hξ D.hχ y, mul_assoc]; rfl

/-! ### Two weights, (7.6) -/

theorem double_xx : spinB D.hab ξ χ x y ^ 2 ≤
    ((15 + 8 * √((m : ℝ) * (m + 1))) / (b + 1)) ^ 2 * (spinQ m x * spinQ m y) := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hE : ∀ x l, 0 ≤ spinE b (Dlt b m) (spinCol ξ χ x l) := fun x l => spinE_nonneg D.Dx_pos.le
  set c := (15 + 8 * √((m : ℝ) * (m + 1))) / (b + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hM : Dlt b m ≤ (m : ℝ) * (m + 1) * (b + 1) := by
    have h1 : (b : ℝ) + m + 1 ≤ (m + 1) * (b + 1) := by nlinarith
    unfold Dlt
    calc _ ≤ (m : ℝ) * ((m + 1) * (b + 1)) := mul_le_mul_of_nonneg_left h1 hm0
      _ = _ := by ring
  have key : ∀ l ∈ (univ : Finset (Fin (a + 1))),
      (∑ k ∈ univ.erase (matchIx D.hab l), invHat ξ χ x k l * invHat ξ χ y k l / (nd b k + nd a l)) ^ 2 ≤
        (c ^ 2 * spinE b (Dlt b m) (spinCol ξ χ x l)) * spinE b (Dlt b m) (spinCol ξ χ y l) := fun l _ => by
    have h1 := spin_principal (g := spinCol ξ χ x l) (h := spinCol ξ χ y l) D.Dx_ge hM
      (Nat.lt_succ_iff.1 (matchIx D.hab l).2)
    rw [← sum_univ_erase (matchIx D.hab l) (fun k : ℕ => spinCol ξ χ x l k * spinCol ξ χ y l k /
      ((k : ℝ) - (matchIx D.hab l : ℕ)))] at h1
    have e : ∑ k ∈ univ.erase (matchIx D.hab l),
        invHat ξ χ x k l * invHat ξ χ y k l / (nd b k + nd a l) =
        1 / 2 * ∑ k ∈ univ.erase (matchIx D.hab l), spinCol ξ χ x l k * spinCol ξ χ y l k /
      (((k : ℕ) : ℝ) - (matchIx D.hab l : ℕ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [spinCol_eq, spinCol_eq, D.node_sub, nd_sub, div_mul_div_comm, one_mul]
    rw [e, ← sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc _ ≤ (1 / 2 * ((30 + 16 * √((m : ℝ) * (m + 1))) / (b + 1) *
          (√(spinE b (Dlt b m) (spinCol ξ χ x l)) * √(spinE b (Dlt b m) (spinCol ξ χ y l))))) ^ 2 := by gcongr
      _ = (c * (√(spinE b (Dlt b m) (spinCol ξ χ x l)) * √(spinE b (Dlt b m) (spinCol ξ χ y l)))) ^ 2 := by
          rw [hc]; congr 1; ring
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (hE x l), Real.sq_sqrt (hE y l)]; ring
  have := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun l _ => mul_nonneg (sq_nonneg c) (hE x l))
    (fun l _ => hE y l) key
  refine this.trans (le_of_eq ?_)
  rw [← mul_sum, ← D.spinQ_eq, ← D.spinQ_eq, mul_assoc]

end SpinData

end LowerDegrees

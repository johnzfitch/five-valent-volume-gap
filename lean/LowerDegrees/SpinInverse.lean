/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): the inverse of
least resonant part and the interpolated bound (7.10), given a lift of the exterior functions whose weighted
norm is at most `L (b + 1)` times the norm on the resonant diagonal.
-/
import LowerDegrees.SpinOper

namespace LowerDegrees

open Matrix Finset Module.End UniformGap ThreeSpin SharpSlope UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

variable {a b m : ℕ} {n : ℝ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}

/-- Functions on pairs as matrices. -/
def spinMat (b a : ℕ) : (Fin (b + 1) × Fin (a + 1) → ℝ) →ₗ[ℝ] Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ where
  toFun f := of fun i j => f (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spinMat_apply (f : Fin (b + 1) × Fin (a + 1) → ℝ) (i j) : spinMat b a f i j = f (i, j) := rfl

theorem spin_pair_sum (f : Fin (b + 1) → Fin (a + 1) → ℝ) :
    ∑ q : Fin (b + 1) × Fin (a + 1), f q.1 q.2 = ∑ i, ∑ j, f i j := Fintype.sum_prod_type _

/-- The diagonal coefficients. -/
noncomputable def spinT (hab : a < b) (ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ)
    (χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) :
    Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ →ₗ[ℝ] (Fin (a + 1) → ℝ) where
  toFun x l := invHat ξ χ x (matchIx hab l) l
  map_add' x y := by funext l; rw [spinHat_add]; rfl
  map_smul' c x := by funext l; rw [spinHat_smul]; rfl

namespace SpinData

variable (D : SpinData a b m n ξ χ)

include D

/-- The operator, by its action on single entries. -/
theorem operator (h : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ →ₗ[ℝ] (Fin (a + 1) → ℝ)) :
    ∃ H : Matrix (Fin (b + 1) × Fin (a + 1)) (Fin (b + 1) × Fin (a + 1)) ℝ, ∀ f q,
      (H *ᵥ f) q = raySolve D.hab ξ χ (spinMat b a f) (h (spinMat b a f)) q.1 q.2 := by
  classical
  set T : (Fin (b + 1) × Fin (a + 1) → ℝ) →ₗ[ℝ] (Fin (b + 1) × Fin (a + 1) → ℝ) :=
    LinearMap.pi fun q => (spinBl D.hab ξ χ (Matrix.single q.1 q.2 1)).comp (spinMat b a) +
      ∑ l, invHat ξ χ (Matrix.single q.1 q.2 1) (matchIx D.hab l) l •
        ((LinearMap.proj l).comp (h.comp (spinMat b a))) with hT
  refine ⟨LinearMap.toMatrix' T, fun f q => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  have h1 := D.pair_solve (Matrix.single q.1 q.2 1) (spinMat b a f) (h (spinMat b a f))
  have h2 : ∑ i, ∑ j, (Matrix.single q.1 q.2 (1 : ℝ)) i j *
      raySolve D.hab ξ χ (spinMat b a f) (h (spinMat b a f)) i j =
      raySolve D.hab ξ χ (spinMat b a f) (h (spinMat b a f)) q.1 q.2 := by
    rw [sum_eq_single q.1, sum_eq_single q.2]
    · rw [Matrix.single_apply_same, one_mul]
    · intro j _ hj; rw [Matrix.single_apply_of_col_ne _ _ hj.symm, zero_mul]
    · exact fun h => absurd (mem_univ _) h
    · intro i _ hi
      exact sum_eq_zero fun j _ => by rw [Matrix.single_apply_of_row_ne hi.symm, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  rw [← h2, h1, hT]
  simp only [LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, spinBl_apply]
  congr 1
  exact sum_congr rfl fun l _ => mul_comm _ _

/-- `|h|²` against the diagonal of a test function. -/
theorem pair_sq (x r : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (h : Fin (a + 1) → ℝ) :
    (∑ i, ∑ j, x i j * raySolve D.hab ξ χ r h i j) ^ 2 ≤ 2 * spinB D.hab ξ χ x r ^ 2 +
      2 * ((∑ l, h l ^ 2) * ∑ l, invHat ξ χ x (matchIx D.hab l) l ^ 2) := by
  rw [D.pair_solve]
  have := sum_mul_sq_le_sq_mul_sq univ h fun l => invHat ξ χ x (matchIx D.hab l) l
  nlinarith [sq_nonneg (spinB D.hab ξ χ x r - ∑ l, h l * invHat ξ χ x (matchIx D.hab l) l)]

/-- **The inverse and its interpolated bound**, (7.7)-(7.10). -/
theorem inverse {S : Set (Fin (b + 1) × Fin (a + 1))} {V : Submodule ℝ (Fin (a + 1) → ℝ)} {L : ℝ}
    (hL : 0 ≤ L) (lft : ∀ v ∈ V, ∃ e : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ,
      (∀ i j, (i, j) ∈ S → e i j = 0) ∧ (∀ l, invHat ξ χ e (matchIx D.hab l) l = v l) ∧
      spinQ m e ≤ L * (b + 1) * ∑ l, v l ^ 2)
    (ψ₀ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (hψ : ∀ i j, (i, j) ∉ S → ψ₀ i j = 0) :
    ∃ φ, genZ (starkLink (a + 1) n) b m a φ = genZ (starkLink (a + 1) n) b m a ψ₀ ∧
      (∀ j, (fun l => ξ (matchIx D.hab l) 0 * χ l j) ∈ V → φ 0 j = ψ₀ 0 j) ∧
      ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), φ i j ^ 2 / √√(spinW m n i j) ≤
        (8 + 4 * L * (1 + spinC m)) / √(b + 1) * ∑ i : Fin (b + 1), ∑ j : Fin (a + 1),
          √√(spinW m n i j) * genZ (starkLink (a + 1) n) b m a ψ₀ i j ^ 2 := by
  classical
  have hb : (0 : ℝ) < b + 1 := by positivity
  have hCs : 0 ≤ spinC m := by unfold spinC; positivity
  -- the linear lift
  obtain ⟨P, hP1, hP2⟩ := spin_projection V
  set X : Submodule ℝ (Fin (b + 1) × Fin (a + 1) → ℝ) :=
    { carrier := {f | ∀ q ∈ S, f q = 0}
      add_mem' := fun {f g} hf hg q hq => by rw [Pi.add_apply, hf q hq, hg q hq, add_zero]
      zero_mem' := fun q _ => rfl
      smul_mem' := fun c f hf q hq => by rw [Pi.smul_apply, hf q hq, smul_zero] } with hX
  obtain ⟨E, hE⟩ := spin_linear_lift ((spinT D.hab ξ χ).comp (spinMat b a)) X V
    (w := fun q => cas m q.1) (fun q => cas_pos D.hm _) (K := L * (b + 1)) fun v hv => by
      obtain ⟨e, e1, e2, e3⟩ := lft v hv
      refine ⟨fun q => e q.1 q.2, fun q hq => e1 _ _ hq, funext fun l => e2 l, ?_⟩
      rw [Fintype.sum_prod_type]; exact e3
  -- the resonant part
  set k : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ →ₗ[ℝ] (Fin (a + 1) → ℝ) :=
    LinearMap.pi fun l => -(spinBl D.hab ξ χ (spinMat b a (E (Pi.single l 1)))) with hk
  set h := P.comp k with hh
  have hhV : ∀ f, h f ∈ V := fun f => hP1 _
  have hpair : ∀ f, ∀ v ∈ V, ∑ l, h f l * v l = -spinB D.hab ξ χ (spinMat b a (E v)) f := by
    intro f v hv
    have h1 := hP2 (k f) v hv
    simp only [sub_mul] at h1
    rw [sum_sub_distrib] at h1
    have h2 : ∑ l, k f l * v l = -spinB D.hab ξ χ (spinMat b a (E v)) f := by
      have ev : v = ∑ l, v l • (Pi.single l 1 : Fin (a + 1) → ℝ) := by
        funext i
        simp [Finset.sum_apply, Pi.single_apply]
      have : spinBl D.hab ξ χ (spinMat b a (E v)) f =
          ∑ l, v l * spinBl D.hab ξ χ (spinMat b a (E (Pi.single l 1))) f := by
        conv_lhs => rw [ev]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [← spinBl_apply, this, ← sum_neg_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [hk]
      simp only [LinearMap.pi_apply, LinearMap.neg_apply]; ring
    change ∑ l, P (k f) l * v l = _
    linarith
  have hEQ : ∀ v ∈ V, spinQ m (spinMat b a (E v)) ≤ L * (b + 1) * ∑ l, v l ^ 2 := fun v hv => by
    have := (hE v hv).2.2
    rw [Fintype.sum_prod_type] at this; exact this
  have hn0 : ∀ f, 0 ≤ ∑ l, h f l ^ 2 := fun f => sum_nonneg fun _ _ => sq_nonneg _
  -- the bound of the resonant part from a bound of the form
  have hself : ∀ f c, 0 ≤ c → (∀ v ∈ V, spinB D.hab ξ χ (spinMat b a (E v)) f ^ 2 ≤ (∑ l, v l ^ 2) * c) →
      ∑ l, h f l ^ 2 ≤ c := fun f c hc hv => by
    have h1 := hpair f (h f) (hhV f)
    have h2 := hv (h f) (hhV f)
    have h3 : ∑ l, h f l * h f l = ∑ l, h f l ^ 2 := sum_congr rfl fun l _ => (sq _).symm
    rw [h3] at h1
    rw [← neg_sq, ← h1] at h2
    rcases (hn0 f).eq_or_lt with h4 | h4
    · rw [← h4]; exact hc
    · exact le_of_mul_le_mul_left (by linarith [sq (∑ l, h f l ^ 2)]) h4
  have hb1 : ∀ f, ∑ l, h f l ^ 2 ≤ L * sqn f := fun f => by
    refine hself f _ (mul_nonneg hL (sqn_nonneg f)) fun v hv => ?_
    have hv0 : 0 ≤ ∑ l, v l ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hf := sqn_nonneg f
    calc _ ≤ 1 / Dlt b m * (spinQ m (spinMat b a (E v)) * sqn f) := D.single_x _ _
      _ ≤ 1 / (b + 1) * (L * (b + 1) * (∑ l, v l ^ 2) * sqn f) := by
          have := mul_nonneg (D.spinQ_nonneg (spinMat b a (E v))) hf
          refine mul_le_mul (one_div_le_one_div_of_le hb D.Dx_ge)
            (mul_le_mul_of_nonneg_right (hEQ v hv) hf) this (by positivity)
      _ = _ := by field_simp
  have hb2 : ∀ f, ∑ l, h f l ^ 2 ≤ L * spinC m / (b + 1) * spinS m n f := fun f => by
    have hS := D.spinS_nonneg f
    refine hself f _ (by positivity) fun v hv => ?_
    calc _ ≤ spinC m / (b + 1) ^ 2 * (spinQ m (spinMat b a (E v)) * spinS m n f) := D.weighted_double _ _
      _ ≤ spinC m / (b + 1) ^ 2 * (L * (b + 1) * (∑ l, v l ^ 2) * spinS m n f) := by
          have := hEQ v hv
          gcongr
      _ = _ := by field_simp
  obtain ⟨H, hH⟩ := D.operator h
  have hHp : ∀ f x : Fin (b + 1) × Fin (a + 1) → ℝ, ∑ q, x q * (H *ᵥ f) q =
      ∑ i, ∑ j, spinMat b a x i j * raySolve D.hab ξ χ (spinMat b a f) (h (spinMat b a f)) i j :=
    fun f x => by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hH]; rfl
  have hsq : ∀ f : Fin (b + 1) × Fin (a + 1) → ℝ, ∑ q, f q ^ 2 = sqn (spinMat b a f) := fun f =>
    Fintype.sum_prod_type _
  have hSe : ∀ f : Fin (b + 1) × Fin (a + 1) → ℝ, ∑ q, spinW m n q.1 q.2 * f q ^ 2 = spinS m n (spinMat b a f) :=
    fun f => Fintype.sum_prod_type _
  set β2 := (8 + 4 * L * (1 + spinC m)) / (b + 1) with hβ2
  have hβ0 : 0 ≤ β2 := by positivity
  have three := spin_interp_three H (W := fun q => spinW m n q.1 q.2) (fun q => spinW_pos D.hm D.hn _ _)
    (A := √(2 + 2 * L)) (β := √β2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (fun f => ?_) (fun f => ?_)
    (fun f => ?_) (fun q => genZ (starkLink (a + 1) n) b m a ψ₀ q.1 q.2)
  · refine ⟨raySolve D.hab ξ χ (genZ (starkLink (a + 1) n) b m a ψ₀) (h (genZ (starkLink (a + 1) n) b m a ψ₀)),
      sumOp_solve D.hξ D.hχ (nodeMatch D.hab D.hpar) ψ₀ _, fun j hj => ?_, ?_⟩
    · set r := genZ (starkLink (a + 1) n) b m a ψ₀ with hr
      have e0 := genSolve_self D.hab D.hpar D.hξ D.hχ ψ₀
      set h₀ : Fin (a + 1) → ℝ := fun l => invHat ξ χ ψ₀ (matchIx D.hab l) l with hh0
      set v : Fin (a + 1) → ℝ := fun l => ξ (matchIx D.hab l) 0 * χ l j with hv
      have e1 := D.pair_solve (spinMat b a (E v)) r h₀
      rw [hr, e0] at e1
      have e2 : ∑ i, ∑ j, spinMat b a (E v) i j * ψ₀ i j = 0 :=
        sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
          by_cases hs : (i, j) ∈ S
          · rw [show spinMat b a (E v) i j = 0 from (hE v hj).1 _ hs, zero_mul]
          · rw [hψ i j hs, mul_zero]
      have e3 : ∀ l, invHat ξ χ (spinMat b a (E v)) (matchIx D.hab l) l = v l := fun l =>
        congrFun (hE v hj).2.1 l
      simp only [e3] at e1
      rw [e2] at e1
      have e4 := hpair r v hj
      have e5 : ψ₀ 0 j = raySolve D.hab ξ χ r h₀ 0 j := by rw [hr, hh0, e0]
      rw [e5, raySolve_split, raySolve_split D.hab r h₀]
      change _ + ∑ l, h r l * v l = _ + ∑ l, h₀ l * v l
      rw [e4]; linarith
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at three
      have e6 : (fun (q : Fin (b + 1) × Fin (a + 1)) => genZ (starkLink (a + 1) n) b m a ψ₀ q.1 q.2) =
        fun q => genZ (starkLink (a + 1) n) b m a ψ₀ q.1 q.2 := rfl
      simp only [hH] at three
      refine (le_trans (le_of_eq ?_) three).trans (mul_le_mul_of_nonneg_right ?_ ?_)
      · rfl
      · have h1 : √(2 + 2 * L) ≤ √(8 + 4 * L * (1 + spinC m)) := Real.sqrt_le_sqrt (by nlinarith)
        rw [hβ2, Real.sqrt_div (by positivity), mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        calc _ ≤ √(8 + 4 * L * (1 + spinC m)) * √(8 + 4 * L * (1 + spinC m)) := by gcongr
          _ = _ := Real.mul_self_sqrt (by positivity)
      · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  · rw [Real.sq_sqrt (by positivity), hsq f]
    have hf := sqn_nonneg (spinMat b a f)
    have := spin_dual (φ := H *ᵥ f) (w := fun _ => 1) (C := (2 + 2 * L) * sqn (spinMat b a f))
      (fun _ => one_pos) (by positivity) fun x => by
        simp only [one_mul]
        rw [hHp, hsq x]
        refine (D.pair_sq _ _ _).trans ?_
        have t1 := D.single_0 (spinMat b a x) (spinMat b a f)
        have t2 := mul_le_mul (hb1 (spinMat b a f)) (D.diag_0 (spinMat b a x))
          (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hL hf)
        linarith
    simpa only [div_one] using this
  · rw [Real.sq_sqrt hβ0, hsq f]
    have hf := sqn_nonneg (spinMat b a f)
    have k1 := spin_dual (φ := H *ᵥ f) (w := fun q => cas m q.1) (C := (2 + 2 * L) / (b + 1) * sqn (spinMat b a f))
      (fun _ => cas_pos D.hm _) (by positivity) fun x => by
        rw [hHp, show ∑ q : Fin (b + 1) × Fin (a + 1), cas m q.1 * x q ^ 2 = spinQ m (spinMat b a x) from
          Fintype.sum_prod_type _]
        have hx := D.spinQ_nonneg (spinMat b a x)
        refine (D.pair_sq _ _ _).trans ?_
        have t1 : spinB D.hab ξ χ (spinMat b a x) (spinMat b a f) ^ 2 ≤ 1 / (b + 1) *
            (spinQ m (spinMat b a x) * sqn (spinMat b a f)) := (D.single_x _ _).trans (by
          have := mul_nonneg hx hf
          gcongr; exact D.Dx_ge)
        have t0 : ∑ l, invHat ξ χ (spinMat b a x) (matchIx D.hab l) l ^ 2 ≤ spinQ m (spinMat b a x) / (b + 1) :=
          (D.diag_x _).trans (by gcongr; exact D.Dx_ge)
        have t2 := mul_le_mul (hb1 (spinMat b a f)) t0 (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hL hf)
        calc _ ≤ 2 * (1 / (b + 1) * (spinQ m (spinMat b a x) * sqn (spinMat b a f))) +
              2 * (L * sqn (spinMat b a f) * (spinQ m (spinMat b a x) / (b + 1))) := by linarith
          _ = _ := by ring
    have k2 := spin_dual (φ := H *ᵥ f) (w := fun q => spinLam n q.2) (C := (2 + 2 * L) / (b + 1) * sqn (spinMat b a f))
      (fun _ => spinLam_pos D.hn _) (by positivity) fun x => by
        rw [hHp, show ∑ q : Fin (b + 1) × Fin (a + 1), spinLam n q.2 * x q ^ 2 = spinL n (spinMat b a x) from
          Fintype.sum_prod_type _]
        have hx := D.spinL_nonneg (spinMat b a x)
        refine (D.pair_sq _ _ _).trans ?_
        have t1 : spinB D.hab ξ χ (spinMat b a x) (spinMat b a f) ^ 2 ≤ 1 / (b + 1) *
            (spinL n (spinMat b a x) * sqn (spinMat b a f)) := (D.single_y _ _).trans (by
          have := mul_nonneg hx hf
          gcongr; exact D.hDy)
        have t0 : ∑ l, invHat ξ χ (spinMat b a x) (matchIx D.hab l) l ^ 2 ≤ spinL n (spinMat b a x) / (b + 1) :=
          (D.diag_y _).trans (by gcongr; exact D.hDy)
        have t2 := mul_le_mul (hb1 (spinMat b a f)) t0 (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hL hf)
        calc _ ≤ 2 * (1 / (b + 1) * (spinL n (spinMat b a x) * sqn (spinMat b a f))) +
              2 * (L * sqn (spinMat b a f) * (spinL n (spinMat b a x) / (b + 1))) := by linarith
          _ = _ := by ring
    calc _ ≤ ∑ q : Fin (b + 1) × Fin (a + 1), ((H *ᵥ f) q ^ 2 / cas m q.1 + (H *ᵥ f) q ^ 2 / spinLam n q.2) := by
          refine sum_le_sum fun q _ => ?_
          have c1 := cas_pos D.hm q.1
          have c2 := spinLam_pos D.hn q.2
          unfold spinW
          rcases min_choice (cas m q.1) (spinLam n q.2) with h | h <;> rw [h]
          · exact le_add_of_nonneg_right (by positivity)
          · exact le_add_of_nonneg_left (by positivity)
      _ ≤ (4 + 4 * L) / (b + 1) * sqn (spinMat b a f) := by
          rw [sum_add_distrib]
          refine (add_le_add k1 k2).trans (le_of_eq (by ring))
      _ ≤ _ := by
          rw [hβ2]
          gcongr ?_ / _ * _
          nlinarith [mul_nonneg hL hCs]
  · rw [Real.sq_sqrt hβ0, hSe f]
    have hS := D.spinS_nonneg (spinMat b a f)
    have := spin_dual (φ := H *ᵥ f) (w := fun _ => 1) (C := β2 * spinS m n (spinMat b a f))
      (fun _ => one_pos) (by positivity) fun x => by
        simp only [one_mul]
        rw [hHp, hsq x]
        have hx := sqn_nonneg (spinMat b a x)
        refine (D.pair_sq _ _ _).trans ?_
        have t1 := D.weighted_single (spinMat b a f) (spinMat b a x)
        have t2 := mul_le_mul (hb2 (spinMat b a f)) (D.diag_0 (spinMat b a x))
          (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        have t3 : 0 ≤ L * (4 + 2 * spinC m) / (b + 1) * (spinS m n (spinMat b a f) * sqn (spinMat b a x)) := by
          positivity
        calc _ ≤ 2 * (4 / (b + 1) * (spinS m n (spinMat b a f) * sqn (spinMat b a x))) +
              2 * (L * spinC m / (b + 1) * spinS m n (spinMat b a f) * sqn (spinMat b a x)) +
              L * (4 + 2 * spinC m) / (b + 1) * (spinS m n (spinMat b a f) * sqn (spinMat b a x)) := by linarith
          _ = _ := by rw [hβ2]; ring
    simpa only [div_one] using this

end SpinData

end LowerDegrees

/-
"The Three Pairings on One State": the functions `f(l)` of the spin of a pair as operators on vectors, their quadratic forms in the
eigenbasis, and the size of the three components of a vector of operators.
-/
import ThreePairings.Defs
import ThreePairings.Overlap

namespace ThreePairings.Word

open Matrix Finset VolumeGap ConservedQuantity

/-- The space of the states. -/
abbrev Sp {n : ℕ} (a : Fin n → ℕ) : Type := EuclideanSpace ℂ (SpinIndex a)

section Basic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma act_mul (B C : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    toEuclideanLin (B * C) v = toEuclideanLin B (toEuclideanLin C v) :=
  congrArg (WithLp.toLp 2) (mulVec_mulVec (WithLp.ofLp v) B C).symm

lemma act_one (v : EuclideanSpace ℂ ι) : toEuclideanLin (1 : Matrix ι ι ℂ) v = v :=
  congrArg (WithLp.toLp 2) (one_mulVec (WithLp.ofLp v))

lemma act_add (B C : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    toEuclideanLin (B + C) v = toEuclideanLin B v + toEuclideanLin C v := by rw [map_add]; rfl

lemma act_sub (B C : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    toEuclideanLin (B - C) v = toEuclideanLin B v - toEuclideanLin C v := by rw [map_sub]; rfl

lemma act_smul (c : ℂ) (B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    toEuclideanLin (c • B) v = c • toEuclideanLin B v := by rw [map_smul]; rfl

lemma inner_act (B : Matrix ι ι ℂ) (v w : EuclideanSpace ℂ ι) :
    inner ℂ (toEuclideanLin B v) w = inner ℂ v (toEuclideanLin Bᴴ w) := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

lemma inner_act' (B : Matrix ι ι ℂ) (v w : EuclideanSpace ℂ ι) :
    inner ℂ v (toEuclideanLin B w) = inner ℂ (toEuclideanLin Bᴴ v) w := by
  rw [inner_act, conjTranspose_conjTranspose]

variable {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

/-- The coordinates in the eigenbasis. -/
noncomputable def coord (v : EuclideanSpace ℂ ι) (i : ι) : ℂ := toEuclideanLin (eigV hA)ᴴ v i

lemma sum_coord (v : EuclideanSpace ℂ ι) : ∑ i, ‖coord hA v i‖ ^ 2 = ‖v‖ ^ 2 := by
  have h : ‖toEuclideanLin (eigV hA)ᴴ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_act, conjTranspose_conjTranspose,
      ← act_mul, eigV_mul_star, act_one]
  rw [← h, EuclideanSpace.norm_sq_eq]; rfl

lemma coord_matFun (f : ℝ → ℂ) (v : EuclideanSpace ℂ ι) (i : ι) :
    coord hA (toEuclideanLin (matFun hA f) v) i = f (hA.eigenvalues i) * coord hA v i := by
  rw [coord, ← act_mul, matFun_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eigV_star_mul, Matrix.one_mul, act_mul]
  exact mulVec_diagonal _ _ _

lemma norm_matFun_sq (f : ℝ → ℂ) (v : EuclideanSpace ℂ ι) :
    ‖toEuclideanLin (matFun hA f) v‖ ^ 2 = ∑ i, ‖f (hA.eigenvalues i)‖ ^ 2 * ‖coord hA v i‖ ^ 2 := by
  rw [← sum_coord hA]
  exact sum_congr rfl fun i _ => by rw [coord_matFun, norm_mul, mul_pow]

lemma inner_matFun (f : ℝ → ℂ) (v : EuclideanSpace ℂ ι) :
    inner ℂ v (toEuclideanLin (matFun hA f) v) = ∑ i, f (hA.eigenvalues i) * (‖coord hA v i‖ ^ 2 : ℝ) := by
  have h : inner ℂ v (toEuclideanLin (matFun hA f) v) =
      inner ℂ (toEuclideanLin (eigV hA)ᴴ v) (toEuclideanLin (eigV hA)ᴴ (toEuclideanLin (matFun hA f) v)) := by
    rw [inner_act, conjTranspose_conjTranspose, ← act_mul, eigV_mul_star, act_one]
  rw [h, PiLp.inner_apply]
  refine sum_congr rfl fun i _ => ?_
  change inner ℂ (coord hA v i) (coord hA (toEuclideanLin (matFun hA f) v) i) = _
  rw [coord_matFun, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end Basic

section Pair

variable {n : ℕ} (a : Fin n → ℕ) (I K : Fin n)

/-- The spins of the pair. -/
noncomputable def sval (i : SpinIndex a) : ℝ := spinOf ((pairCas_isHermitian a I K).eigenvalues i)

/-- The weights of a vector on the spins of the pair. -/
noncomputable def wt (v : Sp a) (i : SpinIndex a) : ℝ := ‖coord (pairCas_isHermitian a I K) v i‖ ^ 2

lemma wt_nonneg (v : Sp a) (i : SpinIndex a) : 0 ≤ wt a I K v i := by unfold wt; positivity

lemma sum_wt (v : Sp a) : ∑ i, wt a I K v i = ‖v‖ ^ 2 := sum_coord _ v

lemma norm_pairFun_sq (f : ℝ → ℂ) (v : Sp a) :
    ‖toEuclideanLin (pairFun a I K f) v‖ ^ 2 = ∑ i, ‖f (sval a I K i)‖ ^ 2 * wt a I K v i := norm_matFun_sq _ _ v

lemma inner_pairFun (f : ℝ → ℂ) (v : Sp a) :
    inner ℂ v (toEuclideanLin (pairFun a I K f) v) = ∑ i, f (sval a I K i) * (wt a I K v i : ℝ) := inner_matFun _ _ v

lemma re_inner_pairFun (f : ℝ → ℝ) (v : Sp a) :
    (inner ℂ v (toEuclideanLin (pairFun a I K fun l => (f l : ℂ)) v)).re = ∑ i, f (sval a I K i) * wt a I K v i := by
  rw [inner_pairFun, Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]

lemma pairFun_congr {f g : ℝ → ℂ} (h : ∀ i, f (sval a I K i) = g (sval a I K i)) : pairFun a I K f = pairFun a I K g :=
  matFun_congr _ h

lemma wt_pairFun (f : ℝ → ℂ) (v : Sp a) (i : SpinIndex a) :
    wt a I K (toEuclideanLin (pairFun a I K f) v) i = ‖f (sval a I K i)‖ ^ 2 * wt a I K v i := by
  unfold wt pairFun; rw [coord_matFun, norm_mul, mul_pow]; rfl

lemma pairFun_symm (f : ℝ → ℂ) : pairFun a I K f = pairFun a K I f := by
  have h : pairCas a I K = pairCas a K I := by unfold pairCas; simp only [add_comm]
  unfold pairFun; congr 1

lemma norm_pairFun_le {f g : ℝ → ℂ} (h : ∀ i, ‖f (sval a I K i)‖ ≤ ‖g (sval a I K i)‖) (v : Sp a) :
    ‖toEuclideanLin (pairFun a I K f) v‖ ≤ ‖toEuclideanLin (pairFun a I K g) v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_pairFun_sq, norm_pairFun_sq]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) 2) (wt_nonneg ..)

lemma norm_pairFun_le_const {f : ℝ → ℂ} {C : ℝ} (h : ∀ i, ‖f (sval a I K i)‖ ≤ C) (hC : 0 ≤ C) (v : Sp a) :
    ‖toEuclideanLin (pairFun a I K f) v‖ ≤ C * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_pairFun_sq, mul_pow, ← sum_wt a I K v, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) 2) (wt_nonneg ..)

variable {a I K}

/-- The spins of the pair are the numbers `|j_I - j_K|, …, j_I + j_K`. -/
lemma sval_spec (hIK : I ≠ K) (i : SpinIndex a) : ∃ x : ℕ, |(a I : ℤ) - a K| ≤ x ∧ x ≤ a I + a K ∧ (x + a I + a K) % 2 = 0 ∧
    sval a I K i = (x : ℝ) / 2 := by
  obtain ⟨x, h1, h2, h3, -, h4⟩ := spin_eigenvalue a hIK i
  exact ⟨x, h1, h2, h3, h4⟩

lemma sval_nonneg (hIK : I ≠ K) (i : SpinIndex a) : 0 ≤ sval a I K i := by
  obtain ⟨x, -, -, -, h⟩ := sval_spec hIK i; rw [h]; positivity

lemma sval_le (hIK : I ≠ K) (i : SpinIndex a) : sval a I K i ≤ ((a I : ℝ) + a K) / 2 := by
  obtain ⟨x, -, h, -, h'⟩ := sval_spec hIK i; rw [h']
  have : (x : ℝ) ≤ a I + a K := by exact_mod_cast h
  linarith

/-- The quadratic form of `(J_I + J_K)²`. -/
lemma re_inner_cas (hIK : I ≠ K) (v : Sp a) :
    (inner ℂ v (toEuclideanLin (pairCas a I K) v)).re = ∑ i, sval a I K i * (sval a I K i + 1) * wt a I K v i := by
  rw [← re_inner_pairFun a I K fun l => l * (l + 1), ← pairFun_cas a hIK]
  norm_num

end Pair

section Vec

variable {n : ℕ} {a : Fin n → ℕ}

/-- The size of three components of a vector of operators on a state. -/
noncomputable def nq (x : Fin 3 → Op a) (v : Sp a) : ℝ := √(∑ k, ‖toEuclideanLin (x k) v‖ ^ 2)

lemma nq_eq (x : Fin 3 → Op a) (v : Sp a) : nq x v = ‖(WithLp.toLp 2 fun k => toEuclideanLin (x k) v : PiLp 2 fun _ : Fin 3 => Sp a)‖ := by
  rw [PiLp.norm_eq_of_L2]; rfl

lemma nq_nonneg (x : Fin 3 → Op a) (v : Sp a) : 0 ≤ nq x v := Real.sqrt_nonneg _

lemma nq_sq (x : Fin 3 → Op a) (v : Sp a) : nq x v ^ 2 = ∑ k, ‖toEuclideanLin (x k) v‖ ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)

lemma nq_add_le (x y : Fin 3 → Op a) (v : Sp a) : nq (fun k => x k + y k) v ≤ nq x v + nq y v := by
  rw [nq_eq, nq_eq, nq_eq]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  congr 1
  ext1 k
  exact act_add _ _ _

lemma nq_congr_neg {x y : Fin 3 → Op a} {v : Sp a} (h : ∀ k, toEuclideanLin (x k) v = -toEuclideanLin (y k) v) : nq x v = nq y v := by
  unfold nq; simp only [h, norm_neg]

lemma nq_sq_eq {x : Fin 3 → Op a} (hx : ∀ k, (x k).IsHermitian) (v : Sp a) :
    nq x v ^ 2 = (inner ℂ v (toEuclideanLin (∑ k, x k * x k) v)).re := by
  rw [nq_sq, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [act_mul, inner_act', (hx k).eq]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm

lemma nq_spinOn (I : Fin n) (v : Sp a) : nq (spinOn a I) v = √(casR (a I)) * ‖v‖ := by
  have h0 : 0 ≤ casR (a I) := by unfold casR; positivity
  rw [← Real.sqrt_sq (nq_nonneg _ v), nq_sq_eq (spinOn_isHermitian a I), spinOn_casimir, act_smul, act_one, inner_smul_right,
    show ((a I : ℂ) / 2 * ((a I : ℂ) / 2 + 1)) = ((casR (a I) : ℝ) : ℂ) by unfold casR; push_cast; ring, Complex.re_ofReal_mul,
    show (inner ℂ v v).re = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) v, Real.sqrt_mul h0, Real.sqrt_sq (norm_nonneg _)]

lemma nq_pair_sq (I K : Fin n) (v : Sp a) :
    nq (fun k => spinOn a I k + spinOn a K k) v ^ 2 = (inner ℂ v (toEuclideanLin (pairCas a I K) v)).re :=
  nq_sq_eq (fun k => (spinOn_isHermitian a I k).add (spinOn_isHermitian a K k)) v

end Vec

end ThreePairings.Word

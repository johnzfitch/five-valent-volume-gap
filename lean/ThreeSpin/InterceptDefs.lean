/-
Definitions for `ThreeSpin.Intercept` (Section 7 of "The Three-Spin Limit of the Five-Valent Volume Operator", the
paragraphs "The intercepts", "A bound for moving triples", "The two extremal rays"), and the antiunitary
symmetries: complex conjugation, alone and with the reversal of the weights.

The doubled spins are `a = (2B, 2C, 2A)` in this order, `M` stands for twice the weight, `S = 2s`.
-/
import ThreeSpin.PencilForm

namespace ThreeSpin

open Matrix Finset Module VolumeGap

/-! ### Definitions -/

/-- `f` lists in increasing order and with multiplicities the eigenvalues in the set `I` of `T` on the subspace
`P`: each `x ∈ I` occurs as often as the dimension of `{v ∈ P | T v = x v}` says. -/
def ListsEigenvalues {E : Type*} [AddCommGroup E] [Module ℂ E] (T : E →ₗ[ℂ] E) (P : Submodule ℂ E) (I : Set ℝ)
    {m : ℕ} (f : Fin m → ℝ) : Prop :=
  Monotone f ∧ (∀ i, f i ∈ I) ∧
    ∀ x ∈ I, #{i | f i = x} = finrank ℂ ↥(P ⊓ LinearMap.ker (T - (x : ℂ) • LinearMap.id))

/-- `ran P_ν`, the eigenspace of `U_z` at `ν` on the weight `M/2`. -/
noncomputable def uzLevel (a : Fin 3 → ℕ) (M : ℤ) (ν : ℝ) : Submodule ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  wSpace a M ⊓ LinearMap.ker (toEuclideanLin (uTot a 2) - (ν : ℂ) • LinearMap.id)

/-- `P_ν`, the orthogonal projection onto `uzLevel a M ν`. -/
noncomputable def levelProj (a : Fin 3 → ℕ) (M : ℤ) (ν : ℝ) :
    EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex a) :=
  ((uzLevel a M ν).starProjection : EuclideanSpace ℂ (SpinIndex a) →L[ℂ] EuclideanSpace ℂ (SpinIndex a))

/-- `P_ν K P_ν`. -/
noncomputable def levelK (a : Fin 3 → ℕ) (M : ℤ) (ν : ℝ) :
    EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex a) :=
  levelProj a M ν ∘ₗ toEuclideanLin (kTriple a) ∘ₗ levelProj a M ν

/-- `κ` lists the eigenvalues of `P_ν K P_ν` on `ran P_ν` with multiplicities. -/
def ListsKappa (a : Fin 3 → ℕ) (M : ℤ) (ν : ℝ) {m : ℕ} (κ : Fin m → ℝ) : Prop :=
  ListsEigenvalues (levelK a M ν) (uzLevel a M ν) Set.univ κ

/-- `8T = 8 J₁·(J₂ × J₃ + J₄ × J₅)` at the doubled spins `(S, 2B, 2C, 2A, a₅)`. -/
noncomputable def eightT (S a₅ : ℕ) (a : Fin 3 → ℕ) :
    EuclideanSpace ℂ (SpinIndex (pencilSpins S a₅ a)) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex (pencilSpins S a₅ a)) :=
  toEuclideanLin ((8 : ℂ) • (tripleProduct (pencilSpins S a₅ a) 0 1 2 + tripleProduct (pencilSpins S a₅ a) 0 3 4))

/-! ### Antiunitary symmetries -/

namespace Icpt

/-- Complex conjugation after a relabelling of the states. -/
noncomputable def theta {n : Type*} [Fintype n] (e : n ≃ n) : EuclideanSpace ℂ n ≃+ EuclideanSpace ℂ n where
  toFun v := WithLp.toLp 2 fun p => star (v (e p))
  invFun v := WithLp.toLp 2 fun p => star (v (e.symm p))
  left_inv v := by ext p; simp
  right_inv v := by ext p; simp
  map_add' v w := by ext p; simp

section Theta

variable {n : Type*} [Fintype n] (e : n ≃ n)

lemma theta_apply (v : EuclideanSpace ℂ n) (p : n) : theta e v p = star (v (e p)) := rfl

lemma theta_smul (c : ℂ) (v : EuclideanSpace ℂ n) : theta e (c • v) = (starRingEnd ℂ) c • theta e v := by
  ext p; simp [theta_apply]

lemma theta_inner (v w : EuclideanSpace ℂ n) : inner ℂ (theta e v) (theta e w) = (starRingEnd ℂ) (inner ℂ v w) := by
  rw [PiLp.inner_apply, PiLp.inner_apply, map_sum, ← e.sum_comp fun i => (starRingEnd ℂ) (inner ℂ (v i) (w i))]
  refine sum_congr rfl fun p _ => ?_
  simp [theta_apply]

lemma theta_op [DecidableEq n] {X : Matrix n n ℂ} {s : ℂ} (hX : ∀ p q, star (X (e p) (e q)) = s * X p q) (v : EuclideanSpace ℂ n) :
    theta e (toEuclideanLin X v) = s • toEuclideanLin X (theta e v) := by
  ext p
  rw [theta_apply]
  change star (∑ q, X (e p) q * v q) = s * ∑ q, X p q * star (v (e q))
  rw [star_sum, mul_sum, ← e.sum_comp fun q => star (X (e p) q * v q)]
  refine sum_congr rfl fun q _ => ?_
  rw [star_mul, hX]; ring

lemma theta_finrank {A B : Submodule ℂ (EuclideanSpace ℂ n)} (h : ∀ v, theta e v ∈ B ↔ v ∈ A) :
    finrank ℂ ↥A = finrank ℂ ↥B := by
  let j : A ≃+ B :=
    { toFun := fun v => ⟨theta e v.1, (h _).2 v.2⟩
      invFun := fun v => ⟨(theta e).symm v.1, (h _).1 (by rw [AddEquiv.apply_symm_apply]; exact v.2)⟩
      left_inv := fun v => Subtype.ext ((theta e).symm_apply_apply _)
      right_inv := fun v => Subtype.ext ((theta e).apply_symm_apply _)
      map_add' := fun v w => Subtype.ext (map_add (theta e) _ _) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) j (Function.Involutive.bijective Complex.conj_conj) fun c v =>
    Subtype.ext (theta_smul e c v.1))

end Theta

section Conj

variable {n : ℕ} {a : Fin n → ℕ}

lemma spinOn_conj' (I : Fin n) (k : Fin 3) (p q : SpinIndex a) :
    star (spinOn a I k p q) = cs k * spinOn a I k p q := by
  unfold spinOn
  split_ifs
  · exact spinMat_conj _ _ _ _
  · simp

lemma tripleProduct_conj (I K L : Fin n) (p q : SpinIndex a) :
    star (tripleProduct a I K L p q) = -1 * tripleProduct a I K L p q := by
  have h : ∀ (I J : Fin n) k l, ∀ p q : SpinIndex a, star ((spinOn a I k * spinOn a J l) p q) =
      cs k * cs l * (spinOn a I k * spinOn a J l) p q := fun I J k l p q =>
    mul_conj (spinOn_conj' I k) (spinOn_conj' J l) p q
  rw [tripleProduct, Matrix.sum_apply, star_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have hc : cs (k + 1) * cs (k + 2) * cs k = -1 := by fin_cases k <;> simp [cs]
  rw [mul_conj (s := cs k) (t := cs (k + 1) * cs (k + 2)) (spinOn_conj' I k)]
  · rw [← hc]; ring
  · intro p q
    rw [Matrix.sub_apply, star_sub, h, h, mul_comm (cs (k + 2)), mul_sub]

lemma gTot_conj (k : Fin 3) (p q : SpinIndex a) :
    star ((∑ I, spinOn a I k) p q) = cs k * (∑ I, spinOn a I k) p q := by
  rw [Matrix.sum_apply, star_sum, mul_sum]
  exact sum_congr rfl fun I _ => spinOn_conj' I k p q

lemma cs_ne (k : Fin 3) : cs k ≠ 0 := by fin_cases k <;> simp [cs]

lemma theta_inv (v : EuclideanSpace ℂ (SpinIndex a)) :
    theta (Equiv.refl _) v ∈ invariantSpace a ↔ v ∈ invariantSpace a := by
  simp only [invariantSpace, Submodule.mem_iInf, LinearMap.mem_ker]
  refine forall_congr' fun k => ?_
  have h := theta_op (Equiv.refl _) (X := ∑ I, spinOn a I k) (s := cs k) (fun p q => gTot_conj k p q) v
  constructor
  · intro h1
    rw [h1, smul_zero] at h
    exact (theta (Equiv.refl _)).map_eq_zero_iff.1 h
  · intro h1
    rw [h1, map_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (cs_ne k)

end Conj

/-- The spectrum of `8T` is symmetric, with multiplicities. -/
theorem eightT_neg (S a₅ : ℕ) (a : Fin 3 → ℕ) (x : ℝ) :
    finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓ LinearMap.ker (eightT S a₅ a - ((-x : ℝ) : ℂ) • LinearMap.id)) =
      finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓ LinearMap.ker (eightT S a₅ a - (x : ℂ) • LinearMap.id)) := by
  symm
  refine theta_finrank (Equiv.refl _) fun v => ?_
  rw [Submodule.mem_inf, Submodule.mem_inf, theta_inv]
  refine and_congr_right fun _ => ?_
  have h := theta_op (Equiv.refl _) (X := (8 : ℂ) • (tripleProduct (pencilSpins S a₅ a) 0 1 2 +
    tripleProduct (pencilSpins S a₅ a) 0 3 4)) (s := -1) (fun p q => by
      simp only [Equiv.refl_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, star_mul, star_add,
        tripleProduct_conj]
      simp; ring) v
  change theta (Equiv.refl _) (eightT S a₅ a v) = (-1 : ℂ) • eightT S a₅ a (theta (Equiv.refl _) v) at h
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  rw [← (theta (Equiv.refl _)).injective.eq_iff (a := eightT S a₅ a v), h, theta_smul, Complex.conj_ofReal, Complex.ofReal_neg, neg_smul,
    neg_one_smul, neg_eq_iff_eq_neg]

end Icpt

end ThreeSpin

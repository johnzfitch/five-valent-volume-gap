/-
The algebra of the triple products `J_I·(J_K × J_L)` behind Sections 2 and 4 of "The Volume Gap at
Five-Valent Vertices": they alternate in the edges, they are commutators of pair Casimirs, and on
invariant vectors the sum over the last edge vanishes.
-/
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import VolumeGap.SpinAlgebra

namespace VolumeGap

open Matrix Finset

/-! ### Three commuting vector operators in an algebra -/

section Algebra

variable {R : Type*} [Ring R]

/-- `x·(y × z)`. -/
def tripleOf (x y z : Fin 3 → R) : R :=
  ∑ k : Fin 3, x k * (y (k + 1) * z (k + 2) - y (k + 2) * z (k + 1))

lemma tripleOf_eq (x y z : Fin 3 → R) : tripleOf x y z =
    x 0 * (y 1 * z 2 - y 2 * z 1) + x 1 * (y 2 * z 0 - y 0 * z 2) +
      x 2 * (y 0 * z 1 - y 1 * z 0) := by
  rw [tripleOf, Fin.sum_univ_three]; rfl

lemma tripleOf_swap {x y z : Fin 3 → R} (h : ∀ k l, y k * z l = z l * y k) :
    tripleOf x y z = -tripleOf x z y := by
  simp only [tripleOf_eq, h]
  noncomm_ring

lemma tripleOf_cycle {x y z : Fin 3 → R} (hy : ∀ k l, y k * x l = x l * y k)
    (hz : ∀ k l, z k * x l = x l * z k) : tripleOf x y z = tripleOf y z x := by
  have hy' : ∀ k l w, y k * (x l * w) = x l * (y k * w) := fun k l w => by
    rw [← mul_assoc, hy, mul_assoc]
  simp only [tripleOf_eq, mul_sub, hz, hy']
  abel

variable [Algebra ℂ R]

/-- `x·(y × x) + x·(y × y) = 0`: the two corrections `∓i x·y` cancel. -/
lemma tripleOf_self {x y : Fin 3 → R} (hxy : ∀ k l, x k * y l = y l * x k)
    (hx : ∀ k, x k * x (k + 1) - x (k + 1) * x k = Complex.I • x (k + 2))
    (hy : ∀ k, y k * y (k + 1) - y (k + 1) * y k = Complex.I • y (k + 2)) :
    tripleOf x y x + tripleOf x y y = 0 := by
  have hxy' : ∀ k l w, x k * (y l * w) = y l * (x k * w) := fun k l w => by
    rw [← mul_assoc, hxy, mul_assoc]
  have x0 : x 0 * x 1 - x 1 * x 0 = Complex.I • x 2 := hx 0
  have x1 : x 1 * x 2 - x 2 * x 1 = Complex.I • x 0 := hx 1
  have x2 : x 2 * x 0 - x 0 * x 2 = Complex.I • x 1 := hx 2
  have y0 : y 0 * y 1 - y 1 * y 0 = Complex.I • y 2 := hy 0
  have y1 : y 1 * y 2 - y 2 * y 1 = Complex.I • y 0 := hy 1
  have y2 : y 2 * y 0 - y 0 * y 2 = Complex.I • y 1 := hy 2
  have h1 : tripleOf x y x = -(y 0 * (x 1 * x 2 - x 2 * x 1) + y 1 * (x 2 * x 0 - x 0 * x 2) +
      y 2 * (x 0 * x 1 - x 1 * x 0)) := by
    simp only [tripleOf_eq, mul_sub, hxy']
    abel
  rw [h1, tripleOf_eq, x0, x1, x2, y0, y1, y2]
  simp only [mul_smul_comm, hxy]
  module

/-- `[(x + y)², (y + z)²] = -4i x·(y × z)` if the squares are scalars. -/
lemma commutator_squares {x y z : Fin 3 → R} {c1 c2 c3 : ℂ}
    (hyx : ∀ k l, y k * x l = x l * y k) (hzx : ∀ k l, z k * x l = x l * z k)
    (hzy : ∀ k l, z k * y l = y l * z k)
    (hy : ∀ k, y k * y (k + 1) - y (k + 1) * y k = Complex.I • y (k + 2))
    (h1 : ∑ k, x k * x k = c1 • (1 : R)) (h2 : ∑ k, y k * y k = c2 • (1 : R))
    (h3 : ∑ k, z k * z k = c3 • (1 : R)) :
    (∑ k, (x k + y k) ^ 2) * (∑ k, (y k + z k) ^ 2) -
      (∑ k, (y k + z k) ^ 2) * (∑ k, (x k + y k) ^ 2) = (-4 * Complex.I) • tripleOf x y z := by
  have e1 : ∑ k, (x k + y k) ^ 2 = (c1 + c2) • (1 : R) + (2 : ℂ) • ∑ k, x k * y k := by
    rw [add_smul, ← h1, ← h2, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq, mul_add, add_mul, add_mul, hyx]
    module
  have e2 : ∑ k, (y k + z k) ^ 2 = (c2 + c3) • (1 : R) + (2 : ℂ) • ∑ k, y k * z k := by
    rw [add_smul, ← h2, ← h3, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sq, mul_add, add_mul, add_mul, hzy]
    module
  have y0 : y 0 * y 1 - y 1 * y 0 = Complex.I • y 2 := hy 0
  have y1 : y 1 * y 2 - y 2 * y 1 = Complex.I • y 0 := hy 1
  have y2 : y 2 * y 0 - y 0 * y 2 = Complex.I • y 1 := hy 2
  have w0 : ∀ w, y 1 * (y 0 * w) = y 0 * (y 1 * w) - Complex.I • (y 2 * w) := fun w => by
    rw [← smul_mul_assoc, ← y0]; noncomm_ring
  have w1 : ∀ w, y 2 * (y 1 * w) = y 1 * (y 2 * w) - Complex.I • (y 0 * w) := fun w => by
    rw [← smul_mul_assoc, ← y1]; noncomm_ring
  have w2 : ∀ w, y 2 * (y 0 * w) = y 0 * (y 2 * w) + Complex.I • (y 1 * w) := fun w => by
    rw [← smul_mul_assoc, ← y2]; noncomm_ring
  have hyx' : ∀ k l w, y k * (x l * w) = x l * (y k * w) := fun k l w => by
    rw [← mul_assoc, hyx, mul_assoc]
  have hzx' : ∀ k l w, z k * (x l * w) = x l * (z k * w) := fun k l w => by
    rw [← mul_assoc, hzx, mul_assoc]
  have key : (∑ k, x k * y k) * (∑ k, y k * z k) - (∑ k, y k * z k) * (∑ k, x k * y k) =
      (-Complex.I) • tripleOf x y z := by
    rw [tripleOf_eq]
    simp only [Fin.sum_univ_three, mul_add, add_mul, mul_assoc, hzx', hyx', hzy, w0, w1, w2, mul_sub,
      mul_smul_comm]
    module
  have h4 : (-4 * Complex.I) • tripleOf x y z = (4 : ℂ) • ((-Complex.I) • tripleOf x y z) := by
    module
  rw [e1, e2, h4, ← key]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

end Algebra

/-! ### The triple products of the vertex -/

variable {n : ℕ} (a : Fin n → ℕ)

lemma tripleProduct_eq_tripleOf (I K L : Fin n) :
    tripleProduct a I K L = tripleOf (spinOn a I) (spinOn a K) (spinOn a L) := rfl

lemma tripleProduct_swap {I K L : Fin n} (h : K ≠ L) :
    tripleProduct a I K L = -tripleProduct a I L K :=
  tripleOf_swap fun k l => spinOn_commute a h k l

lemma tripleProduct_cycle {I K L : Fin n} (h1 : I ≠ K) (h2 : I ≠ L) :
    tripleProduct a I K L = tripleProduct a K L I :=
  tripleOf_cycle (fun k l => spinOn_commute a h1.symm k l) fun k l => spinOn_commute a h2.symm k l

lemma tripleProduct_self {I K : Fin n} (h : I ≠ K) :
    tripleProduct a I K I + tripleProduct a I K K = 0 :=
  tripleOf_self (spinOn_commute a h) (spinOn_comm a I) (spinOn_comm a K)

variable {a}

lemma toEuclideanLin_mul_total (M : Matrix (SpinIndex a) (SpinIndex a) ℂ) (k : Fin 3)
    {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (M * ∑ I, spinOn a I k) ψ = 0 := by
  have h := mem_invariantSpace.1 hψ k
  have h2 : toEuclideanLin (M * ∑ I, spinOn a I k) ψ =
      toEuclideanLin M (toEuclideanLin (∑ I, spinOn a I k) ψ) :=
    congrArg (WithLp.toLp 2) (mulVec_mulVec _ _ _).symm
  rw [h2, h, map_zero]

/-- On invariant vectors `∑_L J_I·(J_K × J_L) = 0`. -/
lemma sum_tripleProduct (I K : Fin n) {ψ : EuclideanSpace ℂ (SpinIndex a)}
    (hψ : ψ ∈ invariantSpace a) : ∑ L, toEuclideanLin (tripleProduct a I K L) ψ = 0 := by
  have h : ∑ L, tripleProduct a I K L = ∑ k : Fin 3,
      ((spinOn a I k * spinOn a K (k + 1)) * ∑ L, spinOn a L (k + 2) -
        (spinOn a I k * spinOn a K (k + 2)) * ∑ L, spinOn a L (k + 1)) := by
    unfold tripleProduct
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun L _ => by rw [mul_sub, mul_assoc, mul_assoc]
  rw [← LinearMap.sum_apply, ← map_sum, h, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_mul_total _ _ hψ, toEuclideanLin_mul_total _ _ hψ,
    sub_zero]

/-- Closure: for two edges `I`, `K` the triple products with the other edges add up to zero. -/
lemma sum_tripleProduct_ne {I K : Fin n} (h : I ≠ K) {ψ : EuclideanSpace ℂ (SpinIndex a)}
    (hψ : ψ ∈ invariantSpace a) :
    ∑ L, (if L = I ∨ L = K then 0 else toEuclideanLin (tripleProduct a I K L) ψ) = 0 := by
  have h1 := sum_tripleProduct I K hψ
  have h2 : ∑ L, (if L = I ∨ L = K then toEuclideanLin (tripleProduct a I K L) ψ else 0) = 0 := by
    rw [← Finset.sum_filter]
    have : univ.filter (fun L => L = I ∨ L = K) = {I, K} := by ext; simp
    rw [this, Finset.sum_pair h, ← LinearMap.add_apply, ← map_add, tripleProduct_self a h, map_zero,
      LinearMap.zero_apply]
  have h3 : ∀ L, (if L = I ∨ L = K then 0 else toEuclideanLin (tripleProduct a I K L) ψ) =
      toEuclideanLin (tripleProduct a I K L) ψ -
        (if L = I ∨ L = K then toEuclideanLin (tripleProduct a I K L) ψ else 0) := fun L => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun L _ => h3 L, Finset.sum_sub_distrib, h1, h2, sub_zero]

end VolumeGap

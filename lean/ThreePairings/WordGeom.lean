/-
"The Three Pairings on One State", Section 4: two complementary pairs of outer spins have nearly the same spin on the invariant space
(`near_zero`), and the energy bound for the interior intervals with the cutoff `(1 + V / H²)⁻¹` (`cutoff_energy`, `deficit_bound`).
-/
import ThreePairings.WordOp

namespace ThreePairings.Word

open Matrix Finset VolumeGap ConservedQuantity

section Near

variable {a : Fin 5 → ℕ} {I K L N : Fin 5}

/-- The five edges are `0, I, K, L, N`. -/
def Closed (a : Fin 5 → ℕ) (I K L N : Fin 5) : Prop :=
  I ≠ K ∧ L ≠ N ∧ I ≠ L ∧ I ≠ N ∧ K ≠ L ∧ K ≠ N ∧ ∀ k, tot a k = (spinOn a I k + spinOn a K k) + ((spinOn a L k + spinOn a N k) + spinOn a 0 k)

lemma act_tot {v : Sp a} (hv : v ∈ invariantSpace a) (k : Fin 3) : toEuclideanLin (tot a k) v = 0 := mem_invariantSpace.1 hv k

lemma pairCas_comm (h : Closed a I K L N) : pairCas a I K * pairCas a L N = pairCas a L N * pairCas a I K := by
  obtain ⟨-, -, h1, h2, h3, h4, -⟩ := h
  have hc : ∀ k l, (spinOn a I k + spinOn a K k) * (spinOn a L l + spinOn a N l) = (spinOn a L l + spinOn a N l) * (spinOn a I k + spinOn a K k) := by
    intro k l
    simp only [add_mul, mul_add, spinOn_commute a h1 k l, spinOn_commute a h2 k l, spinOn_commute a h3 k l, spinOn_commute a h4 k l]
    abel
  unfold pairCas
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (spinOn a L l + spinOn a N l), hc, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (spinOn a I k + spinOn a K k), hc]
  simp only [Matrix.mul_assoc]

lemma pairFun_comm (h : Closed a I K L N) (f g : ℝ → ℂ) : pairFun a I K f * pairFun a L N g = pairFun a L N g * pairFun a I K f :=
  pairFun_commute a I K (pairFun_commute a L N (pairCas_comm h).symm g).symm f

lemma nq_near (h : Closed a I K L N) {v : Sp a} (hv : v ∈ invariantSpace a) :
    nq (fun k => spinOn a I k + spinOn a K k) v ≤ nq (fun k => spinOn a L k + spinOn a N k) v + √(casR (a 0)) * ‖v‖ := by
  rw [← nq_spinOn 0 v]
  refine le_trans (le_of_eq ?_) (nq_add_le _ _ v)
  refine nq_congr_neg fun k => ?_
  have h1 := act_tot hv k
  rw [h.2.2.2.2.2.2 k, act_add] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- A state cannot have the spin `≥ x` in the pair `(I, K)` and the spin `≤ y` in the complementary pair, if `x > y + √C_J + 1`. -/
theorem near_zero (h : Closed a I K L N) {v : Sp a} (hv : v ∈ invariantSpace a) {x y : ℝ} (hy : 0 ≤ y) (hxy : y + √(casR (a 0)) + 1 < x)
    {f g : ℝ → ℂ} (hf : ∀ l, f l ≠ 0 → x ≤ l) (hg : ∀ l, g l ≠ 0 → l ≤ y) :
    toEuclideanLin (pairFun a L N g) (toEuclideanLin (pairFun a I K f) v) = 0 := by
  set w := toEuclideanLin (pairFun a L N g) (toEuclideanLin (pairFun a I K f) v) with hw
  have hw' : w = toEuclideanLin (pairFun a I K f) (toEuclideanLin (pairFun a L N g) v) := by
    rw [hw, ← act_mul, ← act_mul, pairFun_comm h]
  have hwi : w ∈ invariantSpace a := (isScalar_pairFun L N g).mem ((isScalar_pairFun I K f).mem hv)
  have hs := Real.sqrt_nonneg (casR (a 0))
  have h1 : (x * ‖w‖) ^ 2 ≤ nq (fun k => spinOn a I k + spinOn a K k) w ^ 2 := by
    rw [nq_pair_sq, re_inner_cas h.1, mul_pow, ← sum_wt a I K, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h0 : f (sval a I K i) = 0
    · rw [hw', wt_pairFun, h0]; simp
    · have := hf _ h0
      exact mul_le_mul_of_nonneg_right (by nlinarith) (wt_nonneg ..)
  have h2 : nq (fun k => spinOn a L k + spinOn a N k) w ^ 2 ≤ ((y + 1) * ‖w‖) ^ 2 := by
    rw [nq_pair_sq, re_inner_cas h.2.1, mul_pow, ← sum_wt a L N, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h0 : g (sval a L N i) = 0
    · rw [hw, wt_pairFun, h0]; simp
    · have := hg _ h0
      have := sval_nonneg h.2.1 i
      exact mul_le_mul_of_nonneg_right (by nlinarith) (wt_nonneg ..)
  have h3 := le_of_sq_le_sq h1 (nq_nonneg _ _)
  have h4 := le_of_sq_le_sq h2 (by positivity)
  have h5 := nq_near h hwi
  by_contra h0
  have h6 : 0 < ‖w‖ := norm_pos_iff.2 h0
  nlinarith

end Near

section Energy

variable {R : Type*} [Ring R] [Algebra ℂ R]

lemma double_comm {y : Fin 3 → R} (hy : Racah.IsAng y) (k : Fin 3) :
    ∑ i, (y i * y i * y k + y k * (y i * y i) - 2 * (y i * y k * y i)) = 2 * y k := by
  have key : ∀ p q r : R, p * q - q * p = Complex.I • r → r * p - p * r = Complex.I • q → p * p * q + q * (p * p) - 2 * (p * q * p) = q := by
    intro p q r h1 h2
    have : p * p * q + q * (p * p) - 2 * (p * q * p) = p * (p * q - q * p) - (p * q - q * p) * p := by noncomm_ring
    rw [this, h1, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← neg_sub (r * p), h2, smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  have key' : ∀ p q r : R, q * p - p * q = Complex.I • r → p * r - r * p = Complex.I • q → p * p * q + q * (p * p) - 2 * (p * q * p) = q := by
    intro p q r h1 h2
    have : p * p * q + q * (p * p) - 2 * (p * q * p) = (q * p - p * q) * p - p * (q * p - p * q) := by noncomm_ring
    rw [this, h1, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← neg_sub (p * r), h2, smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  simp only [Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl] at h0 h1 h2
  have h : ∀ p : R, p * p * p + p * (p * p) - 2 * (p * p * p) = 0 := fun p => by noncomm_ring
  rw [Fin.sum_univ_three]
  fin_cases k
  · change y 0 * y 0 * y 0 + y 0 * (y 0 * y 0) - 2 * (y 0 * y 0 * y 0) + (y 1 * y 1 * y 0 + y 0 * (y 1 * y 1) - 2 * (y 1 * y 0 * y 1)) + (y 2 * y 2 * y 0 + y 0 * (y 2 * y 2) - 2 * (y 2 * y 0 * y 2)) = 2 * y 0
    rw [h, key' _ _ _ h0 h1, key _ _ _ h2 h1]; noncomm_ring
  · change y 0 * y 0 * y 1 + y 1 * (y 0 * y 0) - 2 * (y 0 * y 1 * y 0) + (y 1 * y 1 * y 1 + y 1 * (y 1 * y 1) - 2 * (y 1 * y 1 * y 1)) + (y 2 * y 2 * y 1 + y 1 * (y 2 * y 2) - 2 * (y 2 * y 1 * y 2)) = 2 * y 1
    rw [h, key _ _ _ h0 h2, key' _ _ _ h1 h2]; noncomm_ring
  · change y 0 * y 0 * y 2 + y 2 * (y 0 * y 0) - 2 * (y 0 * y 2 * y 0) + (y 1 * y 1 * y 2 + y 2 * (y 1 * y 1) - 2 * (y 1 * y 2 * y 1)) + (y 2 * y 2 * y 2 + y 2 * (y 2 * y 2) - 2 * (y 2 * y 2 * y 2)) = 2 * y 2
    rw [h, key' _ _ _ h2 h0, key _ _ _ h1 h0]; noncomm_ring

/-- `U V + V U = 2 ∑ Aᵢ V Aᵢ + 4 𝐲·𝐳` for `𝐀 = 𝐱 + 𝐲`, `U = 𝐀²`, `V = (𝐲 + 𝐳)²`. -/
theorem anticomm_eq {x y z : Fin 3 → R} (hy : Racah.IsAng y) (hxy : Racah.Comm x y) (hxz : Racah.Comm x z) (hyz : Racah.Comm y z) {cy cz : ℂ}
    (hcy : ∑ k, y k * y k = cy • (1 : R)) (hcz : ∑ k, z k * z k = cz • (1 : R)) :
    (∑ i, (x i + y i) * (x i + y i)) * (∑ k, (y k + z k) * (y k + z k)) + (∑ k, (y k + z k) * (y k + z k)) * (∑ i, (x i + y i) * (x i + y i)) =
      2 * ∑ i, (x i + y i) * (∑ k, (y k + z k) * (y k + z k)) * (x i + y i) + 4 * ∑ k, y k * z k := by
  have hV : ∑ k, (y k + z k) * (y k + z k) = (cy + cz) • (1 : R) + 2 * ∑ k, y k * z k := by
    rw [add_smul, ← hcy, ← hcz, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [add_mul, mul_add, mul_add, ← hyz k k]; noncomm_ring
  have hik : ∀ i k, (x i + y i) * (x i + y i) * (y k * z k) + y k * z k * ((x i + y i) * (x i + y i)) - 2 * ((x i + y i) * (y k * z k) * (x i + y i)) =
      (y i * y i * y k + y k * (y i * y i) - 2 * (y i * y k * y i)) * z k := by
    intro i k
    have h1 : z k * (x i + y i) = (x i + y i) * z k := by rw [mul_add, add_mul, hxz, hyz]
    have h2 : (x i + y i) * y k - y k * (x i + y i) = y i * y k - y k * y i := by rw [mul_add, add_mul, hxy]; abel
    have h3 : x i * (y i * y k - y k * y i) = (y i * y k - y k * y i) * x i := by
      have e1 : Commute (x i) (y i) := hxy i i
      have e2 : Commute (x i) (y k) := hxy i k
      exact ((e1.mul_right e2).sub_right (e2.mul_right e1)).eq
    calc _ = ((x i + y i) * ((x i + y i) * y k - y k * (x i + y i)) - ((x i + y i) * y k - y k * (x i + y i)) * (x i + y i)) * z k := by
          rw [show y k * z k * ((x i + y i) * (x i + y i)) = y k * (z k * (x i + y i)) * (x i + y i) by noncomm_ring,
            show (x i + y i) * (y k * z k) * (x i + y i) = (x i + y i) * y k * (z k * (x i + y i)) by noncomm_ring, h1,
            show y k * ((x i + y i) * z k) * (x i + y i) = y k * (x i + y i) * (z k * (x i + y i)) by noncomm_ring, h1]
          noncomm_ring
      _ = _ := by
          rw [h2, add_mul, mul_add, h3]; noncomm_ring
  have hsum : ∑ i, ((x i + y i) * (x i + y i) * (∑ k, y k * z k) + (∑ k, y k * z k) * ((x i + y i) * (x i + y i)) -
      2 * ((x i + y i) * (∑ k, y k * z k) * (x i + y i))) = 2 * ∑ k, y k * z k := by
    have : ∀ i, (x i + y i) * (x i + y i) * (∑ k, y k * z k) + (∑ k, y k * z k) * ((x i + y i) * (x i + y i)) -
      2 * ((x i + y i) * (∑ k, y k * z k) * (x i + y i)) = ∑ k, (y i * y i * y k + y k * (y i * y i) - 2 * (y i * y k * y i)) * z k := by
      intro i
      rw [mul_sum, sum_mul, mul_sum, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => hik i k
    rw [sum_congr rfl fun i _ => this i, sum_comm, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul, double_comm hy, mul_assoc]
  rw [hV]
  set W := ∑ k, y k * z k
  rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum] at hsum
  clear_value W
  have h4 : ∑ i, (x i + y i) * ((cy + cz) • (1 : R) + 2 * W) * (x i + y i) =
      (cy + cz) • (∑ i, (x i + y i) * (x i + y i)) + 2 * ∑ i, (x i + y i) * W * (x i + y i) := by
    rw [smul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    generalize x i + y i = A
    rw [mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc]; noncomm_ring
  rw [h4]
  set U := ∑ i, (x i + y i) * (x i + y i)
  set X := ∑ i, (x i + y i) * W * (x i + y i)
  have h5 : U * W + W * U = 2 * W + 2 * X := by rw [← hsum]; abel
  calc _ = 2 * ((cy + cz) • U) + 2 * (U * W + W * U) := by
        rw [mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]; noncomm_ring
    _ = _ := by rw [h5]; noncomm_ring

end Energy

section Cutoff

variable {a : Fin 5 → ℕ} {I K L N : Fin 5}

lemma casR_nonneg (s : ℕ) : 0 ≤ casR s := by unfold casR; positivity

lemma casimir_eq (I : Fin 5) : ∑ k, spinOn a I k * spinOn a I k = ((casR (a I) : ℝ) : ℂ) • (1 : Op a) := by
  rw [spinOn_casimir]; congr 1; unfold casR; push_cast; ring

/-- The cutoff `(1 + l (l + 1) / H²)⁻¹`. -/
noncomputable def cutoff (H l : ℝ) : ℝ := (1 + l * (l + 1) / H ^ 2)⁻¹

lemma re_sum_act (B C : Fin 3 → Op a) (hB : ∀ k, (B k)ᴴ = B k) (v : Sp a) :
    (inner ℂ v (toEuclideanLin (∑ k, B k * C k) v)).re = ∑ k, (inner ℂ (toEuclideanLin (B k) v) (toEuclideanLin (C k) v)).re := by
  rw [map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [act_mul, inner_act', hB]

/-- The product of the energies of two overlapping pairs is bounded below. -/
theorem anticomm_form (hIK : I ≠ K) (hIL : I ≠ L) (hKL : K ≠ L) (η : Sp a) :
    -((casR (a K) + casR (a L)) * ‖η‖ ^ 2) ≤ (inner ℂ (toEuclideanLin (pairCas a I K) η) (toEuclideanLin (pairCas a K L) η)).re := by
  set A : Fin 3 → Op a := fun k => spinOn a I k + spinOn a K k with hA
  set U := pairCas a I K with hU
  set V := pairCas a K L with hV
  have hAh : ∀ k, (A k)ᴴ = A k := fun k => (spinOn_isHermitian a I k).add (spinOn_isHermitian a K k)
  have hUh : Uᴴ = U := pairCas_isHermitian a I K
  have hVh : Vᴴ = V := pairCas_isHermitian a K L
  set D : Op a := ∑ k, spinOn a K k * spinOn a L k with hD
  set X : Op a := ∑ i, A i * (V * A i) with hX
  have hc : U * V + V * U = X + X + ((D + D) + (D + D)) := by
    have hc := anticomm_eq (x := spinOn a I) (y := spinOn a K) (z := spinOn a L) (spinOn_comm a K) (fun k l => spinOn_commute a hIK k l)
      (fun k l => spinOn_commute a hIL k l) (fun k l => spinOn_commute a hKL k l) (casimir_eq K) (casimir_eq L)
    refine hc.trans ?_
    rw [hX, hD, two_mul, show (4 : Op a) = 2 + 2 by norm_num, add_mul, two_mul]
    simp only [Matrix.mul_assoc]
    rfl
  have h2 := congrArg (fun B => (inner ℂ η (toEuclideanLin B η)).re) hc
  have s1 : (inner ℂ η (toEuclideanLin (U * V) η)).re = (inner ℂ (toEuclideanLin U η) (toEuclideanLin V η)).re := by
    rw [act_mul, inner_act' U, hUh]
  have s2 : (inner ℂ η (toEuclideanLin (V * U) η)).re = (inner ℂ (toEuclideanLin U η) (toEuclideanLin V η)).re := by
    rw [act_mul, inner_act' V, hVh, ← inner_conj_symm, Complex.conj_re]
  have e2 : (inner ℂ η (toEuclideanLin X η)).re = ∑ i, (inner ℂ (toEuclideanLin (A i) η) (toEuclideanLin V (toEuclideanLin (A i) η))).re := by
    rw [hX, re_sum_act _ _ hAh]
    exact sum_congr rfl fun i _ => by rw [act_mul]
  have e5 := re_sum_act (spinOn a K) (spinOn a L) (fun k => spinOn_isHermitian a K k) η
  rw [← hD] at e5
  simp only [act_add, inner_add_right, Complex.add_re, s1, s2, e2, e5] at h2
  have e3 : 0 ≤ ∑ i, (inner ℂ (toEuclideanLin (A i) η) (toEuclideanLin V (toEuclideanLin (A i) η))).re :=
    sum_nonneg fun i _ => by rw [← nq_pair_sq]; positivity
  have e4 : -((casR (a K) + casR (a L)) * ‖η‖ ^ 2) ≤ 2 * ∑ k, (inner ℂ (toEuclideanLin (spinOn a K k) η) (toEuclideanLin (spinOn a L k) η)).re := by
    have f1 : nq (spinOn a K) η ^ 2 = casR (a K) * ‖η‖ ^ 2 := by rw [nq_spinOn, mul_pow, Real.sq_sqrt (casR_nonneg _)]
    have f2 : nq (spinOn a L) η ^ 2 = casR (a L) * ‖η‖ ^ 2 := by rw [nq_spinOn, mul_pow, Real.sq_sqrt (casR_nonneg _)]
    rw [add_mul, ← f1, ← f2, nq_sq, nq_sq, ← sum_add_distrib, ← sum_neg_distrib, mul_sum]
    refine sum_le_sum fun k _ => ?_
    have := abs_le.1 (le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) (toEuclideanLin (spinOn a K k) η) (toEuclideanLin (spinOn a L k) η)))
    nlinarith [this.1, sq_nonneg (‖toEuclideanLin (spinOn a K k) η‖ - ‖toEuclideanLin (spinOn a L k) η‖)]
  linarith

/-- The cutoff in `(J_K + J_L)²` costs the energy `(J_I + J_K)²` only `2 (C_K + C_L) / H²`. -/
theorem cutoff_energy (hIK : I ≠ K) (hIL : I ≠ L) (hKL : K ≠ L) {H : ℝ} (hH : 0 < H) (φ : Sp a) :
    nq (fun k => spinOn a I k + spinOn a K k) (toEuclideanLin (pairFun a K L fun l => (cutoff H l : ℂ)) φ) ^ 2 ≤
      nq (fun k => spinOn a I k + spinOn a K k) φ ^ 2 +
        2 * (casR (a K) + casR (a L)) / H ^ 2 * ‖toEuclideanLin (pairFun a K L fun l => (cutoff H l : ℂ)) φ‖ ^ 2 := by
  set η := toEuclideanLin (pairFun a K L fun l => (cutoff H l : ℂ)) φ with hη
  set A : Fin 3 → Op a := fun k => spinOn a I k + spinOn a K k with hA
  set U := pairCas a I K with hU
  set V := pairCas a K L with hV
  have hAh : ∀ k, (A k)ᴴ = A k := fun k => (spinOn_isHermitian a I k).add (spinOn_isHermitian a K k)
  have hφ : φ = η + ((1 / H ^ 2 : ℝ) : ℂ) • toEuclideanLin V η := by
    have : (1 : Op a) = (pairFun a K L fun l => (cutoff H l : ℂ)) +
        ((1 / H ^ 2 : ℝ) : ℂ) • (V * pairFun a K L fun l => (cutoff H l : ℂ)) := by
      have h1 : ((1 / H ^ 2 : ℝ) : ℂ) • V = pairFun a K L fun l => ((1 / H ^ 2 : ℝ) : ℂ) * (l * (l + 1)) := by
        rw [← pairFun_mul a K L (fun _ => ((1 / H ^ 2 : ℝ) : ℂ)) fun l => l * (l + 1), pairFun_const, pairFun_cas a hKL, smul_mul_assoc, one_mul]
      rw [← smul_mul_assoc, h1, pairFun_mul, pairFun_add]
      rw [← one_smul ℂ (1 : Op a), ← pairFun_const a K L]
      refine pairFun_congr a K L fun i => ?_
      have h2 := sval_nonneg hKL i
      have h3 : (1 + sval a K L i * (sval a K L i + 1) / H ^ 2) ≠ 0 := by positivity
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1
      unfold cutoff
      field_simp
    conv_lhs => rw [← act_one φ, this, act_add, act_smul, act_mul]
  have hn : nq A η ^ 2 = (inner ℂ η (toEuclideanLin U η)).re := nq_pair_sq I K η
  have hUh : Uᴴ = U := pairCas_isHermitian a I K
  have hVh : Vᴴ = V := pairCas_isHermitian a K L
  have h1 : -((casR (a K) + casR (a L)) * ‖η‖ ^ 2) ≤ (inner ℂ (toEuclideanLin U η) (toEuclideanLin V η)).re := anticomm_form hIK hIL hKL η
  -- the energy of `η` against `φ`
  have h2 : (inner ℂ (toEuclideanLin U η) φ).re ≤ (nq A η ^ 2 + nq A φ ^ 2) / 2 := by
    have : inner ℂ (toEuclideanLin U η) φ = ∑ k, inner ℂ (toEuclideanLin (A k) η) (toEuclideanLin (A k) φ) := by
      rw [inner_act, hUh]
      change inner ℂ η (toEuclideanLin (∑ k, A k * A k) φ) = _
      rw [map_sum, LinearMap.sum_apply, inner_sum]
      exact sum_congr rfl fun k _ => by rw [act_mul, inner_act', hAh]
    rw [this, Complex.re_sum, nq_sq, nq_sq, ← sum_add_distrib, sum_div]
    refine sum_le_sum fun k _ => ?_
    have := (abs_le.1 (le_trans (Complex.abs_re_le_norm _) (norm_inner_le_norm (𝕜 := ℂ) (toEuclideanLin (A k) η) (toEuclideanLin (A k) φ)))).2
    nlinarith [sq_nonneg (‖toEuclideanLin (A k) η‖ - ‖toEuclideanLin (A k) φ‖)]
  have h3 : (inner ℂ (toEuclideanLin U η) φ).re = nq A η ^ 2 + 1 / H ^ 2 * (inner ℂ (toEuclideanLin U η) (toEuclideanLin V η)).re := by
    conv_lhs => rw [hφ]
    rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, hn, inner_act, hUh]
  have h4 : 1 / H ^ 2 * -((casR (a K) + casR (a L)) * ‖η‖ ^ 2) ≤ 1 / H ^ 2 * (inner ℂ (toEuclideanLin U η) (toEuclideanLin V η)).re :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : 2 * (casR (a K) + casR (a L)) / H ^ 2 * ‖η‖ ^ 2 = -2 * (1 / H ^ 2 * -((casR (a K) + casR (a L)) * ‖η‖ ^ 2)) := by ring
  rw [h5]
  linarith

/-- The energy `(J_K + J_L)²` after the cutoff. -/
theorem cutoff_energy' (hKL : K ≠ L) {H : ℝ} (hH : 0 < H) (φ : Sp a) :
    nq (fun k => spinOn a K k + spinOn a L k) (toEuclideanLin (pairFun a K L fun l => (cutoff H l : ℂ)) φ) ^ 2 ≤ H ^ 2 * ‖φ‖ ^ 2 := by
  rw [nq_pair_sq, re_inner_cas hKL, ← sum_wt a K L, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [wt_pairFun, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg ..)
  have h := sval_nonneg hKL i
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, cutoff]
  set y := sval a K L i * (sval a K L i + 1) with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : 0 < 1 + y / H ^ 2 := by positivity
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  have h2 : H ^ 2 * (1 + y / H ^ 2) ^ 2 = H ^ 2 + 2 * y + y ^ 2 / H ^ 2 := by field_simp; ring
  rw [h2]
  have : 0 ≤ y ^ 2 / H ^ 2 := by positivity
  nlinarith [sq_nonneg H]

/-- The sum rule of the three pairs of `I, K, L` on the invariant space, as an upper bound for the two energies, applied to the part of the
state in which the pair `(I, L)` has the spin `≤ C - δ`. -/
theorem deficit_bound (h : Closed a I L K N) {η : Sp a} (hη : η ∈ invariantSpace a) {δ : ℝ} (hδ : 0 ≤ δ) {f : ℝ → ℂ}
    (hf : ∀ l, ‖f l‖ ≤ 1) (hf' : ∀ l, f l ≠ 0 → l ≤ ((a I : ℝ) + a L) / 2 - δ) :
    δ * (((a I : ℝ) + a L) / 2) * ‖toEuclideanLin (pairFun a I L f) η‖ ^ 2 ≤
      (((a I : ℝ) + a L) / 2 * (((a I : ℝ) + a L) / 2 + 1) - (casR (a I) + casR (a K) + casR (a L)) -
        (casR (a N) - 2 * √(casR (a 0)) * √(casR (a N)))) * ‖η‖ ^ 2 +
      nq (fun k => spinOn a I k + spinOn a K k) η ^ 2 + nq (fun k => spinOn a K k + spinOn a L k) η ^ 2 := by
  set C := ((a I : ℝ) + a L) / 2 with hC
  have h1 : nq (fun k => spinOn a I k + spinOn a L k) η ^ 2 + δ * C * ‖toEuclideanLin (pairFun a I L f) η‖ ^ 2 ≤ C * (C + 1) * ‖η‖ ^ 2 := by
    rw [nq_pair_sq, re_inner_cas h.1, norm_pairFun_sq, ← sum_wt a I L, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h2 := sval_nonneg h.1 i
    have h3 : sval a I L i ≤ C := sval_le h.1 i
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (wt_nonneg ..)
    by_cases h0 : f (sval a I L i) = 0
    · rw [h0]; simp only [norm_zero]; nlinarith
    · have h4 := hf' _ h0
      have h5 : ‖f (sval a I L i)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hf _)
      have h6 : δ * C * ‖f (sval a I L i)‖ ^ 2 ≤ δ * C := mul_le_of_le_one_right (by nlinarith) h5
      nlinarith [mul_nonneg h2 (sub_nonneg.2 h4), mul_nonneg hδ h2]
  have h2 : nq (fun k => spinOn a I k + spinOn a K k) η ^ 2 + nq (fun k => spinOn a K k + spinOn a L k) η ^ 2 +
      nq (fun k => spinOn a I k + spinOn a L k) η ^ 2 = nq (fun k => spinOn a I k + spinOn a K k + spinOn a L k) η ^ 2 +
        (casR (a I) + casR (a K) + casR (a L)) * ‖η‖ ^ 2 := by
    have hh : ∀ J k, (spinOn a J k).IsHermitian := spinOn_isHermitian a
    have f0 : ∀ J, casR (a J) * ‖η‖ ^ 2 = (inner ℂ η (toEuclideanLin (∑ k, spinOn a J k * spinOn a J k) η)).re := fun J => by
      rw [← nq_sq_eq (hh J), nq_spinOn, mul_pow, Real.sq_sqrt (casR_nonneg _)]
    rw [nq_sq_eq fun k => (hh I k).add (hh K k), nq_sq_eq fun k => (hh K k).add (hh L k), nq_sq_eq fun k => (hh I k).add (hh L k),
      nq_sq_eq fun k => ((hh I k).add (hh K k)).add (hh L k), add_mul, add_mul, f0, f0, f0]
    simp only [← Complex.add_re, ← inner_add_right, ← act_add]
    refine congrArg (fun B => (inner ℂ η (toEuclideanLin B η)).re) ?_
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    noncomm_ring
  have h3 : √(casR (a N)) * ‖η‖ ≤ nq (fun k => spinOn a I k + spinOn a K k + spinOn a L k) η + √(casR (a 0)) * ‖η‖ := by
    rw [← nq_spinOn N, ← nq_spinOn 0]
    refine le_trans (le_of_eq ?_) (nq_add_le _ _ η)
    refine nq_congr_neg fun k => ?_
    have h4 := act_tot hη k
    rw [h.2.2.2.2.2.2 k, show (spinOn a I k + spinOn a L k) + ((spinOn a K k + spinOn a N k) + spinOn a 0 k) =
      spinOn a N k + (spinOn a I k + spinOn a K k + spinOn a L k + spinOn a 0 k) by abel, act_add] at h4
    exact eq_neg_of_add_eq_zero_left h4
  have h5 : (casR (a N) - 2 * √(casR (a 0)) * √(casR (a N))) * ‖η‖ ^ 2 ≤ nq (fun k => spinOn a I k + spinOn a K k + spinOn a L k) η ^ 2 := by
    have e1 := Real.sq_sqrt (casR_nonneg (a N))
    have e2 := nq_nonneg (fun k => spinOn a I k + spinOn a K k + spinOn a L k) η
    set n := nq (fun k => spinOn a I k + spinOn a K k + spinOn a L k) η
    have e3 := Real.sqrt_nonneg (casR (a N))
    have e4 := Real.sqrt_nonneg (casR (a 0))
    set p := √(casR (a N))
    set q := √(casR (a 0))
    have e5 := norm_nonneg η
    rw [← e1]
    by_cases hpq : p ≤ q
    · have : (p ^ 2 - 2 * q * p) * ‖η‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
      nlinarith [sq_nonneg n]
    · have h6 : 0 ≤ (p - q) * ‖η‖ := mul_nonneg (by linarith) e5
      have h7 : ((p - q) * ‖η‖) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ h6 (by linarith) 2
      nlinarith [mul_nonneg (sq_nonneg q) (sq_nonneg ‖η‖)]
  nlinarith

end Cutoff

end ThreePairings.Word

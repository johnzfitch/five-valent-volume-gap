/-
The transform, part 1: the functional calculus of a bounded symmetric operator `0 ≤ A ≤ 1` on a real Hilbert space, for continuous functions on `[0, 1]`: polynomials are bounded by
their maximum (the spectral theorem on a Krylov space), and continuous functions are limits of polynomials.
-/
import Mathlib

namespace WaveTransform.Calc

open Polynomial Filter Topology Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `0 ≤ A ≤ 1`. -/
structure Unit01 (A : H →L[ℝ] H) : Prop where
  symm : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)
  nonneg : ∀ x, 0 ≤ inner ℝ (A x) x
  le : ∀ x, inner ℝ (A x) x ≤ ‖x‖ ^ 2

theorem fin_bound {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {B : W →ₗ[ℝ] W} (hs : B.IsSymmetric)
    (h0 : ∀ x, 0 ≤ inner ℝ (B x) x) (h1 : ∀ x, inner ℝ (B x) x ≤ ‖x‖ ^ 2) {p : ℝ[X]} {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) 1, |p.eval x| ≤ M) (h : W) :
    ‖aeval B p h‖ ≤ M * ‖h‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp))
  set b := hs.eigenvectorBasis rfl with hb
  set l := hs.eigenvalues rfl with hl
  have he : ∀ i, B (b i) = l i • b i := fun i => hs.apply_eigenvectorBasis rfl i
  have hn : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hli : ∀ i, l i ∈ Icc (0 : ℝ) 1 := by
    intro i
    have a := h0 (b i)
    have c := h1 (b i)
    rw [he, inner_smul_left, real_inner_self_eq_norm_sq, hn] at a c
    simp at a c
    exact ⟨a, c⟩
  have hsp : (aeval B p).IsSymmetric := by
    induction p using Polynomial.induction_on' generalizing M with
    | add p q hp hq =>
      intro x y
      have a : ∀ p : ℝ[X], ∃ M, ∀ x ∈ Icc (0 : ℝ) 1, |p.eval x| ≤ M := fun p =>
        (isCompact_Icc.bddAbove_image (p.continuous.abs.continuousOn)).imp fun M hM x hx => hM ⟨x, hx, rfl⟩
      obtain ⟨M1, h1⟩ := a p
      obtain ⟨M2, h2⟩ := a q
      simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right]
      rw [hp h1 ((abs_nonneg _).trans (h1 0 (by simp))), hq h2 ((abs_nonneg _).trans (h2 0 (by simp)))]
    | monomial n a =>
      intro x y
      have hpow : ∀ n : ℕ, ∀ x y, inner ℝ ((B ^ n) x) y = inner ℝ x ((B ^ n) y) := by
        intro n
        induction n with
        | zero => intro x y; simp
        | succ n ih =>
          intro x y
          rw [pow_succ, Module.End.mul_apply, ih, hs, ← Module.End.mul_apply, ← pow_succ', pow_succ]
      simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, inner_smul_left, inner_smul_right]
      rw [hpow]; simp
  have hep : ∀ i, aeval B p (b i) = p.eval (l i) • b i := fun i => Module.End.aeval_apply_of_hasEigenvector (hs.hasEigenvector_eigenvectorBasis rfl i)
  have hc : ∀ i, inner ℝ (b i) (aeval B p h) = p.eval (l i) * inner ℝ (b i) h := by
    intro i
    rw [← hsp, hep, inner_smul_left]; simp
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [hc, norm_mul, mul_pow, Real.norm_eq_abs]
  gcongr
  exact hM _ (hli i)

theorem poly_bound {A : H →L[ℝ] H} (hA : Unit01 A) {p : ℝ[X]} {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) 1, |p.eval x| ≤ M) (h : H) : ‖aeval A p h‖ ≤ M * ‖h‖ := by
  set d := p.natDegree
  set W : Submodule ℝ H := Submodule.span ℝ ((fun i => (A ^ i) h) '' (Finset.range (d + 1) : Set ℕ)) with hW
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet _).image _)
  have hm : ∀ i ≤ d, (A ^ i) h ∈ W := fun i hi => Submodule.subset_span ⟨i, by simpa using Nat.lt_succ_of_le hi, rfl⟩
  let B : W →ₗ[ℝ] W := (W.orthogonalProjectionOnto.toLinearMap ∘ₗ A.toLinearMap) ∘ₗ W.subtype
  have hB : ∀ x : W, B x = W.orthogonalProjectionOnto (A x) := fun _ => rfl
  have hin : ∀ x y : W, inner ℝ (B x) y = inner ℝ (A x) (y : H) := fun x y => by
    rw [hB, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  let h' : W := ⟨h, by simpa using hm 0 (Nat.zero_le _)⟩
  have hp : ∀ i ≤ d, (((B ^ i) h' : W) : H) = (A ^ i) h := by
    intro i
    induction i with
    | zero => intro _; simp [h']
    | succ i ih =>
      intro hi
      rw [pow_succ', Module.End.mul_apply, hB, ih (by omega), pow_succ', mul_apply_eq_comp]
      have : A ((A ^ i) h) ∈ W := by
        have := hm (i + 1) hi
        rwa [pow_succ', mul_apply_eq_comp] at this
      exact Submodule.starProjection_eq_self_iff.2 this
  have hq : ((aeval B p h' : W) : H) = aeval A p h := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, LinearMap.sum_apply, sum_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [LinearMap.smul_apply, smul_apply, Submodule.coe_smul, hp i (by simpa [Nat.lt_succ_iff] using hi)]
  have := fin_bound (B := B) (fun x y => by rw [hin, hA.symm, real_inner_comm, ← hin, real_inner_comm])
    (fun x => by rw [hin]; exact hA.nonneg _) (fun x => by rw [hin]; exact hA.le _) hM h'
  rw [← hq]
  exact this

/-- `v = φ(A) h`: a limit of polynomials. -/
def Rel (A : H →L[ℝ] H) (h : H) (φ : ℝ → ℝ) (v : H) : Prop :=
  ∃ p : ℕ → ℝ[X], (∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ) 1, |(p n).eval x - φ x| ≤ ε) ∧ Tendsto (fun n => aeval A (p n) h) atTop (𝓝 v)

variable {A : H →L[ℝ] H} {h v v' : H} {φ φ' : ℝ → ℝ}

theorem Rel.dist (hA : Unit01 A) (a : Rel A h φ v) (b : Rel A h φ' v') {M : ℝ} (hM : ∀ x ∈ Icc (0 : ℝ) 1, |φ x - φ' x| ≤ M) : ‖v - v'‖ ≤ M * ‖h‖ := by
  obtain ⟨p, hp, hv⟩ := a
  obtain ⟨q, hq, hv'⟩ := b
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hδ : 0 < ε / (2 * (‖h‖ + 1)) := by positivity
  refine le_of_tendsto (hv.sub hv').norm ?_
  filter_upwards [hp _ hδ, hq _ hδ] with n h1 h2
  rw [← sub_apply, ← map_sub]
  refine (poly_bound hA (M := M + 2 * (ε / (2 * (‖h‖ + 1)))) (fun x hx => ?_) h).trans ?_
  · have a1 := h1 x hx
    have a2 := h2 x hx
    have a3 := hM x hx
    rw [eval_sub]
    rw [abs_le] at *
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  · have : 2 * (ε / (2 * (‖h‖ + 1))) * ‖h‖ ≤ ε := by
      rw [show 2 * (ε / (2 * (‖h‖ + 1))) * ‖h‖ = ε * (‖h‖ / (‖h‖ + 1)) by field_simp]
      exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
    linarith

theorem Rel.unique (hA : Unit01 A) (a : Rel A h φ v) (b : Rel A h φ' v') (e : ∀ x ∈ Icc (0 : ℝ) 1, φ x = φ' x) : v = v' := by
  have := a.dist hA b (M := 0) (fun x hx => by simp [e x hx])
  rw [zero_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem Rel.poly (p : ℝ[X]) : Rel A h (fun x => p.eval x) (aeval A p h) :=
  ⟨fun _ => p, fun ε hε => .of_forall fun _ x _ => by simpa using hε.le, tendsto_const_nhds⟩

theorem Rel.add (a : Rel A h φ v) (b : Rel A h φ' v') : Rel A h (fun x => φ x + φ' x) (v + v') := by
  obtain ⟨p, hp, hv⟩ := a
  obtain ⟨q, hq, hv'⟩ := b
  refine ⟨fun n => p n + q n, fun ε hε => ?_, by simpa using hv.add hv'⟩
  filter_upwards [hp _ (half_pos hε), hq _ (half_pos hε)] with n h1 h2 x hx
  have a1 := h1 x hx
  have a2 := h2 x hx
  rw [eval_add]
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

theorem Rel.mulX (a : Rel A h φ v) : Rel A h (fun x => x * φ x) (A v) := by
  obtain ⟨p, hp, hv⟩ := a
  refine ⟨fun n => X * p n, fun ε hε => ?_, by simpa [Function.comp_def] using (A.continuous.tendsto v).comp hv⟩
  filter_upwards [hp _ hε] with n h1 x hx
  rw [eval_mul, eval_X, ← mul_sub, abs_mul, abs_of_nonneg hx.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans (h1 x hx)

theorem Rel.mem {N : Submodule ℝ H} (hN : IsClosed (N : Set H)) (hi : ∀ x ∈ N, A x ∈ N) (hh : h ∈ N) (a : Rel A h φ v) : v ∈ N := by
  obtain ⟨p, -, hv⟩ := a
  refine hN.mem_of_tendsto hv (.of_forall fun n => ?_)
  have hpow : ∀ i : ℕ, (A ^ i) h ∈ N := by
    intro i
    induction i with
    | zero => simpa
    | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact hi _ ih
  rw [aeval_eq_sum_range, sum_apply]
  exact N.sum_mem fun i _ => N.smul_mem _ (hpow i)

theorem Rel.exists [CompleteSpace H] (hA : Unit01 A) (h : H) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) : ∃ v, Rel A h φ v := by
  have hp : ∀ n : ℕ, ∃ p : ℝ[X], ∀ x ∈ Icc (0 : ℝ) 1, |p.eval x - φ x| < 1 / (n + 1) := fun n =>
    exists_polynomial_near_of_continuousOn 0 1 φ hφ _ (by positivity)
  choose p hp using hp
  have hu : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (0 : ℝ) 1, |(p n).eval x - φ x| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn x hx => (hp n x hx).le.trans (le_trans ?_ hN.le)⟩
    gcongr
  have hc : CauchySeq fun n => aeval A (p n) h := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    have hδ : 0 < ε / (4 * (‖h‖ + 1)) := by positivity
    obtain ⟨N, hN⟩ := hu _ hδ
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← sub_apply, ← map_sub]
    refine (poly_bound hA (M := 2 * (ε / (4 * (‖h‖ + 1)))) (fun x hx => ?_) h).trans_lt ?_
    · have a1 := hN m hm x hx
      have a2 := hN n hn x hx
      rw [eval_sub]
      rw [abs_le] at *
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · rw [show 2 * (ε / (4 * (‖h‖ + 1))) * ‖h‖ = ε / 2 * (‖h‖ / (‖h‖ + 1)) by field_simp; ring]
      have : ‖h‖ / (‖h‖ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      nlinarith
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, p, fun ε hε => ?_, hv⟩
  obtain ⟨N, hN⟩ := hu ε hε
  exact eventually_atTop.2 ⟨N, hN⟩

end WaveTransform.Calc

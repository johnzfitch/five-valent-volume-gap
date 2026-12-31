/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): linear choices.
A lift with a bound for each vector of a subspace gives a linear lift with the same bound (the one of least
norm), and the orthogonal projection as a linear map.
-/
import ThreeSpin.InverseDual

namespace LowerDegrees

open Finset ThreeSpin

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The orthogonal projection on `V`. -/
theorem spin_projection (V : Submodule ℝ (κ → ℝ)) : ∃ P : (κ → ℝ) →ₗ[ℝ] (κ → ℝ), (∀ h, P h ∈ V) ∧
    ∀ h, ∀ v ∈ V, ∑ l, (h l - P h l) * v l = 0 := by
  choose P h1 h2 using proj_exists V
  have key : ∀ x ∈ V, (∀ v ∈ V, ∑ l, x l * v l = 0) → x = 0 := fun x hx h => by
    have := h x hx
    funext l
    have h3 := (sum_eq_zero_iff_of_nonneg fun l _ => mul_self_nonneg (x l)).1 this l (mem_univ l)
    exact mul_self_eq_zero.1 h3
  refine ⟨{ toFun := P, map_add' := fun x y => ?_, map_smul' := fun c x => ?_ }, h1, h2⟩
  · rw [← sub_eq_zero]
    refine key _ (V.sub_mem (h1 _) (V.add_mem (h1 _) (h1 _))) fun v hv => ?_
    have a1 := h2 (x + y) v hv
    have a2 := h2 x v hv
    have a3 := h2 y v hv
    have : ∑ l, (P (x + y) - (P x + P y)) l * v l = ∑ l, (x l - P x l) * v l +
        ∑ l, (y l - P y l) * v l - ∑ l, ((x + y) l - P (x + y) l) * v l := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [this, a1, a2, a3]; ring
  · rw [RingHom.id_apply, ← sub_eq_zero]
    refine key _ (V.sub_mem (h1 _) (V.smul_mem _ (h1 _))) fun v hv => ?_
    have a1 := h2 (c • x) v hv
    have a2 := h2 x v hv
    have : ∑ l, (P (c • x) - c • P x) l * v l = c * ∑ l, (x l - P x l) * v l -
        ∑ l, ((c • x) l - P (c • x) l) * v l := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, a1, a2]; ring

/-- **A linear lift.** `X` is the space of the allowed lifts, `w` the weight of the cost. -/
theorem spin_linear_lift (T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (X : Submodule ℝ (ι → ℝ)) (V : Submodule ℝ (κ → ℝ))
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) {K : ℝ}
    (h : ∀ v ∈ V, ∃ e ∈ X, T e = v ∧ ∑ i, w i * e i ^ 2 ≤ K * ∑ l, v l ^ 2) :
    ∃ E : (κ → ℝ) →ₗ[ℝ] (ι → ℝ), ∀ v ∈ V, E v ∈ X ∧ T (E v) = v ∧
      ∑ i, w i * E v i ^ 2 ≤ K * ∑ l, v l ^ 2 := by
  classical
  -- the scaled kernel
  set D : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (1 / √(w i)) • LinearMap.proj i with hD
  have hDa : ∀ x i, D x i = 1 / √(w i) * x i := fun x i => by simp [hD]
  set Ke : Submodule ℝ (ι → ℝ) := (X ⊓ LinearMap.ker T).comap D with hKe
  obtain ⟨P, p1, p2⟩ := spin_projection Ke
  have hs : ∀ i, 0 < √(w i) := fun i => Real.sqrt_pos.2 (hw i)
  -- the lift of least norm
  set N : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => √(w i) • LinearMap.proj i with hN
  have hNa : ∀ x i, N x i = √(w i) * x i := fun x i => by simp [hN]
  have hDN : ∀ x, D (N x) = x := fun x => by
    funext i; rw [hDa, hNa]; have := hs i; field_simp
  set M : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := LinearMap.id - D ∘ₗ P ∘ₗ N with hM
  have hMa : ∀ x, M x = x - D (P (N x)) := fun x => rfl
  have hker : ∀ x, D (P (N x)) ∈ X ⊓ LinearMap.ker T := fun x => p1 (N x)
  have hNM : ∀ x, N (M x) = N x - P (N x) := fun x => by
    rw [hMa, map_sub]
    congr 1
    funext i; rw [hNa, hDa]; have := hs i; field_simp
  have horth : ∀ x, ∀ k ∈ X ⊓ LinearMap.ker T, ∑ i, w i * (M x i * k i) = 0 := fun x k hk => by
    have := p2 (N x) (N k) (by rw [hKe, Submodule.mem_comap, hDN]; exact hk)
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    have e1 : N x i - P (N x) i = √(w i) * M x i := by
      rw [← hNa, hNM]; rfl
    rw [e1, hNa]
    linear_combination -(M x i * k i) * Real.mul_self_sqrt (hw i).le
  -- the choice on a basis of `V`
  choose! L l1 l2 l3 using h
  let b := Module.Basis.ofVectorSpace ℝ V
  let E₀ : V →ₗ[ℝ] (ι → ℝ) := b.constr ℝ fun i => M (L (b i))
  obtain ⟨E, hE⟩ := E₀.exists_extend
  have hE' : ∀ v : V, E v = E₀ v := fun v => by rw [← hE]; rfl
  have q1 : ∀ v : V, E v ∈ X ∧ T (E v) = v ∧ ∀ k ∈ X ⊓ LinearMap.ker T, ∑ i, w i * (E v i * k i) = 0 := by
    intro v
    rw [hE']
    refine Submodule.span_induction (p := fun (v : V) _ => E₀ v ∈ X ∧ T (E₀ v) = v ∧
      ∀ k ∈ X ⊓ LinearMap.ker T, ∑ i, w i * (E₀ v i * k i) = 0) ?_ ?_ ?_ ?_ (b.mem_span v)
    rotate_left
    · refine ⟨by rw [map_zero]; exact X.zero_mem, by simp, fun k _ => by simp⟩
    rotate_right
    · rintro _ ⟨i, rfl⟩
      have e : E₀ (b i) = M (L (b i)) := b.constr_basis ℝ _ i
      rw [e]
      refine ⟨?_, ?_, horth _⟩
      · rw [hMa]; exact X.sub_mem (l1 _ (b i).2) (hker _).1
      · rw [hMa, map_sub, l2 _ (b i).2, LinearMap.mem_ker.1 (hker _).2, sub_zero]
    · rintro x y - - ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
      rw [map_add]
      refine ⟨X.add_mem x1 y1, by rw [map_add, x2, y2]; rfl, fun k hk => ?_⟩
      rw [← add_zero (0 : ℝ)]
      nth_rw 1 [← x3 k hk]
      rw [← y3 k hk, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
    · rintro c x - ⟨x1, x2, x3⟩
      rw [map_smul]
      refine ⟨X.smul_mem _ x1, by rw [map_smul, x2]; rfl, fun k hk => ?_⟩
      rw [← mul_zero c, ← x3 k hk, mul_sum]
      exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨E, fun v hv => ?_⟩
  obtain ⟨a1, a2, a3⟩ := q1 ⟨v, hv⟩
  refine ⟨a1, a2, le_trans ?_ (l3 v hv)⟩
  have h1 := a3 (L v - E v) ⟨X.sub_mem (l1 v hv) a1, LinearMap.mem_ker.2 (by
    rw [map_sub, l2 v hv, a2, sub_self])⟩
  have h2 : 0 ≤ ∑ i, w i * (L v i - E v i) ^ 2 := sum_nonneg fun i _ =>
    mul_nonneg (hw i).le (sq_nonneg _)
  have h3 : ∑ i, w i * L v i ^ 2 = ∑ i, w i * E v i ^ 2 + ∑ i, w i * (L v i - E v i) ^ 2 +
      2 * ∑ i, w i * (E v i * (L v - E v) i) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Pi.sub_apply]; ring
  have h1' : ∑ i, w i * (E v i * (L v - E v) i) = 0 := h1
  rw [h3, h1']; linarith

end LowerDegrees

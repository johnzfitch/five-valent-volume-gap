/-
Helper for `ray_asymptotic`: the smallest nonzero modulus under a perturbation that keeps the nullity,
and the comparison of the links of `4T` with `S` times the links of `2 U_z`.
-/
import ThreeSpin.RankSize

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap

/-! ### Perturbation at a constant nullity -/

section General

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- The triangle inequality for sums of squares. -/
lemma sum_sq_add_le {u v : ι → ℝ} {P C X : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hu : ∑ i, u i ^ 2 ≤ P ^ 2 * X) (hv : ∑ i, v i ^ 2 ≤ C ^ 2 * X) :
    ∑ i, (u i + v i) ^ 2 ≤ (P + C) ^ 2 * X := by
  have h1 := sum_mul_sq_le_sq_mul_sq univ u v
  have h2 : (∑ i, u i * v i) ^ 2 ≤ (P * C * X) ^ 2 :=
    h1.trans ((mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
      (le_of_eq (by ring)))
  have h3 : ∑ i, u i * v i ≤ P * C * X := le_of_sq_le_sq h2 (by positivity)
  have e : ∑ i, (u i + v i) ^ 2 = ∑ i, u i ^ 2 + 2 * ∑ i, u i * v i + ∑ i, v i ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e]
  nlinarith

omit [DecidableEq ι] in
/-- A matrix with entries at most `C` has norm at most `n C`. -/
lemma mulVec_sq_le_of_entries {E : Matrix ι ι ℝ} {C : ℝ} (h : ∀ i j, |E i j| ≤ C) (x : ι → ℝ) :
    ∑ i, (E *ᵥ x) i ^ 2 ≤ (Fintype.card ι * C) ^ 2 * ∑ i, x i ^ 2 := by
  have hX : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∀ i, (E *ᵥ x) i ^ 2 ≤ Fintype.card ι * C ^ 2 * ∑ i, x i ^ 2 := fun i => by
    refine (sum_mul_sq_le_sq_mul_sq univ (E i) x).trans (mul_le_mul_of_nonneg_right ?_ hX)
    refine (sum_le_card_nsmul univ _ (C ^ 2) fun j _ => ?_).trans (by simp)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  refine (sum_le_card_nsmul univ _ _ fun i _ => h1 i).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, card_univ]; ring

/-- **Perturbation.** If two symmetric matrices have the same nullity and `‖(A - B) x‖ ≤ C ‖x‖`, then
the smallest nonzero moduli differ by at most `C`. -/
theorem qmin_le_qmin_add {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hB0 : B ≠ 0)
    (hker : Module.finrank ℝ (LinearMap.ker (toLin' A)) = Module.finrank ℝ (LinearMap.ker (toLin' B)))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ∑ i, ((A - B) *ᵥ x) i ^ 2 ≤ C ^ 2 * ∑ i, x i ^ 2) :
    qmin A ≤ qmin B + C := by
  have hbpos := qmin_pos hB0 hB
  by_cases hA0 : A = 0
  · have : nonzeroModuli A = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro r ⟨μ, hμ, h0, -⟩
      obtain ⟨x, hx, e⟩ := hasEigenvalue_iff_mulVec.1 hμ
      rw [hA0, zero_mulVec] at e
      exact (smul_ne_zero h0 hx) e.symm
    rw [qmin, this, Real.sInf_empty]; linarith
  obtain ⟨μ, hμ, hμ0, hbμ⟩ := (qmin_isLeast hB0 hB).1
  obtain ⟨z, hz0, hz⟩ := hasEigenvalue_iff_mulVec.1 hμ
  set KB := LinearMap.ker (toLin' B) with hKB
  set KA := LinearMap.ker (toLin' A) with hKA
  have hperp : ∀ k ∈ KB, k ⬝ᵥ z = 0 := fun k hk => by
    have hk : B *ᵥ k = 0 := by simpa [hKB] using hk
    have e := dotProduct_mulVec_symm hB k z
    rw [hz, hk, zero_dotProduct, dotProduct_smul, smul_eq_mul] at e
    exact (mul_eq_zero.1 e).resolve_left hμ0
  -- the space `ker B ⊕ span z` is larger than `ker A`
  let J : (KB × ℝ) →ₗ[ℝ] (Module.Dual ℝ KA) :=
    { toFun := fun w =>
        { toFun := fun k => (w.1.1 + w.2 • z) ⬝ᵥ k.1
          map_add' := fun k k' => dotProduct_add _ _ _
          map_smul' := fun r k => dotProduct_smul _ _ _ }
      map_add' := fun w w' => by
        ext k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
          Submodule.coe_add, add_smul, add_dotProduct]
        ring
      map_smul' := fun r w => by
        ext k
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
          Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, add_dotProduct, smul_dotProduct,
          RingHom.id_apply, mul_smul]
        ring }
  have hJ : LinearMap.ker J ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Subspace.dual_finrank_eq, Module.finrank_prod, Module.finrank_self, hker]
    exact Nat.lt_succ_self _)
  obtain ⟨⟨k, t⟩, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hJ
  set x : ι → ℝ := k.1 + t • z with hx
  have hxA : ∀ v, A *ᵥ v = 0 → x ⬝ᵥ v = 0 := fun v hv =>
    LinearMap.congr_fun (LinearMap.mem_ker.1 hw) ⟨v, by simpa [hKA] using hv⟩
  have hkz := hperp k.1 k.2
  have hzz := dotProduct_self_pos hz0
  have hxx : ∑ i, x i ^ 2 = k.1 ⬝ᵥ k.1 + t ^ 2 * (z ⬝ᵥ z) := by
    rw [sum_sq_eq_dotProduct, hx, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_comm z, hkz]
    simp only [smul_eq_mul]; ring
  have hkk : 0 ≤ k.1 ⬝ᵥ k.1 := by
    rw [← sum_sq_eq_dotProduct]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hx0 : 0 < ∑ i, x i ^ 2 := by
    rw [hxx]
    by_cases ht : t = 0
    · have : k.1 ≠ 0 := fun hk => hw0 (Prod.ext (Subtype.ext hk) ht)
      have := dotProduct_self_pos this
      rw [ht]; linarith
    · have := mul_pos (sq_pos_of_ne_zero ht) hzz
      linarith
  have hBx : B *ᵥ x = (t * μ) • z := by
    have hk : B *ᵥ k.1 = 0 := LinearMap.mem_ker.1 k.2
    rw [hx, mulVec_add, mulVec_smul, hz, hk, zero_add, smul_smul]
  have h1 : ∑ i, (B *ᵥ x) i ^ 2 ≤ qmin B ^ 2 * ∑ i, x i ^ 2 := by
    rw [sum_sq_eq_dotProduct, hBx, smul_dotProduct, dotProduct_smul, hxx, hbμ, sq_abs]
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (sq_nonneg μ) hkk]
  have h2 := sum_sq_add_le hbpos.le hC hx0.le h1 (h x)
  have e : ∀ i, (B *ᵥ x) i + ((A - B) *ᵥ x) i = (A *ᵥ x) i := fun i => by
    rw [sub_mulVec, Pi.sub_apply]; ring
  simp only [e] at h2
  have h3 := (gapAtLeast_iff_forall hA (qmin_pos hA0 hA).le).1
    ((gapAtLeast_iff_le_qmin hA0 hA).2 le_rfl) x hxA
  exact le_of_sq_le_sq (le_of_mul_le_mul_right (h3.trans h2) hx0) (by linarith)

/-- Renaming the sites, one direction. -/
lemma hasEigenvalue_submatrix_of (T : Matrix ι ι ℝ) (e : κ ≃ ι) {μ : ℝ}
    (h : HasEigenvalue (toLin' T) μ) : HasEigenvalue (toLin' (T.submatrix e e)) μ := by
  obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 h
  refine hasEigenvalue_iff_mulVec.2 ⟨x ∘ e, fun h => hx0 (funext fun i => ?_), ?_⟩
  · simpa using congrFun h (e.symm i)
  · rw [submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id, hx]; rfl

/-- Renaming the sites. -/
lemma hasEigenvalue_submatrix (T : Matrix ι ι ℝ) (e : κ ≃ ι) {μ : ℝ} :
    HasEigenvalue (toLin' (T.submatrix e e)) μ ↔ HasEigenvalue (toLin' T) μ := by
  refine ⟨fun h => ?_, hasEigenvalue_submatrix_of T e⟩
  have := hasEigenvalue_submatrix_of _ e.symm h
  rwa [submatrix_submatrix, e.self_comp_symm, submatrix_id_id] at this

lemma qmin_submatrix (T : Matrix ι ι ℝ) (e : κ ≃ ι) : qmin (T.submatrix e e) = qmin T := by
  unfold qmin nonzeroModuli
  simp only [hasEigenvalue_submatrix]

lemma finrank_ker_submatrix (T : Matrix ι ι ℝ) (e : κ ≃ ι) :
    Module.finrank ℝ (LinearMap.ker (toLin' (T.submatrix e e))) =
      Module.finrank ℝ (LinearMap.ker (toLin' T)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (toLin' (T.submatrix e e))
  have h2 := LinearMap.finrank_range_add_finrank_ker (toLin' T)
  have h3 := rank_submatrix T e e
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  unfold Matrix.rank at h3
  rw [Fintype.card_congr e] at h1
  change Module.finrank ℝ (LinearMap.range (toLin' (T.submatrix e e))) =
    Module.finrank ℝ (LinearMap.range (toLin' T)) at h3
  omega

/-- A positive multiple. -/
lemma qmin_smul {T : Matrix ι ι ℝ} (hT : T.IsHermitian) (h0 : T ≠ 0) {r : ℝ} (hr : 0 < r) :
    qmin (r • T) = r * qmin T := by
  have hrT : r • T ≠ 0 := smul_ne_zero hr.ne' h0
  have hH : ∀ {T : Matrix ι ι ℝ}, T.IsHermitian → ∀ r : ℝ, (r • T).IsHermitian := fun hT r =>
    IsHermitian.ext fun i j => by
      have := hT.apply i j
      simp only [star_trivial, Matrix.smul_apply] at this ⊢
      rw [this]
  have key : ∀ {T : Matrix ι ι ℝ}, T.IsHermitian → T ≠ 0 → ∀ {r : ℝ}, 0 < r →
      r * qmin T ≤ qmin (r • T) := fun {T} hT h0 {r} hr => by
    refine (gapAtLeast_iff_le_qmin (smul_ne_zero hr.ne' h0) (hH hT r)).1 ?_
    have := ((gapAtLeast_iff_le_qmin h0 hT).2 le_rfl).smul r
    rwa [abs_of_pos hr] at this
  refine le_antisymm ?_ (key hT h0 hr)
  have := key (hH hT r) hrT (inv_pos.2 hr)
  rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at this
  rw [← div_eq_inv_mul, div_le_iff₀ hr] at this
  linarith

lemma finrank_ker_smul (T : Matrix ι ι ℝ) {r : ℝ} (hr : r ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (toLin' (r • T))) = Module.finrank ℝ (LinearMap.ker (toLin' T)) := by
  rw [map_smul, LinearMap.ker_smul _ _ hr]

end General

/-! ### The links -/

lemma abs_sqrt_two_sub {S Q u v : ℝ} (hQ : 0 ≤ Q) (hS : 5 * Q ≤ S) (hu : |u - S| ≤ Q)
    (hv : |v - S| ≤ Q) : |√(u * v) - S| ≤ 4 * Q := by
  rw [abs_le] at hu hv ⊢
  have h1 : S - Q ≤ √(u * v) := Real.le_sqrt_of_sq_le (by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))
  have h2 : √(u * v) ≤ S + Q := Real.sqrt_le_iff.2 ⟨by linarith, by
    rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)⟩
  constructor <;> linarith

lemma abs_sqrt_six_sub {S Q u₁ u₂ u₃ u₄ v₁ v₂ : ℝ} (hQ : 0 < Q) (hS : 5 * Q ≤ S) (h1 : |u₁ - S| ≤ Q)
    (h2 : |u₂ - S| ≤ Q) (h3 : |u₃ - S| ≤ Q) (h4 : |u₄ - S| ≤ Q) (h5 : |v₁ - S| ≤ Q)
    (h6 : |v₂ - S| ≤ Q) : |√(u₁ * u₂ * (u₃ * u₄) / (v₁ * v₂)) - S| ≤ 4 * Q := by
  rw [abs_le] at h1 h2 h3 h4 h5 h6 ⊢
  have key : ∀ {s t : ℝ}, -Q ≤ s - S ∧ s - S ≤ Q → -Q ≤ t - S ∧ t - S ≤ Q →
      (S - Q) ^ 2 ≤ s * t ∧ s * t ≤ (S + Q) ^ 2 := fun hs ht => by
    constructor <;> rw [sq] <;>
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨a1, a2⟩ := key h1 h2
  obtain ⟨b1, b2⟩ := key h3 h4
  obtain ⟨c1, c2⟩ := key h5 h6
  have hS' : 0 < (S - Q) ^ 2 := pow_pos (by linarith) 2
  have hv : 0 < v₁ * v₂ := by linarith
  have l1 : S - 3 * Q ≤ √(u₁ * u₂ * (u₃ * u₄) / (v₁ * v₂)) := by
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hv).2 ?_)
    calc (S - 3 * Q) ^ 2 * (v₁ * v₂) ≤ (S - 3 * Q) ^ 2 * (S + Q) ^ 2 := by gcongr
      _ = ((S - 3 * Q) * (S + Q)) ^ 2 := by ring
      _ ≤ ((S - Q) ^ 2) ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith) 2
      _ = (S - Q) ^ 2 * (S - Q) ^ 2 := by ring
      _ ≤ _ := mul_le_mul a1 b1 hS'.le (by linarith)
  have l2 : √(u₁ * u₂ * (u₃ * u₄) / (v₁ * v₂)) ≤ S + 4 * Q := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, (div_le_iff₀ hv).2 ?_⟩
    calc u₁ * u₂ * (u₃ * u₄) ≤ (S + Q) ^ 2 * (S + Q) ^ 2 := mul_le_mul a2 b2 (by linarith) (by positivity)
      _ = ((S + Q) ^ 2) ^ 2 := by ring
      _ ≤ ((S + 4 * Q) * (S - Q)) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      _ = (S + 4 * Q) ^ 2 * (S - Q) ^ 2 := by ring
      _ ≤ _ := by gcongr
  constructor <;> linarith

/-- The first links: `|X_S - S x| ≤ 4 Q x`. -/
lemma abs_gridX_sub {b c S : ℕ} {p : ℤ × ℤ} {Q : ℝ} (hQ : (b : ℝ) + c + 2 ≤ Q) (hS : 5 * Q ≤ S)
    (h1 : p.1 ≤ b + c) (h2 : p.2 ≤ p.1) (h3 : -p.2 ≤ p.1) :
    |gridX S b c (p.1, p.2 + S) - S * rayX b c p| ≤ 4 * Q * rayX b c p := by
  have h1' : (p.1 : ℝ) ≤ b + c := by exact_mod_cast h1
  have h2' : (p.2 : ℝ) ≤ p.1 := by exact_mod_cast h2
  have h3' : -(p.2 : ℝ) ≤ p.1 := by exact_mod_cast h3
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hr : 0 ≤ rayX b c p := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have e : gridX S b c (p.1, p.2 + S) = rayX b c p *
      √(((S : ℝ) + 1 - ((p.1 : ℝ) - p.2) / 2) * (S + 1 + ((p.1 : ℝ) + p.2) / 2)) := by
    have e3 : gridF ((S : ℝ) / 2) (((p.1 : ℝ) - ((p.2 + S : ℤ) : ℝ)) / 2 - 1 / 2) *
        gridG ((S : ℝ) / 2) (((p.1 : ℝ) + ((p.2 + S : ℤ) : ℝ)) / 2) =
        (((p.1 : ℝ) / 2) ^ 2 - ((p.2 : ℝ) / 2) ^ 2) *
          (((S : ℝ) + 1 - ((p.1 : ℝ) - p.2) / 2) * (S + 1 + ((p.1 : ℝ) + p.2) / 2)) := by
      unfold gridF gridG; push_cast; ring
    have hy : 0 ≤ ((p.1 : ℝ) / 2) ^ 2 - ((p.2 : ℝ) / 2) ^ 2 := by nlinarith
    unfold gridX rayX
    dsimp only
    rw [e3, Real.sqrt_mul hy, mul_assoc]
  have k := abs_sqrt_two_sub (S := (S : ℝ)) (Q := Q) (u := (S : ℝ) + 1 - ((p.1 : ℝ) - p.2) / 2)
    (v := S + 1 + ((p.1 : ℝ) + p.2) / 2) (by linarith) hS
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [e, show ∀ r t : ℝ, r * t - S * r = r * (t - S) by intros; ring, abs_mul, abs_of_nonneg hr]
  nlinarith

/-- The second links: `|Y_S - S y| ≤ 4 Q y`. -/
lemma abs_gridD_sub {b c a S a₅ : ℕ} {M : ℤ} {p : ℤ × ℤ} {Q : ℝ} (h5 : (a₅ : ℤ) = S - M)
    (hQ : (a : ℝ) + b + c + |(M : ℝ)| + 2 ≤ Q) (hS : 5 * Q ≤ S)
    (h1 : p.1 ≤ b + c) (h2 : p.2 ≤ p.1) (h3 : -p.2 ≤ p.1) (h4 : -(a : ℤ) - M ≤ p.2) (h6 : p.2 ≤ a - M) :
    |gridD S a a₅ (p.1, p.2 + S) - S * rayY a M p| ≤ 4 * Q * rayY a M p := by
  have h1' : (p.1 : ℝ) ≤ b + c := by exact_mod_cast h1
  have h2' : (p.2 : ℝ) ≤ p.1 := by exact_mod_cast h2
  have h3' : -(p.2 : ℝ) ≤ p.1 := by exact_mod_cast h3
  have h4' : -(a : ℝ) - M ≤ p.2 := by exact_mod_cast h4
  have h6' : (p.2 : ℝ) ≤ a - M := by exact_mod_cast h6
  have h5' : (a₅ : ℝ) = S - M := by exact_mod_cast h5
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hM1 := le_abs_self (M : ℝ)
  have hM2 := neg_abs_le (M : ℝ)
  have hM0 := abs_nonneg (M : ℝ)
  have hr : 0 ≤ rayY a M p := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have k := abs_sqrt_six_sub (S := (S : ℝ)) (Q := Q) (u₁ := (S : ℝ) - ((p.1 : ℝ) - p.2) / 2)
    (u₂ := S + 1 + ((p.1 : ℝ) + p.2) / 2) (u₃ := S + (a : ℝ) / 2 + 1 - (M : ℝ) / 2 + (p.2 : ℝ) / 2)
    (u₄ := S + (p.2 : ℝ) / 2 - (M : ℝ) / 2 - (a : ℝ) / 2) (v₁ := S + p.2 - 1) (v₂ := S + p.2 + 1)
    (by linarith) hS
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hy1 : 0 ≤ ((a : ℝ) / 2 + 1 - (M : ℝ) / 2 - (p.2 : ℝ) / 2) * ((a : ℝ) / 2 + (M : ℝ) / 2 + (p.2 : ℝ) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hy2 : 0 ≤ (((p.1 : ℝ) + p.2) / 2) * (((p.1 : ℝ) - p.2) / 2 + 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hy3 : 0 ≤ ((S : ℝ) - ((p.1 : ℝ) - p.2) / 2) * (S + 1 + ((p.1 : ℝ) + p.2) / 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hv1 : 0 < (S : ℝ) + p.2 - 1 := by linarith
  have hv2 : 0 < (S : ℝ) + p.2 + 1 := by linarith
  have e1 : pairLinkSq a a₅ (((p.2 + S : ℤ) : ℝ) / 2) =
      ((a : ℝ) / 2 + 1 - (M : ℝ) / 2 - (p.2 : ℝ) / 2) * ((a : ℝ) / 2 + (M : ℝ) / 2 + (p.2 : ℝ) / 2) *
        ((S + (a : ℝ) / 2 + 1 - (M : ℝ) / 2 + (p.2 : ℝ) / 2) *
          (S + (p.2 : ℝ) / 2 - (M : ℝ) / 2 - (a : ℝ) / 2) / ((S + p.2 - 1) * (S + p.2 + 1))) := by
    unfold pairLinkSq
    rw [h5', ← mul_div_assoc]
    push_cast
    congr 1 <;> ring
  have e2 : gridF ((S : ℝ) / 2) (((p.1 : ℝ) - ((p.2 + S : ℤ) : ℝ)) / 2 + 1 / 2) *
      gridG ((S : ℝ) / 2) (((p.1 : ℝ) + ((p.2 + S : ℤ) : ℝ)) / 2) =
      (((p.1 : ℝ) + p.2) / 2) * (((p.1 : ℝ) - p.2) / 2 + 1) *
        (((S : ℝ) - ((p.1 : ℝ) - p.2) / 2) * (S + 1 + ((p.1 : ℝ) + p.2) / 2)) := by
    unfold gridF gridG; push_cast; ring
  have e : gridD S a a₅ (p.1, p.2 + S) = rayY a M p *
      √(((S : ℝ) - ((p.1 : ℝ) - p.2) / 2) * (S + 1 + ((p.1 : ℝ) + p.2) / 2) *
        ((S + (a : ℝ) / 2 + 1 - (M : ℝ) / 2 + (p.2 : ℝ) / 2) *
          (S + (p.2 : ℝ) / 2 - (M : ℝ) / 2 - (a : ℝ) / 2)) / ((S + p.2 - 1) * (S + p.2 + 1))) := by
    rw [mul_div_assoc, Real.sqrt_mul hy3]
    unfold gridD rayY
    dsimp only
    rw [e1, e2, Real.sqrt_mul hy1, Real.sqrt_mul hy2]
    ring
  rw [e, show ∀ r t : ℝ, r * t - S * r = r * (t - S) by intros; ring, abs_mul, abs_of_nonneg hr]
  nlinarith

end ThreeSpin

/-
The number of eigenvalues from below, from almost orthogonal approximate eigenvectors.
-/
import PairingMeasurements.SpecCount

namespace PairingMeasurements.Spec

open Finset Module

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ} {T : V →ₗ[ℂ] V} {w : OrthonormalBasis (Fin n) ℂ V} {e : Fin n → ℝ}

/-- The combination of vectors. -/
noncomputable def comb {S : ℕ} (u : Fin S → V) : EuclideanSpace ℂ (Fin S) →ₗ[ℂ] V := ∑ s, (EuclideanSpace.proj (𝕜 := ℂ) s : EuclideanSpace ℂ (Fin S) →L[ℂ] ℂ).toLinearMap.smulRight (u s)

lemma comb_apply {S : ℕ} (u : Fin S → V) (a : EuclideanSpace ℂ (Fin S)) : comb u a = ∑ s, a s • u s := by simp [comb, LinearMap.sum_apply]

/-- The off-diagonal rows of the matrix of overlaps. -/
noncomputable def off {S : ℕ} (u : Fin S → V) (s : Fin S) : EuclideanSpace ℂ (Fin S) := WithLp.toLp 2 fun s' => if s' = s then 0 else star (inner ℂ (u s) (u s'))

lemma inner_comb {S : ℕ} {u : Fin S → V} (h1 : ∀ s, ‖u s‖ = 1) (a : EuclideanSpace ℂ (Fin S)) (s : Fin S) : inner ℂ (u s) (comb u a) = a s + inner ℂ (off u s) a := by
  rw [comb_apply, inner_sum, PiLp.inner_apply, ← add_sum_erase _ _ (mem_univ s), ← add_sum_erase (a := s) univ (fun i => inner ℂ ((off u s) i) (a i)) (mem_univ s)]
  have e1 : inner ℂ (u s) (a s • u s) = a s := by rw [inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp
  have e2 : inner ℂ ((off u s) s) (a s) = (0 : ℂ) := by simp [off]
  rw [e1, e2, zero_add]
  congr 1
  refine sum_congr rfl fun s' hs' => ?_
  have : (off u s) s' = star (inner ℂ (u s) (u s')) := by simp [off, ne_of_mem_erase hs']
  rw [this, inner_smul_right, RCLike.inner_apply]; simp

lemma comb_lower {S : ℕ} {u : Fin S → V} (h1 : ∀ s, ‖u s‖ = 1) (a : EuclideanSpace ℂ (Fin S)) : ‖a‖ ^ 2 / 2 - (∑ s, ‖inner ℂ (off u s) a‖ ^ 2) / 2 ≤ ‖comb u a‖ ^ 2 := by
  have e : ‖comb u a‖ ^ 2 = ∑ s, (‖a s‖ ^ 2 + (star (a s) * inner ℂ (off u s) a).re) := by
    have h2 : ((‖comb u a‖ ^ 2 : ℝ) : ℂ) = ∑ s, star (a s) * inner ℂ (u s) (comb u a) := by
      rw [Complex.ofReal_pow]
      refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (comb u a)).symm.trans ?_
      nth_rewrite 1 [comb_apply]
      rw [sum_inner]
      exact sum_congr rfl fun s _ => by rw [inner_smul_left]; rfl
    have h3 := congrArg Complex.re h2
    rw [Complex.ofReal_re, Complex.re_sum] at h3
    rw [h3]
    refine sum_congr rfl fun s _ => ?_
    rw [inner_comb h1, mul_add, Complex.add_re, mul_comm (star (a s)) (a s), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [e, EuclideanSpace.norm_sq_eq, sum_div, sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  have h4 : |(star (a s) * inner ℂ (off u s) a).re| ≤ ‖a s‖ * ‖inner ℂ (off u s) a‖ := (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])
  have h5 := (abs_le.1 h4).1
  nlinarith [sq_nonneg (‖a s‖ - ‖inner ℂ (off u s) a‖)]

/-- **The number of levels from below.** -/
theorem Dia.lower' (h : Dia T w e) {E δ C g : ℝ} (hδ : 0 < δ) {S : ℕ} {u : Fin S → V} {m : Fin S → ℝ} (h1 : ∀ s, ‖u s‖ = 1) (hg : ∀ s s', s ≠ s' → ‖inner ℂ (u s) (u s')‖ ≤ g) (hres : ∀ s, ‖T (u s) - (m s : ℂ) • u s‖ ≤ C) (hgap : ∀ s, m s ≤ E - δ) :
    (S : ℝ) ≤ (univ.filter fun j => e j ≤ E).card + S * (S * g ^ 2) + 2 * (S * (C ^ 2 / δ ^ 2)) := by
  set J := univ.filter fun j => e j ≤ E with hJ
  let Φ : EuclideanSpace ℂ (Fin S) →ₗ[ℂ] (J → ℂ) := (coor w J).comp (comb u)
  let b := stdOrthonormalBasis ℂ Φ.ker
  let b' : Fin (finrank ℂ Φ.ker) → EuclideanSpace ℂ (Fin S) := fun i => (b i : EuclideanSpace ℂ (Fin S))
  have hb' : Orthonormal ℂ b' := ⟨fun i => b.orthonormal.1 i, fun i j hij => b.orthonormal.2 hij⟩
  have hk : ∀ i, ∀ j ∈ J, inner ℂ (w j) (comb u (b' i)) = 0 := fun i j hj => congrFun (show Φ (b i) = 0 from (b i).2) ⟨j, hj⟩
  have d1 := ker_dim Φ
  rw [finrank_fintype_fun_eq_card, Fintype.card_coe, finrank_euclideanSpace_fin] at d1
  let z : Fin n → EuclideanSpace ℂ (Fin S) := fun j => WithLp.toLp 2 fun s => star (inner ℂ (w j) (u s))
  have hz : ∀ j a, inner ℂ (w j) (comb u a) = inner ℂ (z j) a := fun j a => by
    rw [comb_apply, inner_sum, PiLp.inner_apply]
    exact sum_congr rfl fun s _ => by simp [z, inner_smul_right]
  have hzn : ∀ j, ‖z j‖ ^ 2 = ∑ s, ‖inner ℂ (w j) (u s)‖ ^ 2 := fun j => by
    rw [EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun s _ => by simp only [z, norm_star]
  have up : ∑ i, ‖comb u (b' i)‖ ^ 2 ≤ S * (C ^ 2 / δ ^ 2) := by
    have e1 : ∀ i, ‖comb u (b' i)‖ ^ 2 = ∑ j ∈ univ \ J, ‖inner ℂ (z j) (b' i)‖ ^ 2 := fun i => by
      rw [norm_sq w, ← sum_sdiff (subset_univ J), sum_eq_zero (s := J) fun j hj => by rw [hk i j hj]; simp, add_zero]
      exact sum_congr rfl fun j _ => by rw [hz]
    calc ∑ i, ‖comb u (b' i)‖ ^ 2 = ∑ j ∈ univ \ J, ∑ i, ‖inner ℂ (z j) (b' i)‖ ^ 2 := by simp only [e1]; exact sum_comm
      _ ≤ ∑ j ∈ univ \ J, ‖z j‖ ^ 2 := sum_le_sum fun j _ => by
          refine le_trans (sum_le_sum fun i _ => ?_) (hb'.sum_inner_products_le (s := univ) (z j))
          rw [norm_inner_symm]
      _ = ∑ s : Fin S, ∑ j ∈ univ \ J, ‖inner ℂ (w j) (u s)‖ ^ 2 := by simp only [hzn]; exact sum_comm
      _ ≤ ∑ s : Fin S, C ^ 2 / δ ^ 2 := sum_le_sum fun s _ => h.gap (u s) hδ (hres s) fun j hj => by
          have h1 : E < e j := by
            have := (mem_sdiff.1 hj).2
            rw [hJ, mem_filter] at this; push Not at this; exact this (mem_univ j)
          exact le_trans (by linarith [hgap s]) (le_abs_self _)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have lo : ∑ i, ∑ s, ‖inner ℂ (off u s) (b' i)‖ ^ 2 ≤ S * (S * g ^ 2) := by
    rw [sum_comm]
    have : ∀ s : Fin S, ∑ i, ‖inner ℂ (off u s) (b' i)‖ ^ 2 ≤ S * g ^ 2 := fun s => by
      have h2 : ∑ i, ‖inner ℂ (off u s) (b' i)‖ ^ 2 ≤ ‖off u s‖ ^ 2 := by
        refine le_trans (sum_le_sum fun i _ => ?_) (hb'.sum_inner_products_le (s := univ) (off u s))
        rw [norm_inner_symm]
      refine h2.trans ?_
      rw [EuclideanSpace.norm_sq_eq]
      have : ∀ s' ∈ (univ : Finset (Fin S)), ‖(off u s) s'‖ ^ 2 ≤ g ^ 2 := fun s' _ => by
        by_cases hs : s' = s
        · simp [off, hs]; positivity
        · simp only [off, ite_eq_right hs, norm_star]
          exact pow_le_pow_left₀ (norm_nonneg _) (hg s s' (Ne.symm hs)) 2
      refine (sum_le_sum this).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (sum_le_sum fun s _ => this s).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have mid : (finrank ℂ Φ.ker : ℝ) / 2 - (∑ i, ∑ s, ‖inner ℂ (off u s) (b' i)‖ ^ 2) / 2 ≤ ∑ i, ‖comb u (b' i)‖ ^ 2 := by
    have : ∀ i ∈ (univ : Finset (Fin (finrank ℂ Φ.ker))), (1 : ℝ) / 2 - (∑ s, ‖inner ℂ (off u s) (b' i)‖ ^ 2) / 2 ≤ ‖comb u (b' i)‖ ^ 2 := fun i _ => by
      have := comb_lower h1 (b' i)
      rwa [hb'.1 i, one_pow] at this
    refine le_trans (le_of_eq ?_) (sum_le_sum this)
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_div]; ring
  have d4 : (S : ℝ) ≤ finrank ℂ Φ.ker + J.card := by exact_mod_cast d1
  linarith

end PairingMeasurements.Spec

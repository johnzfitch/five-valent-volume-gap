/-
"Six Coefficients of One Level" (`uniform_gap/growth/patterns/waves/six.tex`), Lemma 4.1: sums of polygamma values
determine a finite multiset of positive numbers.
-/
import SixCoefficients.PolygammaSeries
import SixCoefficients.MomentsSign
import Mathlib.MeasureTheory.Measure.OpenPos

namespace SixCoefficients

open ConservedQuantity

/-! ### Exponential sums determine a multiset -/

/-- Two multisets with the same sums `Σ e^{-xt}` for all `t > 0` and the same cardinality are equal. -/
lemma multiset_eq_of_exp_sums {x y : Multiset ℝ} (hc : x.card = y.card)
    (h : ∀ t : ℝ, 0 < t → (x.map fun u => Real.exp (-(u * t))).sum = (y.map fun u => Real.exp (-(u * t))).sum) :
    x = y := by
  classical
  set φ : ℝ → (Multiplicative ℕ →* ℝ) := fun u => powersHom ℝ (Real.exp (-u)) with hφ
  have hval : ∀ u (n : ℕ), φ u (Multiplicative.ofAdd n) = Real.exp (-(u * n)) := fun u n => by
    rw [hφ]
    simp only [powersHom_apply, toAdd_ofAdd]
    rw [← Real.exp_nat_mul]
    ring_nf
  have hinj : Function.Injective φ := fun u v huv => by
    have := congrArg (fun F : Multiplicative ℕ →* ℝ => F (Multiplicative.ofAdd 1)) huv
    simp only [hval, Nat.cast_one, mul_one] at this
    linarith [Real.exp_injective this]
  have hli := (linearIndependent_monoidHom (Multiplicative ℕ) ℝ).comp φ hinj
  rw [linearIndependent_iff'] at hli
  have hsum : ∀ (z : Multiset ℝ) (s : Finset ℝ), z.toFinset ⊆ s → ∀ f : ℝ → ℝ,
      (z.map f).sum = ∑ u ∈ s, (z.count u : ℝ) * f u := fun z s hs f => by
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    refine Finset.sum_subset hs fun u _ hu => ?_
    rw [Multiset.count_eq_zero_of_notMem fun h => hu (Multiset.mem_toFinset.2 h)]
    simp
  have key := hli (x.toFinset ∪ y.toFinset) (fun u => (x.count u : ℝ) - y.count u) (by
    funext m
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective m
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, hval, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib]
    rw [← hsum x _ Finset.subset_union_left fun u => Real.exp (-(u * n)),
      ← hsum y _ Finset.subset_union_right fun u => Real.exp (-(u * n)), sub_eq_zero]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hc]
    · exact h n (by exact_mod_cast hn))
  ext u
  by_cases hu : u ∈ x.toFinset ∪ y.toFinset
  · exact_mod_cast sub_eq_zero.1 (key u hu)
  · rw [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset, not_or] at hu
    rw [Multiset.count_eq_zero_of_notMem hu.1, Multiset.count_eq_zero_of_notMem hu.2]

/-! ### Pairs -/

open Set MeasureTheory

lemma laplaceSum_one (L : List (ℝ × ℝ)) {t : ℝ} (ht : 0 < t) :
    t * laplaceSum L (fun _ => 1) t = (L.map fun p => Real.exp (-(p.1 * t)) - Real.exp (-(p.2 * t))).sum := by
  rw [laplaceSum, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  have hd : ∀ u ∈ uIcc p.1 p.2, HasDerivAt (fun u => -Real.exp (-(u * t)) / t) (1 * Real.exp (-(u * t))) u := by
    intro u _
    have h2 : HasDerivAt (fun u => Real.exp (-(u * t))) (Real.exp (-(u * t)) * -t) u := by
      simpa using ((hasDerivAt_id' u).mul_const t).neg.exp
    refine (h2.neg.div_const t).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  field_simp
  ring

/-- Nondegenerate positive pairs, sorted in both entries, cannot have equal sums of `ψ^(2h)` for all `h` below their
number, unless the exponential sums agree. -/
lemma exp_sums_of_moments {p₀ : ℝ × ℝ} {L : List (ℝ × ℝ)}
    (hs : (p₀ :: L).Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2)) (hne : ∀ p ∈ p₀ :: L, p.1 ≠ p.2)
    (hpos : ∀ p ∈ p₀ :: L, 0 < p.1 ∧ 0 < p.2)
    (hm : ∀ h ≤ L.length, ((p₀ :: L).map fun p => iteratedDeriv (2 * h) psi p.2 - iteratedDeriv (2 * h) psi p.1).sum = 0)
    {t : ℝ} (ht : 0 < t) : ((p₀ :: L).map fun p => Real.exp (-(p.1 * t)) - Real.exp (-(p.2 * t))).sum = 0 := by
  obtain ⟨s, ε, h1, h2, -, h4⟩ := exists_separation L p₀ hs hne
  have hε : ε ≠ 0 := fun h => by simp [h] at h2
  set M := p₀ :: L with hM
  obtain ⟨σ, hσ, h5⟩ := not_alt_laplaceSum M s (fun _ => 1) continuous_const ε hε (by simpa using h4)
  obtain ⟨s', h6, h7, h8⟩ := exists_roots _ _ _ _ h5
  set W : ℝ → ℝ := fun t => (M.map fun p => Real.exp (-(p.1 * t)) - Real.exp (-(p.2 * t))).sum with hW
  have hWc : Continuous W := by
    rw [hW]
    refine continuous_list_sum _ fun p _ => ?_
    fun_prop
  -- the polynomial in `t²`
  set P : Polynomial ℝ := (s'.map fun r => Polynomial.C (r ^ 2) - Polynomial.X).prod with hP
  have hPe : ∀ z, P.eval z = (s'.map fun r => r ^ 2 - z).prod := fun z => by
    rw [hP, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have hPd : P.natDegree ≤ L.length := by
    refine (Polynomial.natDegree_multiset_prod_le _).trans ?_
    rw [Multiset.map_map]
    refine le_trans (Multiset.sum_le_card_nsmul _ 1 fun z hz => ?_) ?_
    · obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hz
      rw [Function.comp_apply, Polynomial.natDegree_sub, Polynomial.natDegree_X_sub_C]
    · simpa using h6.trans h1
  have hsign : ∀ t, 0 < t → 0 ≤ σ * W t * P.eval (t ^ 2) := fun t ht => by
    have e : (s'.map fun r => r ^ 2 - t ^ 2).prod = (s'.map fun r => r - t).prod * (s'.map fun r => r + t).prod := by
      rw [← Multiset.prod_map_mul]
      congr 1
      exact Multiset.map_congr rfl fun r _ => by ring
    have h9 : 0 ≤ (s'.map fun r => r + t).prod := Multiset.prod_nonneg fun z hz => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hz
      linarith [h7 r hr]
    have h10 := mul_nonneg (mul_nonneg ht.le (h8 t ht)) h9
    rw [hPe, e, hW]
    simp only
    rw [← laplaceSum_one M ht]
    linarith
  -- the integrand
  set G : ℝ → ℝ := fun t => ∑ h ∈ Finset.range (L.length + 1), P.coeff h * (M.map fun p => psiKernel (2 * h) p.1 p.2 t).sum
    with hG
  have hGe : ∀ t, G t = P.eval (t ^ 2) * W t / (1 - Real.exp (-t)) := fun t => by
    rw [hG, Polynomial.eval_eq_sum_range' (n := L.length + 1) (by omega), Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hW, mul_div_assoc, mul_assoc]
    congr 1
    simp only [div_eq_mul_inv]
    rw [← List.sum_map_mul_right, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [psiKernel, div_eq_mul_inv, pow_mul]
    ring
  have hlist : ∀ (h : ℕ) (N : List (ℝ × ℝ)), (∀ p ∈ N, 0 < p.1 ∧ 0 < p.2) →
      IntegrableOn (fun t => (N.map fun p => psiKernel (2 * h) p.1 p.2 t).sum) (Ioi 0) ∧
        ∫ t in Ioi 0, (N.map fun p => psiKernel (2 * h) p.1 p.2 t).sum =
          (N.map fun p => iteratedDeriv (2 * h) psi p.2 - iteratedDeriv (2 * h) psi p.1).sum := by
    intro h N
    induction N with
    | nil => intro _; simp
    | cons p N ih =>
      intro hN
      obtain ⟨i1, i2⟩ := ih fun q hq => hN q (List.mem_cons_of_mem _ hq)
      obtain ⟨p1, p2⟩ := hN p (by simp)
      simp only [List.map_cons, List.sum_cons]
      refine ⟨(integrableOn_psiKernel _ p1 p2).add i1, ?_⟩
      rw [integral_add (integrableOn_psiKernel _ p1 p2) i1, i2, integral_psiKernel _ p1 p2, pow_mul]
      simp
  have hGi : IntegrableOn G (Ioi 0) :=
    integrable_finsetSum _ fun h _ => ((hlist h M hpos).1.const_mul _)
  have hG0 : ∫ t in Ioi 0, G t = 0 := by
    rw [hG, integral_finsetSum _ fun h _ => ((hlist h M hpos).1.const_mul _)]
    refine Finset.sum_eq_zero fun h hh => ?_
    rw [integral_const_mul, (hlist h M hpos).2, hm h (by simpa [Nat.lt_succ_iff] using hh), mul_zero]
  have hexp : ∀ t : ℝ, 0 < t → 0 < 1 - Real.exp (-t) := fun t ht =>
    sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hGz : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), σ * G t = 0 := by
    have h11 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t => σ * G t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have := div_nonneg (hsign t ht) (hexp t ht).le
      rw [hGe]
      refine this.trans_eq ?_
      ring
    exact (setIntegral_eq_zero_iff_of_nonneg_ae h11 (hGi.const_mul σ)).1 (by rw [integral_const_mul, hG0, mul_zero])
  have hP0 : P ≠ 0 := by
    rw [hP]
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨r, -, hr⟩ := Multiset.mem_map.1 h0
    have e1 := congrArg (Polynomial.eval (r ^ 2 + 1)) hr
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero] at e1
    linarith
  have hroots : {t : ℝ | 0 < t ∧ P.eval (t ^ 2) = 0}.Countable := by
    refine Set.Finite.countable (Set.Finite.of_finite_image (f := fun t : ℝ => t ^ 2) (P.roots.toFinset.finite_toSet.subset ?_) ?_)
    · rintro _ ⟨t, ht, rfl⟩
      simpa [Polynomial.mem_roots, hP0, Polynomial.IsRoot] using ht.2
    · intro a ha b hb hab
      exact (sq_eq_sq₀ ha.1.le hb.1.le).1 hab
  have hWz : W =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun _ => 0 := by
    filter_upwards [hGz, ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (hroots.ae_notMem volume)] with t h1 h2 h3
    rw [hGe] at h1
    have h4 : P.eval (t ^ 2) ≠ 0 := fun h => h3 ⟨h2, h⟩
    have h5 := (hexp t h2).ne'
    simpa [hσ, h4, h5] using h1
  exact Measure.eqOn_open_of_ae_eq hWz isOpen_Ioi hWc.continuousOn continuousOn_const ht

/-! ### FROZEN statement -/

/-- **Lemma 4.1**: a multiset of `N` positive reals is determined by the sums of `ψ^(2h)` over it, for `0 ≤ h < N`. -/
theorem multiset_eq_of_polygamma_sums {x y : Multiset ℝ} (hxy : x.card = y.card) (hx : ∀ t ∈ x, 0 < t)
    (hy : ∀ t ∈ y, 0 < t)
    (h : ∀ h < x.card, (x.map (iteratedDeriv (2 * h) psi)).sum = (y.map (iteratedDeriv (2 * h) psi)).sum) : x = y := by
  set X := x.sort (· ≤ ·) with hX
  set Y := y.sort (· ≤ ·) with hY
  have hXx : (X : Multiset ℝ) = x := Multiset.sort_eq _ _
  have hYy : (Y : Multiset ℝ) = y := Multiset.sort_eq _ _
  have hlX : X.length = x.card := Multiset.length_sort _
  have hlY : Y.length = x.card := (Multiset.length_sort _).trans hxy.symm
  set Z := X.zip Y with hZ
  have hZ1 : Z.map Prod.fst = X := List.map_fst_zip (by omega)
  have hZ2 : Z.map Prod.snd = Y := List.map_snd_zip (by omega)
  have hZs : Z.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) := by
    have s1 : X.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    have s2 : Y.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    rw [← hZ1, List.pairwise_map] at s1
    rw [← hZ2, List.pairwise_map] at s2
    exact s1.and s2
  have hsub : ∀ f : ℝ → ℝ, (Z.map fun p => f p.1 - f p.2).sum = (x.map f).sum - (y.map f).sum := fun f => by
    rw [← hXx, ← hYy, Multiset.map_coe, Multiset.map_coe, Multiset.sum_coe, Multiset.sum_coe, ← hZ1, ← hZ2,
      List.map_map, List.map_map]
    generalize Z = N
    induction N with
    | nil => simp
    | cons p N ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply] at ih ⊢
      linarith
  have hfil : ∀ f : ℝ → ℝ, ((Z.filter fun p => p.1 ≠ p.2).map fun p => f p.1 - f p.2).sum =
      (x.map f).sum - (y.map f).sum := fun f => by
    rw [← hsub f]
    generalize Z = N
    induction N with
    | nil => simp
    | cons p N ih =>
      by_cases hp : p.1 = p.2
      · simpa [hp] using ih
      · simpa [hp] using ih
  refine multiset_eq_of_exp_sums hxy fun t ht => sub_eq_zero.1 ?_
  rw [← hfil fun u => Real.exp (-(u * t))]
  have hlen : (Z.filter fun p => p.1 ≠ p.2).length ≤ x.card := by
    refine (List.length_filter_le _ _).trans ?_
    rw [hZ, List.length_zip, hlX, hlY, min_self]
  have hmem : ∀ p ∈ Z.filter (fun p => p.1 ≠ p.2), p.1 ≠ p.2 ∧ 0 < p.1 ∧ 0 < p.2 := fun p hp => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
    refine ⟨by simpa using h2, hx _ ?_, hy _ ?_⟩
    · rw [← hXx, Multiset.mem_coe, ← hZ1]; exact List.mem_map_of_mem h1
    · rw [← hYy, Multiset.mem_coe, ← hZ2]; exact List.mem_map_of_mem h1
  have hso := hZs.filter fun p => p.1 ≠ p.2
  revert hfil hlen hmem hso
  generalize (Z.filter fun p => p.1 ≠ p.2) = N
  intro hfil hlen hmem hso
  cases N with
  | nil => simp
  | cons p₀ L =>
    refine exp_sums_of_moments hso (fun p hp => (hmem p hp).1) (fun p hp => (hmem p hp).2) (fun k hk => ?_) ht
    have h1 := hfil (iteratedDeriv (2 * k) psi)
    rw [h k (by simp at hlen; omega), sub_self] at h1
    rw [← neg_eq_zero, ← h1]
    generalize p₀ :: L = N
    induction N with
    | nil => simp
    | cons p N ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      linarith

end SixCoefficients

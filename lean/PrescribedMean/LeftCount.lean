/-
The left end, part 25: the space of the `h ∈ L²(0, ∞)` with `h(s)` in the closure of the range of `H` has the dimension `n`.
-/
import PrescribedMean.LeftKer

namespace PrescribedMean.LeftCount

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri LeftLimit LeftHom LeftNorm LeftSeq LeftExt LeftFred LeftPhi LeftGlue
open LeftFlip LeftGlueOp LeftBack LeftKer
open FreeEnd.LeftEnd (fam)

/-- The functions of `s` in the closure of the range. -/
noncomputable def Nn (m dn : ℕ) : Submodule ℝ (Rad (Ioi 0)) := (rng m dn).comap (LeftMean.jm : Rad (Ioi 0) →ₗ[ℝ] H)

theorem mem_Nn {m dn : ℕ} {h : Rad (Ioi 0)} : h ∈ Nn m dn ↔ LeftMean.jm h ∈ rng m dn := Iff.rfl

variable {m n : ℕ}

theorem lt_lo {p : ℝ × ℝ} (h : p.2 < Real.pi / 2) : Corner.flip p ∉ lo := fun h' => by
  have : Real.pi - p.2 ≤ Real.pi / 2 := h'
  linarith

/-- Data in the kernel whose glued function vanishes are zero. -/
theorem ker_inj (x : Xs m n) (hx : x.snd + kq x = 0) (hh : hq x = 0) (h : ∀ p ∈ closedStrip, gl (p1 x) (p2 x) p = 0) : x = 0 := by
  have h1 : ∀ p ∈ closedStrip, p.2 ≤ Real.pi / 2 → p1 x p = 0 := fun p hp hl => by rw [← h p hp, gl_lo hl]
  have h2 : ∀ p ∈ closedStrip, p.2 < Real.pi / 2 → p2 x p = 0 := fun p hp hl => by
    rw [← h _ (flip_mem hp), gl_hi (lt_lo hl), Corner.flip_flip]
  have h3 : x.snd = 0 := by
    have h4 : (dq_memLp x).toLp _ = 0 := by
      refine Lp.ext ?_
      filter_upwards [(dq_memLp x).coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume.restrict strip), ae_restrict_mem measurableSet_strip] with p a1 a2 a3
      rw [a1, a2, dq]
      by_cases hl : p ∈ lo
      · rw [gd_lo hl, h1 p (strip_subset_closedStrip a3) hl, mul_zero]; rfl
      · rw [gd_hi hl, ← gl_hi (F₁ := p1 x) (F₂ := p2 x) hl, h p (strip_subset_closedStrip a3), mul_zero, neg_zero]; rfl
    rw [kq, h4, hh, map_zero, sub_zero, add_zero] at hx; exact hx
  have h5 : (fun j => x.fst (Sum.inl j)) = (0 : Fin m → ℝ) := phi_zero _ fun p hp hl => by
    have := h1 p hp hl.le; rwa [p1, h3, map_zero] at this
  have h6 : (fun j => x.fst (Sum.inr j)) = (0 : Fin n → ℝ) := phi_zero _ fun p hp hl => by
    have := h2 p hp hl; rwa [p2, h3, map_zero] at this
  have h7 : x.fst = 0 := by
    ext j
    rcases j with j | j
    · exact congrFun h5 j
    · exact congrFun h6 j
  have : x = WithLp.toLp 2 (x.fst, x.snd) := rfl
  rw [this, h7, h3]; rfl

/-- **The dimension.** -/
theorem finrank_Nn (hmn : m ≤ n) : FiniteDimensional ℝ (Nn m (2 * n)) ∧ Module.finrank ℝ (Nn m (2 * n)) = n := by
  have hmn' : Even (2 * n) → 2 * m ≤ 2 * n := fun _ => by omega
  obtain ⟨K, hK, hc⟩ := exists_K m n
  set L : Xs m n →L[ℝ] H := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m ⊕ Fin n)) H ∘L
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m ⊕ Fin n)) H : Xs m n →L[ℝ] EuclideanSpace ℝ (Fin m ⊕ Fin n) × H)) + K with hL
  have hLe : ∀ x, L x = x.snd + kq x := fun x => by rw [← hK]; rfl
  obtain ⟨hf, hd⟩ := count K hc L (fun _ => rfl) (by
    have := dense m n
    rwa [show (fun x : Xs m n => x.snd + kq x) = L from funext fun x => (hLe x).symm] at this)
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hd
  have hk0 : ∀ x : L.ker, (x : Xs m n).snd + kq (x : Xs m n) = 0 := fun x => by rw [← hLe]; exact x.2
  have hN : ∀ x : L.ker, hq (x : Xs m n) ∈ Nn m (2 * n) := fun x => (mem_rng_iff (Or.inl (ev2 n)) hmn').2 ⟨_, to_sol _ (hk0 x)⟩
  have hq0 : hq (0 : Xs m n) = 0 := by
    have := hq_lin (0 : Xs m n) 0 1
    rw [one_smul, one_smul, add_zero] at this
    exact left_eq_add.1 this
  set Ψ : L.ker →ₗ[ℝ] Nn m (2 * n) := ⟨⟨fun x => ⟨hq (x : Xs m n), hN x⟩, fun x y => Subtype.ext (by simpa using hq_lin (x : Xs m n) y 1)⟩,
    fun c x => Subtype.ext (by simpa [hq0] using hq_lin 0 (x : Xs m n) c)⟩ with hΨ
  have hsurj : Function.Surjective Ψ := fun ⟨h, hh⟩ => by
    obtain ⟨P, hP⟩ := (mem_rng_iff (Or.inl (ev2 n)) hmn').1 hh
    obtain ⟨x, h1, h2, -⟩ := of_sol hP
    exact ⟨⟨x, by change L x = 0; rw [hLe]; exact h1⟩, Subtype.ext h2⟩
  -- the kernel
  have hz : ∀ x : LinearMap.ker Ψ, hq ((x : L.ker) : Xs m n) = 0 := fun x => congrArg Subtype.val (show Ψ x = 0 from x.2)
  have hex : ∀ x : LinearMap.ker Ψ, ∃ c : Fin m → ℝ, ∀ p ∈ closedStrip, gl (p1 ((x : L.ker) : Xs m n)) (p2 ((x : L.ker) : Xs m n)) p = ∑ j : Fin m, c j * fam m (2 * n) j p := fun x => by
    have h1 := to_sol _ (hk0 x)
    rw [hz x, map_zero] at h1
    obtain ⟨c, hc⟩ := hom_span hmn' h1 (Lp.coeFn_zero _ _ _)
    exact ⟨fun j => c j, fun p hp => by rw [hc p hp, Finset.sum_range]⟩
  choose c hc using hex
  have huniq : ∀ (a b : Fin m → ℝ), (∀ p ∈ closedStrip, ∑ j : Fin m, a j * fam m (2 * n) j p = ∑ j : Fin m, b j * fam m (2 * n) j p) → a = b := fun a b h => by
    refine sub_eq_zero.1 (fam_indep (dn := 2 * n) (a - b) fun p hp _ => ?_)
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h p hp, sub_self]
  have hglc : ∀ (x y : Xs m n) (r : ℝ), ∀ p ∈ closedStrip, gl (p1 (x + r • y)) (p2 (x + r • y)) p = gl (p1 x) (p2 x) p + r * gl (p1 y) (p2 y) p := fun x y r p hp => by
    by_cases h : p ∈ lo
    · rw [gl_lo h, gl_lo h, gl_lo h, p1_lin x y r hp]
    · rw [gl_hi h, gl_hi h, gl_hi h, p2_lin x y r (flip_mem hp)]
  have hlin : ∀ (x y : LinearMap.ker Ψ) (r : ℝ), c (x + r • y) = c x + r • c y := fun x y r => huniq _ _ fun p hp => by
    rw [← hc _ p hp]
    refine (hglc _ _ r p hp).trans ?_
    rw [hc x p hp, hc y p hp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have hc0 : c 0 = 0 := by
    have := hlin 0 0 1
    rw [one_smul, one_smul, add_zero] at this
    exact left_eq_add.1 this
  set Θ : LinearMap.ker Ψ →ₗ[ℝ] (Fin m → ℝ) := ⟨⟨c, fun x y => by simpa using hlin x y 1⟩, fun r x => by simpa [hc0] using hlin 0 x r⟩
  have hi : Function.Injective Θ := (injective_iff_map_eq_zero _).2 fun x hx => by
    refine Subtype.ext (Subtype.ext (ker_inj _ (hk0 x) (hz x) fun p hp => ?_))
    rw [hc x p hp]
    have : c x = 0 := hx
    simp [this]
  have hs : Function.Surjective Θ := fun a => by
    have h1 := LeftNorm.Sol.sum (Or.inl (ev2 n)) hmn' (sol_zero m (2 * n)) (sq a)
    have h2 : Sol m (2 * n) (fun p => (0 : ℝ × ℝ → ℝ) p + ∑ j ∈ Finset.range m, sq a j * fam m (2 * n) j p) (LeftMean.jm (0 : Rad (Ioi 0))) := by
      refine LeftHom.Sol.congr h1 ?_
      rw [map_zero]; exact (Lp.coeFn_zero _ _ _).symm
    obtain ⟨x, h3, h4, h5⟩ := of_sol h2
    set y : L.ker := ⟨x, by change L x = 0; rw [hLe]; exact h3⟩
    refine ⟨⟨y, show Ψ y = 0 from Subtype.ext h4⟩, huniq _ _ fun p hp => ?_⟩
    refine (hc _ p hp).symm.trans ((h5 p hp).trans ?_)
    rw [Pi.zero_apply, zero_add, sq_sum a fun j => fam m (2 * n) j p]
  have hker : Module.finrank ℝ (LinearMap.ker Ψ) = m := by
    rw [(LinearEquiv.ofBijective Θ ⟨hi, hs⟩).finrank_eq, Module.finrank_fin_fun]
  have hfN : FiniteDimensional ℝ (Nn m (2 * n)) := Module.Finite.of_surjective Ψ hsurj
  refine ⟨hfN, ?_⟩
  have h9 := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hker, hd] at h9
  omega

end PrescribedMean.LeftCount

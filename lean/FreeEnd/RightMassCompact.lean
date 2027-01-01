/-
The mass at the right end, part 3: for `c = 1` a test function with support in `cosh s ≥ 5` is controlled by its image without the potential `V₀`.
The proof is by contradiction. A bounded sequence of multiples of test pairs has a subsequence with convergent first components, by the finite
operators (`sampling` and `compactness`; the density of the test functions is not used). The limit vanishes on every bounded part by `local_bound`.
-/
import FreeEnd.RightMassLocal
import HalfStrip.Sampling
import HalfStrip.Compact
import HalfStrip.FiniteGraph

namespace FreeEnd.RightMass

open HalfStrip HalfStrip.Corner MeasureTheory Set Filter Topology

theorem toLp_norm_sq {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict strip)) : ‖hf.toLp f‖ ^ 2 = ∫ p in strip, f p ^ 2 :=
  HalfStrip.norm_sq_eq _ hf.coeFn_toLp

theorem stripL_sq_le {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsCore closed F) (m n lam c : ℝ) {ε : ℝ}
    (h : ∀ p ∈ strip, |potential m n 0 0 p * F p| ≤ ε * |F p|) :
    ∫ p in strip, stripL m n lam c F p ^ 2 ≤ 2 * (∫ p in strip, lop lam c F p ^ 2) + 2 * ε ^ 2 * ∫ p in strip, F p ^ 2 := by
  have i1 : IntegrableOn (fun p => 2 * lop lam c F p ^ 2) strip := (lop_memLp hF lam c).integrable_sq.const_mul 2
  have i2 : IntegrableOn (fun p => 2 * ε ^ 2 * F p ^ 2) strip := (core_memLp hF).integrable_sq.const_mul _
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  refine setIntegral_mono_on (stripL_memLp hF m n lam c).integrable_sq (i1.add i2) measurableSet_strip fun p hp => ?_
  change _ ≤ 2 * lop lam c F p ^ 2 + 2 * ε ^ 2 * F p ^ 2
  have h1 : (potential m n 0 0 p * F p) ^ 2 ≤ ε ^ 2 * F p ^ 2 := by
    rw [← sq_abs, ← sq_abs (F p), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h p hp) 2
  rw [stripL_eq_lop]
  nlinarith [sq_nonneg (lop lam c F p - potential m n 0 0 p * F p)]

theorem ae_zero_of_boxes {x : ℝ × ℝ → ℝ} (hx : MemLp x 2 (volume.restrict strip)) (h : ∀ k : ℕ, ∫ p in box (k + 1) Real.pi, x p ^ 2 ≤ 0) :
    ∫ p in strip, x p ^ 2 = 0 := by
  have h1 : ∀ k : ℕ, ∀ᵐ p ∂volume.restrict (box (k + 1) Real.pi), x p = 0 := fun k => by
    have hi : IntegrableOn (fun p => x p ^ 2) (box (k + 1) Real.pi) := hx.integrable_sq.mono_measure (restrict_box_le _)
    have h2 := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg (x p)) hi).1 (le_antisymm (h k) (integral_nonneg fun p => sq_nonneg _))
    filter_upwards [h2] with p hp
    exact pow_eq_zero_iff two_ne_zero |>.1 hp
  have h2 : ∀ᵐ p ∂volume.restrict (⋃ k : ℕ, box (k + 1) Real.pi), x p = 0 := (ae_restrict_iUnion_iff _ _).2 h1
  have h3 : strip ⊆ ⋃ k : ℕ, box (k + 1) Real.pi := fun p hp => by
    obtain ⟨k, hk⟩ := exists_nat_ge p.1
    exact mem_iUnion.2 ⟨k, ⟨hp.1, hk.trans (by linarith)⟩, hp.2.1, hp.2.2.le⟩
  have h4 := ae_restrict_of_ae_restrict_of_subset h3 h2
  exact integral_eq_zero_of_ae (h4.mono fun p hp => by simp [hp])

variable {dn : ℕ} {lam : ℤ}

/-- A bounded sequence of multiples of test pairs has a subsequence with convergent first components. -/
theorem test_subseq {m : ℕ} (hpar : (lam - dn) % 2 = 0) {c : ℝ} (hc : 0 < c) {w : ℕ → H × H}
    (hw : ∀ k, w k ∈ testGraph m (dn / 2) lam c (IsCore (Even dn))) (r : ℕ → ℝ) {C : ℝ} (hC : ∀ k, ‖r k • w k‖ ≤ C) :
    ∃ x : H, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun k => (r (ψ k) • w (ψ k)).1) atTop (𝓝 x) := by
  obtain ⟨S, o, h⟩ := exists_grids m dn lam hpar hc
  choose p hp hlim using fun k => sampling hc h (hw k)
  have h1 : ∀ k : ℕ, ∃ N, ∀ j ≥ N, dist (r k • p k j) (r k • w k) < 1 / ((k : ℝ) + 1) := fun k =>
    Metric.tendsto_atTop.1 ((hlim k).const_smul (r k)) _ (by positivity)
  obtain ⟨φ, hφ, hd⟩ := extraction_forall_of_eventually' h1
  have hb : ∀ k, ‖r k • p k (φ k)‖ ≤ C + 1 := fun k => by
    have h2 := norm_le_norm_add_norm_sub' (r k • p k (φ k)) (r k • w k)
    rw [← dist_eq_norm] at h2
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    linarith [hC k, hd k]
  obtain ⟨ψ, hψ, y, -, hy, -⟩ := compactness hc (h.comp hφ) (q := fun k => r k • p k (φ k))
    (fun k => mem_span_finiteGraph.1 (Submodule.smul_mem _ _ (Submodule.subset_span (hp k (φ k))))) ⟨C + 1, hb⟩
  refine ⟨y.1, ψ, hψ, tendsto_of_tendsto_of_dist hy ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
  exact (le_max_left _ _).trans (hd (ψ k)).le

/-- **The estimate for `c = 1`.** -/
theorem core_bound (hpar : (lam - dn) % 2 = 0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ g, IsCore (Even dn) g → (∀ p ∈ strip, Real.cosh p.1 ≤ 5 → g p = 0) →
    ∫ p in strip, g p ^ 2 ≤ K * ∫ p in strip, lop lam 1 g p ^ 2 := by
  by_contra hcon
  -- the number `m` occurs only in `V₀`, so every value serves
  obtain ⟨m, -⟩ : ∃ m : ℕ, m = 0 := ⟨0, rfl⟩
  push Not at hcon
  have hcon' : ∀ k : ℕ, ∃ g, IsCore (Even dn) g ∧ (∀ p ∈ strip, Real.cosh p.1 ≤ 5 → g p = 0) ∧
      ((k : ℝ) + 1) * ∫ p in strip, lop lam 1 g p ^ 2 < ∫ p in strip, g p ^ 2 := fun k => hcon (k + 1) (by positivity)
  choose g hg h5 hlt using hcon'
  set a : ℕ → ℝ := fun k => ∫ p in strip, g k p ^ 2 with ha
  set b : ℕ → ℝ := fun k => ∫ p in strip, lop lam 1 (g k) p ^ 2 with hb
  have hb0 : ∀ k, 0 ≤ b k := fun k => integral_nonneg fun p => sq_nonneg _
  have ha0 : ∀ k, 0 < a k := fun k => (mul_nonneg (by positivity) (hb0 k)).trans_lt (hlt k)
  have hba : ∀ k, b k / a k ≤ 1 / ((k : ℝ) + 1) := fun k => by
    rw [div_le_div_iff₀ (ha0 k) (by positivity)]; linarith [hlt k]
  set M := cV m (dn / 2) with hM
  have hV : ∀ k, ∀ p ∈ strip, |potential m (dn / 2) 0 0 p * g k p| ≤ M * |g k p| := fun k p hp => by
    rcases le_or_gt (Real.cosh p.1) 5 with h | h
    · rw [h5 k p hp h]; simp
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((abs_V0 _ _ (le_of_lt hp.1) (by linarith)).trans (div_le_self (cV_nonneg _ _) (by linarith))) (abs_nonneg _)
  let u : ℕ → H := fun k => (core_memLp (hg k)).toLp (g k)
  let v : ℕ → H := fun k => (stripL_memLp (hg k) m (dn / 2) lam 1).toLp _
  let q : ℕ → H × H := fun k => (√(a k))⁻¹ • (u k, v k)
  have hs : ∀ k, 0 < √(a k) := fun k => Real.sqrt_pos.2 (ha0 k)
  have hq : ∀ k, (u k, v k) ∈ testGraph m (dn / 2) lam 1 (IsCore (Even dn)) := fun k =>
    ⟨g k, hg k, (core_memLp (hg k)).coeFn_toLp, (stripL_memLp (hg k) m (dn / 2) lam 1).coeFn_toLp⟩
  have hq1 : ∀ k, ‖(q k).1‖ = 1 := fun k => by
    have : ‖u k‖ = √(a k) := by rw [← Real.sqrt_sq (norm_nonneg (u k)), toLp_norm_sq]
    change ‖(√(a k))⁻¹ • u k‖ = 1
    rw [norm_smul, this, norm_inv, Real.norm_of_nonneg (hs k).le, inv_mul_cancel₀ (hs k).ne']
  have hq2 : ∀ k, ‖(q k).2‖ ≤ √(2 + 2 * M ^ 2) := fun k => by
    refine Real.le_sqrt_of_sq_le ?_
    change ‖(√(a k))⁻¹ • v k‖ ^ 2 ≤ _
    rw [norm_smul, mul_pow, toLp_norm_sq, norm_inv, Real.norm_of_nonneg (hs k).le, inv_pow, Real.sq_sqrt (ha0 k).le, inv_mul_le_iff₀ (ha0 k)]
    refine (stripL_sq_le (hg k) m (dn / 2) lam 1 (hV k)).trans ?_
    change 2 * b k + 2 * M ^ 2 * a k ≤ _
    have h1 : b k ≤ a k := by nlinarith [hlt k, hb0 k, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hb0 k)]
    linarith
  obtain ⟨x, ψ, hψ, hx⟩ := test_subseq hpar one_pos hq (fun k => (√(a k))⁻¹) (C := max 1 √(2 + 2 * M ^ 2)) fun k =>
    max_le_max (hq1 k).le (hq2 k)
  change Tendsto (fun k => (q (ψ k)).1) atTop (𝓝 x) at hx
  have hx1 : ‖x‖ = 1 := tendsto_nhds_unique hx.norm (by simp only [hq1]; exact tendsto_const_nhds)
  have hbox : ∀ k : ℕ, ∫ p in box (k + 1) Real.pi, x p ^ 2 ≤ 0 := fun k => by
    obtain ⟨C, hC, hloc⟩ := local_bound lam 1 (S := (k : ℝ) + 1) (by positivity)
    have hr := restrict_box_le ((k : ℝ) + 1)
    have h1 : ∀ n, ∫ p in box (k + 1) Real.pi, x p ^ 2 ≤ 2 * ‖x - (q (ψ n)).1‖ ^ 2 + 2 * (C * (1 / ((ψ n : ℝ) + 1))) := fun n => by
      set j := ψ n
      set y := (q j).1 with hy
      have hyg : y =ᵐ[volume.restrict strip] fun p => (√(a j))⁻¹ * g j p := by
        have e1 : y = (√(a j))⁻¹ • u j := rfl
        rw [e1]
        filter_upwards [Lp.coeFn_smul (√(a j))⁻¹ (u j), (core_memLp (hg j)).coeFn_toLp] with p h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      have i0 : IntegrableOn (fun p => x p ^ 2) (box (k + 1) Real.pi) := (Lp.memLp x).integrable_sq.mono_measure hr
      have i1s : IntegrableOn (fun p => (x - y) p ^ 2) strip := (Lp.memLp (x - y)).integrable_sq
      have i1 : IntegrableOn (fun p => 2 * (x - y) p ^ 2) (box (k + 1) Real.pi) := (Integrable.mono_measure i1s hr).const_mul 2
      have i2 : IntegrableOn (fun p => 2 * (a j)⁻¹ * g j p ^ 2) (box (k + 1) Real.pi) :=
        ((core_memLp (hg j)).integrable_sq.mono_measure hr).const_mul _
      have e2 : ∫ p in box (k + 1) Real.pi, x p ^ 2 ≤
          ∫ p in box (k + 1) Real.pi, (2 * (x - y) p ^ 2 + 2 * (a j)⁻¹ * g j p ^ 2) := by
        refine integral_mono_ae i0 (i1.add i2) (ae_mono hr ?_)
        filter_upwards [hyg, Lp.coeFn_sub x y] with p h1 h2
        have h3 : (a j)⁻¹ * g j p ^ 2 = y p ^ 2 := by
          rw [h1, mul_pow, inv_pow, Real.sq_sqrt (ha0 j).le]
        change x p ^ 2 ≤ 2 * (x - y) p ^ 2 + 2 * (a j)⁻¹ * g j p ^ 2
        rw [mul_assoc 2, h3, h2, Pi.sub_apply]
        nlinarith [sq_nonneg (x p - 2 * y p)]
      rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at e2
      have e3 : ∫ p in box (k + 1) Real.pi, (x - y) p ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [HalfStrip.norm_sq_eq (x - y) (EventuallyEq.refl _ _)]
        exact integral_mono_measure hr (.of_forall fun p => sq_nonneg _) i1s
      have e4 := hloc (g j) (core_two (hg j)) (hg j).2.2.2.1 (hg j).2.2.2.2.1 (lop_memLp (hg j) lam 1).integrable_sq
      have e5 : (a j)⁻¹ * ∫ p in box (k + 1) Real.pi, g j p ^ 2 ≤ C * (1 / ((j : ℝ) + 1)) := by
        calc _ ≤ (a j)⁻¹ * (C * b j) := mul_le_mul_of_nonneg_left e4 (inv_nonneg.2 (ha0 j).le)
          _ = C * (b j / a j) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hba j) hC
      rw [mul_assoc 2 (a j)⁻¹] at e2
      linarith
    have l1 : Tendsto (fun n => ‖x - (q (ψ n)).1‖) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := x)).sub hx
      rw [sub_self] at this
      simpa using this.norm
    have l2 : Tendsto (fun n => 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
    have l3 := ((l1.pow 2).const_mul 2).add ((l2.const_mul C).const_mul 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at l3
    exact ge_of_tendsto' l3 h1
  have h0 := ae_zero_of_boxes (Lp.memLp x) hbox
  rw [← HalfStrip.norm_sq_eq x (EventuallyEq.refl _ _), hx1] at h0
  norm_num at h0

end FreeEnd.RightMass

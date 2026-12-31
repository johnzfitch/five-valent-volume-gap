/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 5: the upper half of the transition. The remainder of
the reference array converges to a feasible array on the disk; exact finite null vectors correct it to an array
close to the minimiser, and do not meet the spread part.
-/
import LowerDegrees.LimitSpread
import LowerDegrees.LimitLift

namespace LowerDegrees

open Finset Filter Topology ThreeSpin

/-- Correction of a feasible array by a finite null vector. -/
theorem limit_correct {m b a r L : ℕ} {x : ℕ → ℕ → ℝ} (hx : LayerFeasible b m a r L x) {k : ℕ × ℕ → ℝ}
    {F : Finset (ℕ × ℕ)} (hk : ∀ p ∉ F, k p = 0) (hF : ∀ p ∈ F, p.1 + 2 * p.2 ≤ r ∧ p.2 < L)
    (h : ∀ y : ℤ, ∑ p ∈ F, k p * (orthoOP (nodes b) (rayW b m) p.1 y *
      orthoOP (nodes a) (rayZ a) (r - p.1 - 2 * p.2) y / √(omega m p.1)) = 0) :
    LayerFeasible b m a r L (fun i l => x i l + k (i, l) / √(omega m i)) := by
  intro y hy
  rw [hx y hy]
  have e := limit_region r L (fun i l => √((b : ℝ) + 1) * (k (i, l) * (orthoOP (nodes b) (rayW b m) i y *
      orthoOP (nodes a) (rayZ a) (r - i - 2 * l) y / √(omega m i))))
  have e2 := hasSum_sum_of_ne_finset_zero (s := F) (f := fun p : ℕ × ℕ => if p.1 + 2 * p.2 ≤ r ∧ p.2 < L then
      √((b : ℝ) + 1) * (k (p.1, p.2) * (orthoOP (nodes b) (rayW b m) p.1 y *
      orthoOP (nodes a) (rayZ a) (r - p.1 - 2 * p.2) y / √(omega m p.1))) else 0) (L := .unconditional _) fun p hp => by
        simp [hk p hp]
  have e3 := e.unique e2
  rw [sum_congr rfl fun p hp => ite_eq_left (hF p hp), ← mul_sum, h y, mul_zero] at e3
  rw [← add_zero (∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1),
    √((b : ℝ) + 1) * x i l * orthoOP (nodes b) (rayW b m) i y * orthoOP (nodes a) (rayZ a) (r - i - 2 * l) y), ← e3,
    ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- The limit of the remainder of the reference array. -/
theorem limit_reference {m : ℕ} (hm : 1 ≤ m) {b a r L : ℕ → ℕ} (h : LimitSeq m b a r) (hL : ∀ n, 1 ≤ L n)
    (hL' : Tendsto L atTop atTop) {C : ℝ}
    (hC : ∀ n p, |limitWt m (r n) (L n) (fsx (b n) m (a n) (r n) (L n)) p - limitU (b n) m (a n) (r n) (L n) p| ≤
      C * limitg (p.1 + p.2)) {d : ℕ × ℕ → ℝ}
    (hd : ∀ p, Tendsto (fun n => limitWt m (r n) (L n) (fsx (b n) m (a n) (r n) (L n)) p -
      limitU (b n) m (a n) (r n) (L n) p) atTop (𝓝 (d p))) : DiskFeasible m fun i l => d (i, l) := by
  obtain ⟨C₁, h1, H1⟩ := limitU_size hm
  have S := limitg_two C
  have sq : ∀ n p, (limitWt m (r n) (L n) (fsx (b n) m (a n) (r n) (L n)) p - limitU (b n) m (a n) (r n) (L n) p) ^ 2 ≤
      (C * limitg (p.1 + p.2)) ^ 2 := fun n p => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC n p) 2
  have S1 := fun n => Summable.of_nonneg_of_le (fun p => sq_nonneg _) (sq n) S
  refine limit_weak hm h S1 (fun n => (S1 n).tsum_le_tsum (sq n) S) hd fun s h0 h1' => ?_
  have t1 := limit_test_lim hm h hL (fun n => fsx_feasible (h.hab n) (h.hpar n) (h.hr n) (hL n)) h0 h1'
  have t2 := limit_test_zero hm h hL' (u := fun n => limitU (b n) m (a n) (r n) (L n)) h1
    (Eventually.of_forall fun n p => (H1 (b n) (a n) (r n) (L n) (h.hab n) (h.hr n) (hL n) p).trans (by
      have := limitg_anti (by omega : p.1 ≤ p.1 + p.2)
      have l0 : (0 : ℝ) ≤ L n := Nat.cast_nonneg _
      change _ ≤ C₁ / L n * (√(omega m p.1) * limitg p.1)
      gcongr)) h0 h1'
  have t := t1.sub t2
  rw [sub_zero] at t
  refine t.congr fun n => ?_
  have s1 := (limitWt_test hm b a r n (L n) s (fsx (b n) m (a n) (r n) (L n))).summable
  have s2 : Summable fun p => limitU (b n) m (a n) (r n) (L n) p * limitTest m b a r n s p :=
    (hasSum_sum_of_ne_finset_zero (s := range (r n + 1) ×ˢ range (r n + 1)) (L := .unconditional _) fun p hp => by
      unfold limitTest
      rw [ite_eq_right fun h => hp (mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 (by omega)⟩), mul_zero]).summable
  rw [← s1.tsum_sub s2]
  exact tsum_congr fun p => by ring

/-- A finite combination of null vectors close to `f - d`. -/
theorem limit_near {m : ℕ} (hm : 1 ≤ m) {d : ℕ × ℕ → ℝ} (hd : Summable fun p => d p ^ 2)
    (hd' : DiskFeasible m fun i l => d (i, l)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K ∈ Submodule.span ℝ (Set.range (limitN m)), ∑' p, (d p + K p) ^ 2 ≤ diskMin m + δ := by
  obtain ⟨f, ⟨hf, hfs⟩, -⟩ := disk_minimiser' hm
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = Disk.toHil (fun p : ℕ × ℕ => f p.1 p.2) hfs.summable := ⟨_, rfl⟩
  have nf : ‖φ‖ ^ 2 = diskMin m := by rw [hφ]; exact Disk.norm_toHil hfs
  obtain ⟨D, hD⟩ : ∃ D, D = Disk.toHil d hd := ⟨_, rfl⟩
  have ker : LimitKer m fun p => (φ - D) p := by
    intro n
    have := (hf n).sub (hd' n)
    rw [sub_self] at this
    convert this using 2 with i
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hφ, hD, ← mul_sub]; rfl
  have mem := limit_dense hm ker
  have mem' : φ - D ∈ closure (Submodule.span ℝ (Set.range (limitN m)) : Set Disk.Hil) := by
    rw [← Submodule.topologicalClosure_coe]; exact mem
  obtain ⟨η, hη⟩ : ∃ η, η = min 1 (δ / (2 * ‖φ‖ + 1)) := ⟨_, rfl⟩
  have q0 : 0 < 2 * ‖φ‖ + 1 := by positivity
  have η0 : 0 < η := by rw [hη]; exact lt_min one_pos (div_pos hδ q0)
  have η1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
  have η2 : η * (2 * ‖φ‖ + 1) ≤ δ := by rw [← le_div_iff₀ q0, hη]; exact min_le_right _ _
  obtain ⟨K, hK, dist⟩ := Metric.mem_closure_iff.1 mem' η η0
  refine ⟨K, hK, ?_⟩
  have e : ∑' p, (d p + K p) ^ 2 = ‖D + K‖ ^ 2 := by
    rw [← (Disk.hil_norm (D + K)).tsum_eq]
    exact tsum_congr fun p => by rw [hD]; rfl
  rw [e, ← nf]
  have n1 : ‖D + K‖ ≤ ‖φ‖ + η := by
    have : D + K = φ - (φ - D - K) := by abel
    rw [this]
    rw [dist_eq_norm] at dist
    exact (norm_sub_le _ _).trans (by linarith)
  have := pow_le_pow_left₀ (norm_nonneg _) n1 2
  nlinarith [norm_nonneg φ]

/-- **The upper half of the transition.** -/
theorem limit_limsup {m : ℕ} (hm : 1 ≤ m) {b a r L : ℕ → ℕ} (h : LimitSeq m b a r) (hL : ∀ n, 1 ≤ L n)
    (hL' : Tendsto L atTop atTop) (hN : ∀ n, 4 ≤ layerScale (b n) m (a n) (r n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, layerMin (b n) m (a n) (r n) (L n) ≤
      diskMin m + (m : ℝ) ^ 2 / (2 * L n) * Real.log (1 + layerScale (b n) m (a n) (r n)) + δ := by
  obtain ⟨C, hC0, HC⟩ := limit_remainder hm
  obtain ⟨E, hE, HE⟩ := limitU_energy hm
  obtain ⟨M, hM, HM⟩ := limit_mixed hm
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ × ℕ → ℝ, W = fun n p => limitWt m (r n) (L n) (fsx (b n) m (a n) (r n) (L n)) p -
      limitU (b n) m (a n) (r n) (L n) p := ⟨_, rfl⟩
  have wb : ∀ n p, |W n p| ≤ C * limitg (p.1 + p.2) := fun n p => by
    rw [hW]; exact HC (b n) (a n) (r n) (L n) (h.hab n) (h.hr n) (hL n) (hN n) p
  have S := limitg_two C
  have sq : ∀ n p, W n p ^ 2 ≤ (C * limitg (p.1 + p.2)) ^ 2 := fun n p => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (wb n p) 2
  have W1 := fun n => Summable.of_nonneg_of_le (fun p => sq_nonneg _) (sq n) S
  have W2 := fun n => (W1 n).tsum_le_tsum (sq n) S
  obtain ⟨d, φ, hφ, hd⟩ := limit_subseq W1 W2
  have h' := h.comp hφ
  have L2 : Tendsto (fun n => L (φ n)) atTop atTop := hL'.comp hφ.tendsto_atTop
  have fd : DiskFeasible m fun i l => d (i, l) :=
    limit_reference hm h' (L := fun n => L (φ n)) (fun n => hL _) L2 (C := C)
      (fun n p => by have := wb (φ n) p; rw [hW] at this; exact this)
      (fun p => by have := hd p; rw [hW] at this; exact this)
  have sd := (limit_bounded_limit (fun n => W1 (φ n)) (fun n => W2 (φ n)) hd).1
  obtain ⟨K, hK, near⟩ := limit_near hm sd fd (by positivity : 0 < δ / 8)
  obtain ⟨k, F, k0, kl, ke⟩ := limit_lift hm h' hK
  -- the corrected remainder converges in norm
  have kb : ∀ᶠ n in atTop, ∀ p ∈ F, |k n p| ≤ |K p| + 1 := by
    rw [eventually_all_finset]
    intro p _
    exact (kl p).abs.eventually_le_const (by linarith)
  have SF : Summable fun p : ℕ × ℕ => if p ∈ F then (|K p| + 1) ^ 2 else 0 :=
    (hasSum_sum_of_ne_finset_zero (s := F) (L := .unconditional _) fun p hp => ite_eq_right hp).summable
  have dom : ∀ᶠ n in atTop, ∀ p, (W (φ n) p + k n p) ^ 2 ≤
      2 * (C * limitg (p.1 + p.2)) ^ 2 + 2 * (if p ∈ F then (|K p| + 1) ^ 2 else 0) := by
    filter_upwards [kb] with n kb p
    have a1 := sq (φ n) p
    have a2 : k n p ^ 2 ≤ if p ∈ F then (|K p| + 1) ^ 2 else 0 := by
      split_ifs with hp
      · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (kb p hp) 2
      · rw [k0 n p hp]; norm_num
    linarith [sq_nonneg (W (φ n) p - k n p)]
  have SB := (S.mul_left 2).add (SF.mul_left 2)
  have lim : Tendsto (fun n => ∑' p, (W (φ n) p + k n p) ^ 2) atTop (𝓝 (∑' p, (d p + K p) ^ 2)) :=
    tendsto_tsum_of_dominated_convergence SB (fun p => ((hd p).add (kl p)).pow 2) (by
      filter_upwards [dom] with n hn p
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hn p)
  have cl : Tendsto (fun n => (L (φ n) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp L2
  have v1 : Tendsto (fun n => E / (L (φ n) : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop cl
  have v2 : Tendsto (fun n => M / √(L (φ n) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp cl)
  obtain ⟨T, hT⟩ : ∃ T, ∀ p ∈ F, p.1 + 2 * p.2 ≤ T := ⟨F.sup fun p => p.1 + 2 * p.2, fun p hp =>
    le_sup (f := fun p : ℕ × ℕ => p.1 + 2 * p.2) hp⟩
  obtain ⟨n, n1, n2, n3, n4, n5, n6, n7⟩ := (ke.and ((lim.eventually_le_const
    (by linarith : ∑' p, (d p + K p) ^ 2 < diskMin m + δ / 4)).and ((v1.eventually_le_const (by positivity : 0 < δ / 4)).and
    ((v2.eventually_le_const (by positivity : 0 < δ / 8)).and (dom.and ((h'.r_lim.eventually_ge_atTop T).and
      (L2.eventually_ge_atTop (T + 1)))))))).exists
  refine ⟨φ n, ?_⟩
  have reg : ∀ p ∈ F, p.1 + 2 * p.2 ≤ r (φ n) ∧ p.2 < L (φ n) := fun p hp => by
    have := hT p hp
    exact ⟨this.trans n6, by omega⟩
  have fx := fsx_feasible (m := m) (h.hab (φ n)) (h.hpar (φ n)) (h.hr (φ n)) (hL (φ n))
  have fX := limit_correct fx (k0 n) reg n1
  refine (first_min_le fX).trans ?_
  obtain ⟨U, hU⟩ : ∃ U, U = limitU (b (φ n)) m (a (φ n)) (r (φ n)) (L (φ n)) := ⟨_, rfl⟩
  have Uk : ∀ p, U p * k n p = 0 := by
    intro p
    by_cases hp : p ∈ F
    · have := hT p hp
      have : U p = 0 := by rw [hU]; exact ite_eq_right fun h => by have := h.2.2.2.2; omega
      rw [this, zero_mul]
    · rw [k0 n p hp, mul_zero]
  obtain ⟨U1, U2⟩ := HE (b (φ n)) (a (φ n)) (r (φ n)) (L (φ n)) (h.hab _) (h.hr _) (hL _)
  have U3 := HM (b (φ n)) (a (φ n)) (r (φ n)) (L (φ n)) (h.hab _) (h.hr _) (hL _) (hN _)
  rw [← hU] at U1 U2 U3
  have U4 : |∑' p, U p * W (φ n) p| ≤ M / √(L (φ n) : ℝ) := by rw [hW]; simp only [← hU]; exact U3
  have S3 : Summable fun p => (W (φ n) p + k n p) ^ 2 := Summable.of_nonneg_of_le (fun p => sq_nonneg _) n5 SB
  have S4 : Summable fun p => U p * W (φ n) p := Disk.summable_mul_of_sq U1 (W1 (φ n))
  have tot := (U1.hasSum.add (S4.hasSum.mul_left 2)).add S3.hasSum
  have cst : layerCost m (r (φ n)) (L (φ n)) (fun i l => fsx (b (φ n)) m (a (φ n)) (r (φ n)) (L (φ n)) i l +
      k n (i, l) / √(omega m i)) = ∑' p, U p ^ 2 + 2 * ∑' p, U p * W (φ n) p + ∑' p, (W (φ n) p + k n p) ^ 2 := by
    refine (limitWt_sq hm _ _ _).unique (tot.congr_fun fun p => ?_)
    have e : limitWt m (r (φ n)) (L (φ n)) (fun i l => fsx (b (φ n)) m (a (φ n)) (r (φ n)) (L (φ n)) i l +
        k n (i, l) / √(omega m i)) p = U p + W (φ n) p + k n p := by
      have w := (Real.sqrt_pos.2 (Disk.omega_pos hm p.1)).ne'
      rw [hW, hU]
      simp only [limitWt]
      split_ifs with hp
      · field_simp; ring
      · rw [k0 n p fun hh => hp (reg p hh)]; ring
    rw [e]
    linear_combination 2 * Uk p
  rw [cst]
  have := (abs_le.1 U4).2
  linarith

end LowerDegrees

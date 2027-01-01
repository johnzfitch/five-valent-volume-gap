/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: a double series of shifted waves with small coefficients is a small operator into the square
summable sequences.
-/
import LevelCrossing.ThirdEnd

namespace LevelCrossing.ThirdSyn

open Set Filter Topology MeasureTheory ThirdBasis ThirdEnd

/-- The cosine or the sine with any frequency. -/
noncomputable def trg (l : Bool) (x t : ℝ) : ℝ := if l then Real.cos (x * t) else Real.sin (x * t)

theorem trg_cont (l : Bool) (x : ℝ) : Continuous (trg l x) := by unfold trg; split_ifs <;> fun_prop

theorem trg_le (l : Bool) (x t : ℝ) : |trg l x t| ≤ 1 := by
  unfold trg; split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

theorem trg_neg (l : Bool) (x t : ℝ) : trg l (-x) t = (if l then 1 else -1) * trg l x t := by
  unfold trg; cases l <;> simp

theorem int_trg {g : ℝ → ℝ} (hg : MemLp g 2 nu) (l : Bool) (x : ℝ) : Integrable (fun t => trg l x t * g t) nu :=
  have h : MemLp (trg l x) 2 nu := MemLp.of_bound (trg_cont l x).aestronglyMeasurable 1 (.of_forall fun t => trg_le l x t)
  h.integrable_mul hg

/-- Bessel's inequality for the original frequencies, over any finite set. -/
theorem bessel (l : Bool) {g : ℝ → ℝ} (hg : MemLp g 2 nu) (T : Finset ℕ) : ∑ j ∈ T, (∫ t, trg l (fr j) t * g t ∂nu) ^ 2 ≤ Real.pi / 2 * ∫ t, g t ^ 2 ∂nu := by
  have h := parseval l hg
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (sum_le_hasSum T (fun j _ => sq_nonneg _) h)
  congr 1
  exact integral_congr_ae (.of_forall fun t => mul_comm _ _)

/-- **Bessel's inequality for shifted frequencies.** -/
theorem shift_bessel (l : Bool) {g : ℝ → ℝ} (hg : MemLp g 2 nu) (s : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (∫ t, trg l (fr j + s) t * g t ∂nu) ^ 2 ≤ Real.pi * ∫ t, g t ^ 2 ∂nu := by
  classical
  have h1 : ∀ T : Finset ℕ, ∀ i : ℕ → ℕ, Set.InjOn i T → (∀ j ∈ T, (∫ t, trg l (fr j + s) t * g t ∂nu) ^ 2 = (∫ t, trg l (fr (i j)) t * g t ∂nu) ^ 2) →
      ∑ j ∈ T, (∫ t, trg l (fr j + s) t * g t ∂nu) ^ 2 ≤ Real.pi / 2 * ∫ t, g t ^ 2 ∂nu := fun T i hi he => by
    rw [Finset.sum_congr rfl he, ← Finset.sum_image (f := fun k => (∫ t, trg l (fr k) t * g t ∂nu) ^ 2) hi]
    exact bessel l hg _
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j : ℕ => 0 ≤ (j : ℤ) + s)]
  have a1 := h1 ((Finset.range n).filter fun j : ℕ => 0 ≤ (j : ℤ) + s) (fun j => ((j : ℤ) + s).toNat)
    (fun a ha b hb hab => by
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      simp only at hab; omega)
    fun j hj => by
      have hj' := (Finset.mem_filter.1 hj).2
      have e : fr ((j : ℤ) + s).toNat = fr j + s := by
        have h2 : ((((j : ℤ) + s).toNat : ℤ) : ℝ) = ((j : ℤ) + s : ℤ) := by rw [Int.toNat_of_nonneg hj']
        push_cast at h2
        unfold fr; rw [h2]; ring
      rw [e]
  have a2 := h1 ((Finset.range n).filter fun j : ℕ => ¬0 ≤ (j : ℤ) + s) (fun j => (-((j : ℤ) + s) - 1).toNat)
    (fun a ha b hb hab => by
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := (Finset.mem_filter.1 hb).2
      simp only at hab; omega)
    fun j hj => by
      have hj' := (Finset.mem_filter.1 hj).2
      have e : fr j + s = -fr (-((j : ℤ) + s) - 1).toNat := by
        have h2 : (((-((j : ℤ) + s) - 1).toNat : ℤ) : ℝ) = (-((j : ℤ) + s) - 1 : ℤ) := by rw [Int.toNat_of_nonneg (by omega)]
        push_cast at h2
        unfold fr; rw [h2]; ring
      rw [e]
      simp only [trg_neg, mul_assoc]
      rw [integral_const_mul, mul_pow]
      cases l <;> simp
  linarith

/-- The sum of the double geometric series without its first term. -/
theorem geom {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 0.09) :
    HasSum (fun p : ℕ × ℕ => if p = (0, 0) then 0 else X ^ (p.1 + p.2)) (1 / (1 - X) ^ 2 - 1) := by
  have hX : ‖X‖ < 1 := by rw [Real.norm_of_nonneg h0]; linarith
  have g := hasSum_geometric_of_norm_lt_one hX
  have g2 := g.mul g (g.summable.mul_of_nonneg g.summable (fun n => pow_nonneg h0 n) fun n => pow_nonneg h0 n)
  have g3 := g2.sub (hasSum_ite_eq ((0, 0) : ℕ × ℕ) (1 : ℝ))
  convert g3 using 1
  · funext p
    by_cases h : p = (0, 0)
    · subst h; simp
    · simp [h, pow_add]
  · rw [one_div, _root_.sq, mul_inv]

/-- **The operator of a double series.** -/
theorem syn_of_series (l : Bool) {C : ℕ → ℕ × ℕ → ℝ} {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 0.09) (hC0 : ∀ j, C j (0, 0) = 0)
    (hC : ∀ j p, p ≠ (0, 0) → |C j p| ≤ 1 / 4 * X ^ (p.1 + p.2)) {e : ℕ → ℝ → ℝ}
    (he : ∀ j, ∀ t ∈ Ioo 0 Real.pi, HasSum (fun p : ℕ × ℕ => C j p * trg l (fr j + ((p.2 : ℤ) - p.1 : ℤ)) t) (e j t)) : Syn e (1 / 10) := by
  intro g hg n
  set G := ∫ t, g t ^ 2 ∂nu with hG
  have hG0 : 0 ≤ G := integral_nonneg fun t => sq_nonneg _
  have hpi := Real.pi_pos
  set w : ℕ × ℕ → ℝ := fun p => if p = (0, 0) then 0 else X ^ (p.1 + p.2) with hw
  have hw0 : ∀ p, 0 ≤ w p := fun p => by simp only [hw]; split_ifs; exacts [le_rfl, pow_nonneg h0 _]
  have hCw : ∀ j p, |C j p| ≤ 1 / 4 * w p := fun j p => by
    by_cases h : p = (0, 0)
    · rw [h, hC0]; simp [hw]
    · simp only [hw, h, if_false]; exact hC j p h
  have gm := geom h0 h1
  let v : ℕ × ℕ → EuclideanSpace ℝ (Fin n) := fun p => WithLp.toLp 2 fun j => C j p * ∫ t, trg l (fr j + ((p.2 : ℤ) - p.1 : ℤ)) t * g t ∂nu
  have ig : Integrable g nu := hg.integrable (by norm_num)
  have hterm : ∀ j : ℕ, HasSum (fun p : ℕ × ℕ => C j p * ∫ t, trg l (fr j + ((p.2 : ℤ) - p.1 : ℤ)) t * g t ∂nu) (∫ t, e j t * g t ∂nu) := fun j => by
    have i1 : ∀ p : ℕ × ℕ, Integrable (fun t => C j p * (trg l (fr j + ((p.2 : ℤ) - p.1 : ℤ)) t * g t)) nu := fun p => (int_trg hg l _).const_mul _
    have h2 : Summable fun p : ℕ × ℕ => ∫ t, ‖C j p * (trg l (fr j + ((p.2 : ℤ) - p.1 : ℤ)) t * g t)‖ ∂nu := by
      refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun t => norm_nonneg _) (fun p => ?_) (gm.summable.mul_left (1 / 4 * ∫ t, |g t| ∂nu))
      have h3 : ∫ t, ‖C j p * (trg l (fr j + ((p.2 : ℤ) - p.1 : ℤ)) t * g t)‖ ∂nu ≤ ∫ t, 1 / 4 * w p * |g t| ∂nu := by
        refine integral_mono (i1 p).norm (ig.abs.const_mul _) fun t => ?_
        simp only [norm_mul, Real.norm_eq_abs]
        refine mul_le_mul (hCw j p) (mul_le_of_le_one_left (abs_nonneg _) (trg_le l _ t)) (by positivity) (mul_nonneg (by norm_num) (hw0 p))
      rw [integral_const_mul] at h3
      exact h3.trans (le_of_eq (by ring))
    have h4 := hasSum_integral_of_summable_integral_norm i1 h2
    have h5 : ∫ t, ∑' p : ℕ × ℕ, C j p * (trg l (fr j + ((p.2 : ℤ) - p.1 : ℤ)) t * g t) ∂nu = ∫ t, e j t * g t ∂nu := by
      refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
      have := ((he j t ht).mul_right (g t)).tsum_eq
      simp only at this ⊢
      rw [← this]; exact tsum_congr fun p => by ring
    rw [h5] at h4
    exact h4.congr_fun fun p => (integral_const_mul _ _).symm
  have hv : ∀ p, ‖v p‖ ≤ 1 / 4 * √(Real.pi * G) * w p := fun p => by
    refine abs_le_of_sq_le_sq' ?_ (by have := hw0 p; positivity) |>.2
    rw [EuclideanSpace.norm_sq_eq]
    have h2 := shift_bessel l hg ((p.2 : ℤ) - p.1) n
    calc ∑ i, ‖v p i‖ ^ 2 = ∑ j ∈ Finset.range n, C j p ^ 2 * (∫ t, trg l (fr j + ((p.2 : ℤ) - p.1 : ℤ)) t * g t ∂nu) ^ 2 := by
          rw [Finset.sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          show ‖C i p * ∫ t, trg l (fr i + ((p.2 : ℤ) - p.1 : ℤ)) t * g t ∂nu‖ ^ 2 = _
          rw [Real.norm_eq_abs, sq_abs, mul_pow]
      _ ≤ ∑ j ∈ Finset.range n, (1 / 4 * w p) ^ 2 * (∫ t, trg l (fr j + ((p.2 : ℤ) - p.1 : ℤ)) t * g t ∂nu) ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hCw j p)).1 (abs_le.1 (hCw j p)).2) (sq_nonneg _)
      _ ≤ (1 / 4 * w p) ^ 2 * (Real.pi * G) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hvs : HasSum v (WithLp.toLp 2 fun j : Fin n => ∫ t, e j t * g t ∂nu) := by
    have h2 : HasSum (fun p => (fun j : Fin n => C j p * ∫ t, trg l (fr j + ((p.2 : ℤ) - p.1 : ℤ)) t * g t ∂nu)) (fun j : Fin n => ∫ t, e j t * g t ∂nu) :=
      Pi.hasSum.2 fun j => hterm j
    exact h2.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toAddMonoidHom (PiLp.continuous_toLp 2 _)
  have hn : ‖(WithLp.toLp 2 fun j : Fin n => ∫ t, e j t * g t ∂nu : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 4 * √(Real.pi * G) * (1 / (1 - X) ^ 2 - 1) := by
    rw [← hvs.tsum_eq]
    exact tsum_of_norm_bounded (gm.mul_left _) hv
  have hX : 1 / (1 - X) ^ 2 - 1 ≤ 0.21 := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by have : 0 < 1 - X := by linarith
                                           positivity)]
    nlinarith
  have h3 := hn.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  rw [EuclideanSpace.norm_sq_eq] at h4
  have h5 : ∑ i : Fin n, ‖(WithLp.toLp 2 fun j : Fin n => ∫ t, e j t * g t ∂nu : EuclideanSpace ℝ (Fin n)) i‖ ^ 2 = ∑ j ∈ Finset.range n, (∫ t, e j t * g t ∂nu) ^ 2 := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ‖∫ t, e i t * g t ∂nu‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
  rw [h5] at h4
  refine h4.trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [Real.pi_lt_d2]

end LevelCrossing.ThirdSyn

/-
The transform, part 22: `H F = 0` implies `F = 0`. This is the argument of parts 11 and 12 for one fixed vector.
-/
import WaveTransform.TransformClose

namespace WaveTransform.Mover

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves ZeroWaves.Wall Omega Vec Test
open scoped ContDiff

variable {E : End} {n d K l M w T : ℝ} {S : Finset ℕ} {α : ℕ → ℝ → ℝ} {F : Cyl E.rad}

/-- A vector is almost orthogonal to far test vectors. -/
theorem weak_far (z : Cyl E.rad) {η : ℝ → ℝ} (h : Tst E η n d) {b : ℝ → ℝ} (hb : Continuous b) :
    Tendsto (fun s => inner ℝ z (vec E.rad (fun y => η (y - s)) b)) atTop (𝓝 0) := by
  choose y hy using fun m : ℝ => exists_part m z
  have t : Tendsto (fun m => ‖y m‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℝ => ∫ p in cyl E.rad, (Ioi m ×ˢ univ).indicator (fun p => z p ^ 2) p) atTop (𝓝 (∫ p in cyl E.rad, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun p => z p ^ 2) ?_ ?_ (Lp.memLp z).integrable_sq (.of_forall fun p => ?_)
      · exact .of_forall fun m => ((Lp.aestronglyMeasurable z).pow 2).indicator (measurableSet_Ioi.prod MeasurableSet.univ)
      · refine .of_forall fun m => .of_forall fun p => ?_
        by_cases hp : p ∈ Ioi m ×ˢ (univ : Set ℝ)
        · rw [indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        · rw [indicator_of_notMem hp, norm_zero]; exact sq_nonneg _
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop p.1] with m hm
        rw [indicator_of_notMem fun hp => absurd hp.1 (not_lt.2 hm)]
    rw [integral_zero] at h1
    have h2 := h1.sqrt
    rw [Real.sqrt_zero] at h2
    refine h2.congr fun m => ?_
    rw [← Real.sqrt_sq (norm_nonneg (y m)), norm_sq]
    congr 1
    refine integral_congr_ae ((hy m).mono fun p e => ?_)
    simp only [e]
    by_cases hp : p ∈ Ioi m ×ˢ (univ : Set ℝ)
    · simp only [indicator_of_mem hp]
    · simp only [indicator_of_notMem hp]; norm_num
  set C := √((∫ y, η y * η y) * ∫ t in (0 : ℝ)..Real.pi, b t * b t)
  have hC : ∀ s ≥ 0, ‖vec E.rad (fun y => η (y - s)) b‖ = C := fun s hs => by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_vec (shift h hs) (shift h hs) hb hb, integral_sub_right_eq_self (fun y => η y * η y) s]
  have t2 : Tendsto (fun s : ℝ => ‖y (n + s)‖ * C) atTop (𝓝 0) := by
    simpa using (t.comp (tendsto_atTop_add_const_left atTop n tendsto_id)).mul_const C
  refine squeeze_zero_norm' ?_ t2
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [← inner_ind (hy (n + s)) (vec_off (shift h hs) le_rfl hb), ← hC s hs]
  exact norm_inner_le_norm _ _

/-- The bound of part 11 for a fixed vector. -/
theorem stat_bound (hF : (F, (0 : Cyl E.rad)) ∈ E.graph) (hf : ∀ R ∈ S, E.Freq R) (h : ∀ R ∈ S, Tst E (α R) n d) (hK : 0 ≤ K) (hl : 0 < l) (hM : 0 ≤ M)
    (hz : Mass n M (WithLp.toLp 2 (F, 0) : P2 E)) (hV : ∀ s ≥ 0, ∀ᵐ p ∂volume.restrict (cyl E.rad), n + s < p.1 → |E.pot p| ≤ K * Real.exp (-(l * s)) ∨ F p = 0) :
    |inner ℝ F (SF E S α)| ≤ K / l * (M * √(Real.pi * Q S α)) := by
  set B := M * √(Real.pi * Q S α)
  have hB : 0 ≤ B := by positivity
  have z0 : (0 : Cyl E.rad) =ᵐ[volume.restrict (cyl E.rad)] fun _ => (0 : ℝ) := Lp.coeFn_zero _ _ _
  have hsk : Sk E.graph (WithLp.toLp 2 (F, 0) : P2 E) 0 := ⟨by simpa using hF, fun x _ => by simp⟩
  set φ : ℝ → ℝ := fun s => ∑ R ∈ S, inner ℝ F (vec E.rad (fun y => α R (y - R * s)) (sn R))
  set φ' : ℝ → ℝ := fun s => ∑ R ∈ S, -∫ p in cyl E.rad, F p * (E.pot p * (mv α s R p.1 * cs R p.2))
  have e0 : φ 0 = inner ℝ F (SF E S α) := by simp only [φ, mul_zero, sub_zero, SF, inner_sum]
  have hd : ∀ s ≥ 0, HasDerivAt φ (φ' s) s := fun s hs => HasDerivAt.fun_sum fun R hR => by
    have h1 := deriv_vec E.rad (h R hR).smooth (zero_Icc (h R hR)) (sn_cont R) R s
    have h2 := (hasDerivAt_const s F).inner ℝ h1
    refine h2.congr_deriv ?_
    have h3 := skew_cs (shift (h R hR) (a := R * s) (by positivity)) (hf R hR).2 hsk
    have h4 : deriv (fun y => α R (y - R * s)) = fun y => deriv (α R) (y - R * s) := funext fun y => deriv_comp_sub_const ..
    rw [h4] at h3
    change inner ℝ (0 : Cyl E.rad) _ = R * inner ℝ F _ - ∫ p in cyl E.rad, F p * _ at h3
    rw [inner_zero_left] at h3
    rw [inner_zero_left, add_zero, inner_smul_right]
    simp only [mv]
    linarith
  have hb : ∀ s ≥ 0, |φ' s| ≤ K * Real.exp (-(l * s)) * B := fun s hs => by
    have := pot_bound (E := E) (S := S) (α := mv α s) (s := s) (c := fun R => n + R * s) (d' := fun R => d + R * s) hM (W := K * Real.exp (-(l * s))) (by positivity) (ε := 1) (by norm_num)
      hz hf (fun R hR => shift (h R hR) (by positivity)) (fun R hR => ?_) hs ?_
    · rw [Q_mv] at this
      refine le_trans (le_of_eq ?_) this
      congr 1
      refine Finset.sum_congr rfl fun R _ => ?_
      have : ∫ p in cyl E.rad, (0 : Cyl E.rad) p * (E.pot p * (mv α s R p.1 * sn R p.2)) = 0 := by
        rw [integral_eq_zero_of_ae (z0.mono fun p hp => by simp only [hp, zero_mul]; rfl)]
      change _ = 1 * (∫ p in cyl E.rad, (0 : Cyl E.rad) p * (E.pot p * (mv α s R p.1 * sn R p.2))) - _
      rw [this, mul_zero, zero_sub]; rfl
    · have : (1 : ℝ) ≤ R := by exact_mod_cast (hf R hR).1
      have := mul_le_mul_of_nonneg_right this hs
      linarith
    · filter_upwards [hV s hs, z0] with p h1 h2 h3
      exact (h1 h3).imp id fun h => ⟨h, h2⟩
  have hB' : ∀ s, HasDerivAt (fun s => K / l * B * (1 - Real.exp (-(l * s)))) (K * Real.exp (-(l * s)) * B) s := fun s => by
    have := (((hasDerivAt_id s).const_mul l).neg.exp.const_sub 1).const_mul (K / l * B)
    refine this.congr_deriv ?_
    simp only [id, mul_one, Pi.neg_apply]; field_simp
  have key : ∀ τ ≥ 0, |φ τ - φ 0| ≤ K / l * B := fun τ hτ => by
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun s => φ s - φ 0) (f' := φ') (a := 0) (b := τ)
      (fun s hs => ((hd s hs.1).sub_const _).continuousAt.continuousWithinAt) (fun s hs => ((hd s hs.1).sub_const _).hasDerivWithinAt) (by simp) hB' (fun s hs => hb s hs.1) ⟨hτ, le_rfl⟩
    refine this.trans ?_
    have h1 : 0 < Real.exp (-(l * τ)) := Real.exp_pos _
    have h2 : 0 ≤ K / l * B := by positivity
    nlinarith
  have ht : Tendsto φ atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := S)]
    refine tendsto_finsetSum _ fun R hR => ?_
    have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 (hf R hR).1
    exact (weak_far F (h R hR) (sn_cont R)).comp (tendsto_id.const_mul_atTop hR0)
  rw [← e0]
  have h9 : Tendsto (fun τ => |φ τ - φ 0|) atTop (𝓝 |φ 0|) := by simpa using (ht.sub_const (φ 0)).abs
  exact le_of_tendsto h9 (by filter_upwards [eventually_ge_atTop 0] with τ hτ using key τ hτ)

/-- One improvement. -/
theorem stat_half (hF : (F, (0 : Cyl E.rad)) ∈ E.graph) (hn : n ∈ E.rad) (hK : 0 ≤ K) (hl : 0 < l) (hM : 0 ≤ M) (hc : 2 * (K / l) ≤ 1 / 2)
    (hz : Mass n M (WithLp.toLp 2 (F, 0) : P2 E)) (hV : ∀ s ≥ 0, ∀ᵐ p ∂volume.restrict (cyl E.rad), n + s < p.1 → |E.pot p| ≤ K * Real.exp (-(l * s)) ∨ F p = 0) :
    Mass n (M / 2) (WithLp.toLp 2 (F, 0) : P2 E) := by
  obtain ⟨y, y1, y2⟩ := exists_ind n (WithLp.toLp 2 (F, 0) : P2 E)
  rw [mass_iff y1 y2 (by positivity)]
  refine (dual hn y1 y2 (C := 2 * (K / l) * M) (by positivity) fun v ⟨d, S, a, b, e, hv⟩ => ?_).trans (by nlinarith)
  rw [inner_pair, hv.fst]
  change inner ℝ F (SF E S a) + inner ℝ (0 : Cyl E.rad) v.snd ≤ _
  rw [inner_zero_left, add_zero]
  refine (le_abs_self _).trans ((stat_bound hF hv.freq (fun R _ => hv.fa.tst R) hK hl hM hz hV).trans ?_)
  rw [show 2 * (K / l) * M * ‖v‖ = K / l * (M * (2 * ‖v‖)) by ring]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) hM) (by positivity)
  rw [mul_pow, rep_norm hv]
  nlinarith [sq_nonneg ‖vec E.rad e (cs 0)‖, mul_nonneg Real.pi_pos.le (Q_nonneg S b), mul_nonneg Real.pi_pos.le (Q_nonneg S a)]

theorem stat_zero (hF : (F, (0 : Cyl E.rad)) ∈ E.graph) (hn : n ∈ E.rad) (hK : 0 ≤ K) (hl : 0 < l) (hc : 2 * (K / l) ≤ 1 / 2)
    (hV : ∀ s ≥ 0, ∀ᵐ p ∂volume.restrict (cyl E.rad), n + s < p.1 → |E.pot p| ≤ K * Real.exp (-(l * s)) ∨ F p = 0) : ∀ᵐ p ∂volume.restrict (cyl E.rad), n < p.1 → F p = 0 := by
  obtain ⟨y, y1, y2⟩ := exists_ind n (WithLp.toLp 2 (F, 0) : P2 E)
  have h : ∀ j : ℕ, Mass n (‖y‖ / 2 ^ j) (WithLp.toLp 2 (F, 0) : P2 E) := by
    intro j
    induction j with
    | zero => rw [mass_iff y1 y2 (by positivity), pow_zero, div_one]
    | succ j ih =>
      have := stat_half hF hn hK hl (by positivity) hc ih hV
      rwa [div_div, ← pow_succ] at this
  have hy : ‖y‖ ≤ 0 := ge_of_tendsto' (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) fun j => (mass_iff y1 y2 (by positivity)).1 (h j)
  rw [norm_le_zero_iff.1 hy] at y1
  filter_upwards [y1, Lp.coeFn_zero ℝ 2 (volume.restrict (cyl E.rad))] with p e1 e3 hp
  have hp' : p ∈ Ioi n ×ˢ (univ : Set ℝ) := ⟨hp, trivial⟩
  rw [indicator_of_mem hp'] at e1
  exact e1.symm.trans e3

theorem stat_all (hF : (F, (0 : Cyl E.rad)) ∈ E.graph) (hn : n ∈ E.rad) : ∀ᵐ p ∂volume.restrict (cyl E.rad), n < p.1 → F p = 0 := by
  obtain ⟨C, hC, hV⟩ := Uniq.pot_decay hn
  set w := C * Real.exp (-n) with hw
  have hw0 : 0 ≤ w := by positivity
  have hwV : ∀ m ≥ n, ∀ p ∈ cyl E.rad, m < p.1 → |E.pot p| ≤ w := fun m hm p _ hp => (hV p.1 (by linarith) p.2).trans (by rw [hw]; gcongr; linarith)
  obtain ⟨n₀, h0, h0'⟩ : ∃ n₀ ≥ n, 2 * (C * Real.exp (-n₀) / 1) ≤ 1 / 2 := by
    have : Tendsto (fun x : ℝ => 2 * (C * Real.exp (-x) / 1)) atTop (𝓝 (2 * (C * 0 / 1))) := (((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).div_const 1).const_mul 2)
    simp only [mul_zero, zero_div] at this
    obtain ⟨x, h1, h2⟩ := ((this.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop n)).exists
    exact ⟨x, h2, h1⟩
  have z0 := stat_zero hF (Fun.rad_up hn h0) (K := C * Real.exp (-n₀)) (by positivity) one_pos h0' fun s hs => .of_forall fun p hp => .inl
    ((hV p.1 (by linarith) p.2).trans (by rw [mul_assoc, ← Real.exp_add]; gcongr; linarith))
  set δ := 1 / (4 * (w * Real.exp 1 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have step : ∀ m m', n ≤ m' → m ≤ m' + δ → (∀ᵐ p ∂volume.restrict (cyl E.rad), m < p.1 → F p = 0) → ∀ᵐ p ∂volume.restrict (cyl E.rad), m' < p.1 → F p = 0 := by
    intro m m' h1 h2 hz
    refine stat_zero hF (Fun.rad_up hn h1) (K := w * Real.exp 1) (l := 1 / δ) (by positivity) (by positivity) ?_ fun s hs => ?_
    · rw [div_div_eq_mul_div, div_one, hδ, show 2 * (w * Real.exp 1 * (1 / (4 * (w * Real.exp 1 + 1)))) = 1 / 2 * (w * Real.exp 1 / (w * Real.exp 1 + 1)) by field_simp; ring]
      have : w * Real.exp 1 / (w * Real.exp 1 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith
    · filter_upwards [hz, ae_restrict_mem (CutW.meas E)] with p h3 h4 h5
      by_cases h6 : m < p.1
      · exact .inr (h3 h6)
      · refine .inl ((hwV m' h1 p h4 (by linarith)).trans ?_)
        have h7 : 1 / δ * s ≤ 1 := by
          rw [one_div, inv_mul_le_iff₀ hδ0]; linarith
        rw [mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right hw0 (Real.one_le_exp (by linarith))
  have hj : ∀ j : ℕ, ∀ᵐ p ∂volume.restrict (cyl E.rad), max n (n₀ - j * δ) < p.1 → F p = 0 := by
    intro j
    induction j with
    | zero => simpa [max_eq_right h0] using z0
    | succ j ih =>
      refine step _ _ (le_max_left _ _) (max_le (by linarith [le_max_left n (n₀ - ((j + 1 : ℕ) : ℝ) * δ)]) ?_) ih
      have := le_max_right n (n₀ - ((j + 1 : ℕ) : ℝ) * δ)
      push_cast at this ⊢
      linarith
  obtain ⟨j, hj'⟩ := exists_nat_ge ((n₀ - n) / δ)
  have := hj j
  rwa [max_eq_left (by rw [div_le_iff₀ hδ0] at hj'; linarith)] at this

/-- **`H` is injective.** -/
theorem inj (hF : (F, (0 : Cyl E.rad)) ∈ E.graph) : F = 0 := by
  have : ∀ q : ℚ, ∀ᵐ p ∂volume.restrict (cyl E.rad), (q : ℝ) ∈ E.rad → (q : ℝ) < p.1 → F p = 0 := fun q => by
    by_cases hq : (q : ℝ) ∈ E.rad
    · filter_upwards [stat_all hF hq] with p hp _ using hp
    · exact .of_forall fun p h => absurd h hq
  refine Lp.ext ?_
  filter_upwards [ae_all_iff.2 this, ae_restrict_mem (CutW.meas E), Lp.coeFn_zero ℝ 2 (volume.restrict (cyl E.rad))] with p h1 h2 h3
  obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 (Fun.rad_open E) p.1 h2.1
  obtain ⟨q, h4, h5⟩ := exists_rat_btwn (show p.1 - e < p.1 by linarith)
  rw [h3, h1 q (hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)) h5]; rfl

end WaveTransform.Mover

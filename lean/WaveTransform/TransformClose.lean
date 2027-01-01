/-
The transform, part 12: an orbit of a chain vanishes, first for large `y`, then step by step everywhere. So a subspace that is invariant under `Ω` and almost orthogonal to the far movers
is zero.
-/
import WaveTransform.TransformStep

namespace WaveTransform.Mover

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves ZeroWaves.Wall Omega Vec Test
open scoped ContDiff

variable {E : End} {n K l M w T g D : ℝ} {N : Submodule ℝ (P2 E)} {u : ℤ → P2 E} {k : ℤ}

theorem exists_ind (n : ℝ) (z : P2 E) : ∃ y : P2 E, y.fst =ᵐ[volume.restrict (cyl E.rad)] (Ioi n ×ˢ univ).indicator z.fst ∧
    y.snd =ᵐ[volume.restrict (cyl E.rad)] (Ioi n ×ˢ univ).indicator z.snd := by
  obtain ⟨a, ha⟩ := exists_part n z.fst
  obtain ⟨b, hb⟩ := exists_part n z.snd
  exact ⟨WithLp.toLp 2 (a, b), ha, hb⟩

theorem mass_iff {z y : P2 E} (h1 : y.fst =ᵐ[volume.restrict (cyl E.rad)] (Ioi n ×ˢ univ).indicator z.fst)
    (h2 : y.snd =ᵐ[volume.restrict (cyl E.rad)] (Ioi n ×ˢ univ).indicator z.snd) (hM : 0 ≤ M) : Mass n M z ↔ ‖y‖ ≤ M := by
  have : ∫ p in cyl E.rad, (Ioi n ×ˢ univ).indicator (fun p => z.fst p ^ 2 + z.snd p ^ 2) p = ‖y‖ ^ 2 := by
    rw [norm_pair, norm_sq, norm_sq, ← integral_add (Lp.memLp y.fst).integrable_sq (Lp.memLp y.snd).integrable_sq]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with p e1 e2
    rw [e1, e2]
    by_cases h : p ∈ Ioi n ×ˢ (univ : Set ℝ)
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h]; norm_num
  unfold Mass
  rw [this, sq_le_sq₀ (norm_nonneg _) hM]

/-- **One improvement**: all bounds beyond `n` can be halved. -/
theorem half (H : Chain E.graph N D g u) (hN : IsClosed (N : Set (P2 E))) (hfar : Far N) (hn : n ∈ E.rad) (hK : 0 ≤ K) (hl : 0 < l) (hw : 0 ≤ w)
    (hwV : ∀ p ∈ cyl E.rad, n < p.1 → |E.pot p| ≤ w) (hc : 2 * (K / l) * (1 + w * g) ≤ 1 / 2) (hT : 0 ≤ T) (hV : Small n K l u)
    (hz : ∀ k s, Mass n (T * g ^ k.natAbs) (orb u k s)) (k : ℤ) (s : ℝ) : Mass n (T / 2 * g ^ k.natAbs) (orb u k s) := by
  have hg := H.b1
  have hg0 : 0 ≤ g := by linarith
  have hM : ∀ k : ℤ, 0 ≤ T * g ^ k.natAbs := fun k => by positivity
  set c := 2 * (K / l) with hcd
  have hc0 : 0 ≤ c := by positivity
  -- the first components have no mean
  have h1 : ∀ k s (y : Cyl E.rad), y =ᵐ[volume.restrict (cyl E.rad)] (Ioi n ×ˢ univ).indicator (orb u k s).fst → ‖y‖ ≤ c * (T * g ^ k.natAbs) := by
    intro k s y hy
    have h0 : (0 : Cyl E.rad) =ᵐ[volume.restrict (cyl E.rad)] (Ioi n ×ˢ univ).indicator (0 : Cyl E.rad) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (cyl E.rad))] with p e
      by_cases h : p ∈ Ioi n ×ˢ (univ : Set ℝ)
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h, e]; rfl
    have := dual hn (z := WithLp.toLp 2 ((orb u k s).fst, 0)) (y := WithLp.toLp 2 (y, 0)) hy h0 (mul_nonneg hc0 (hM k)) fun v ⟨d, S, a, b, e, hv⟩ => by
      have b1 := pair_bound H hN hfar hv.freq hv.fa (full_zero hn hv.fe.lt S) hK hl (hM k) (hz k) hV s
      rw [(sums_zero S).2, inner_zero_right, add_zero] at b1
      rw [inner_pair, hv.fst]
      change inner ℝ (orb u k s).fst (SF E S a) + inner ℝ (0 : Cyl E.rad) v.snd ≤ _
      rw [inner_zero_left, add_zero]
      refine (le_abs_self _).trans (b1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩) (mul_nonneg hc0 (hM k))))
      rw [rep_norm hv]
      have z0 : Q S 0 = 0 := Finset.sum_eq_zero fun R _ => by simp
      have := Q_nonneg S b
      have := Real.pi_pos
      rw [z0]
      nlinarith [sq_nonneg ‖vec E.rad e (cs 0)‖, mul_nonneg Real.pi_pos.le (Q_nonneg S b)]
    refine le_trans (le_of_eq ?_) this
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_pair]
    simp
  -- the means
  have h2 : ∀ k s d e, Tst E e n d → E.Integral → |inner ℝ (orb u k s).snd (vec E.rad e (cs 0))| ≤ w * (c * (T * g ^ (k - 1).natAbs)) * ‖vec E.rad e (cs 0)‖ := by
    intro k s d e he hI
    have sk := H.orb_sk (Close.graph_closed E) (k - 1) s
    rw [sub_add_cancel] at sk
    have e1 := skew_cs he (R := 0) (by simp [hI]) sk
    rw [Nat.cast_zero, zero_mul, zero_sub] at e1
    obtain ⟨y, hy⟩ := exists_part n (orb u (k - 1) s).fst
    have hyn := h1 _ _ _ hy
    have hv := vec_ae E.rad he.smooth.continuous (zero_Icc he) (cs_cont 0)
    have mm : ∀ x : Cyl E.rad, MemLp (fun p => |x p|) 2 (volume.restrict (cyl E.rad)) := fun x => (Lp.memLp x).abs
    have hY : Integrable (fun p => |y p| * |vec E.rad e (cs 0) p|) (volume.restrict (cyl E.rad)) := (mm _).integrable_mul (mm _)
    rw [e1, abs_neg, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hY.const_mul w) ?_).trans ?_
    · filter_upwards [hy, hv, ae_restrict_mem (CutW.meas E)] with p e2 e3 hp
      by_cases h : n < p.1
      · rw [e2, e3, indicator_of_mem (show p ∈ Ioi n ×ˢ (univ : Set ℝ) from ⟨h, trivial⟩), norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_left_comm]
        gcongr
        exact hwV p hp h
      · rw [he.zero _ fun h' => h h'.1]; simp; positivity
    · rw [integral_const_mul, mul_assoc]
      gcongr
      refine (hoelder (mm _) (mm _) (fun _ => abs_nonneg _) fun _ => abs_nonneg _).trans ?_
      simp only [sq_abs]
      rw [← norm_sq, ← norm_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      gcongr
  obtain ⟨y, y1, y2⟩ := exists_ind n (orb u k s)
  rw [mass_iff y1 y2 (by positivity)]
  refine dual hn y1 y2 (by positivity) fun v ⟨d, S, a, b, e, hv⟩ => ?_
  have b1 := pair_bound H hN hfar hv.freq hv.fa hv.fb hK hl (hM k) (hz k) hV s
  have b2 : |inner ℝ (orb u k s).snd (vec E.rad e (cs 0))| ≤ w * (c * (T * g ^ (k - 1).natAbs)) * ‖vec E.rad e (cs 0)‖ := by
    by_cases hI : E.Integral
    · exact h2 k s d e hv.fe hI
    · rw [hv.e0 hI, vec_zero _ _ (cs_cont 0), inner_zero_right, norm_zero, mul_zero, abs_zero]
  have r := rep_norm hv
  have q := Q_nonneg S a
  have q' := Q_nonneg S b
  have r1 : √(Real.pi / 2 * (Q S a + Q S b)) ≤ ‖v‖ := Real.sqrt_le_iff.2 ⟨norm_nonneg _, by rw [r]; nlinarith [sq_nonneg ‖vec E.rad e (cs 0)‖]⟩
  have r2 : ‖vec E.rad e (cs 0)‖ ≤ ‖v‖ := abs_le_of_sq_le_sq' (by rw [r]; nlinarith [mul_nonneg Real.pi_pos.le (add_nonneg q q')]) (norm_nonneg _) |>.2
  have r3 : T * g ^ (k - 1).natAbs ≤ g * (T * g ^ k.natAbs) := by
    calc _ ≤ T * g ^ (k.natAbs + 1) := by gcongr; omega
      _ = _ := by ring
  rw [inner_pair, hv.fst, hv.snd, inner_add_right, ← add_assoc]
  calc _ ≤ c * (T * g ^ k.natAbs) * ‖v‖ + w * (c * (g * (T * g ^ k.natAbs))) * ‖v‖ := by
        refine add_le_add ((le_abs_self _).trans (b1.trans ?_)) ((le_abs_self _).trans (b2.trans ?_)) <;> gcongr
    _ = c * (1 + w * g) * (T * g ^ k.natAbs * ‖v‖) := by ring
    _ ≤ 1 / 2 * (T * g ^ k.natAbs * ‖v‖) := by gcongr
    _ = _ := by ring

theorem all_zero (H : Chain E.graph N D g u) (hN : IsClosed (N : Set (P2 E))) (hfar : Far N) (hn : n ∈ E.rad) (hK : 0 ≤ K) (hl : 0 < l) (hw : 0 ≤ w)
    (hwV : ∀ p ∈ cyl E.rad, n < p.1 → |E.pot p| ≤ w) (hc : 2 * (K / l) * (1 + w * g) ≤ 1 / 2) (hV : Small n K l u) (k : ℤ) (s : ℝ) :
    ∀ᵐ p ∂volume.restrict (cyl E.rad), n < p.1 → (orb u k s).fst p = 0 ∧ (orb u k s).snd p = 0 := by
  have hg : 0 ≤ g := by linarith [H.b1]
  have hD := H.D0
  have hp : ∀ j : ℕ, 0 ≤ D / 2 ^ j := fun j => by positivity
  have h : ∀ j : ℕ, ∀ k s, Mass n (D / 2 ^ j * g ^ k.natAbs) (orb u k s) := by
    intro j
    induction j with
    | zero =>
      intro k s
      obtain ⟨y, y1, y2⟩ := exists_ind n (orb u k s)
      rw [mass_iff y1 y2 (by positivity), pow_zero, div_one]
      refine le_trans ?_ (H.orb_norm (Close.graph_closed E) k s)
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [norm_pair, norm_pair, norm_sq, norm_sq, norm_sq, norm_sq]
      have hh : ∀ (y z : Cyl E.rad), y =ᵐ[volume.restrict (cyl E.rad)] (Ioi n ×ˢ univ).indicator z → ∫ p in cyl E.rad, y p ^ 2 ≤ ∫ p in cyl E.rad, z p ^ 2 := fun y z h => by
        refine integral_mono_ae (Lp.memLp y).integrable_sq (Lp.memLp z).integrable_sq ?_
        filter_upwards [h] with p e
        rw [e]
        by_cases h' : p ∈ Ioi n ×ˢ (univ : Set ℝ)
        · rw [indicator_of_mem h']
        · rw [indicator_of_notMem h', zero_pow two_ne_zero]; exact sq_nonneg _
      exact add_le_add (hh _ _ y1) (hh _ _ y2)
    | succ j ih =>
      intro k s
      have := half (T := D / 2 ^ j) H hN hfar hn hK hl hw hwV hc (hp j) hV ih k s
      rwa [div_div, ← pow_succ] at this
  obtain ⟨y, y1, y2⟩ := exists_ind n (orb u k s)
  have hy : ‖y‖ ≤ 0 := by
    have ht : Tendsto (fun j : ℕ => D / 2 ^ j * g ^ k.natAbs) atTop (𝓝 (0 * g ^ k.natAbs)) :=
      ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))).mul_const _
    rw [zero_mul] at ht
    exact ge_of_tendsto' ht fun j => (mass_iff y1 y2 (by positivity)).1 (h j k s)
  have h0 : y = 0 := norm_le_zero_iff.1 hy
  rw [h0] at y1 y2
  filter_upwards [y1, y2, Lp.coeFn_zero ℝ 2 (volume.restrict (cyl E.rad))] with p e1 e2 e3 hp
  have hp' : p ∈ Ioi n ×ˢ (univ : Set ℝ) := ⟨hp, trivial⟩
  rw [indicator_of_mem hp'] at e1 e2
  exact ⟨e1.symm.trans e3, e2.symm.trans e3⟩

/-- The orbits of a chain vanish. -/
theorem chain_zero (H : Chain E.graph N D g u) (hN : IsClosed (N : Set (P2 E))) (hfar : Far N) {n : ℝ} (hn : n ∈ E.rad) (k : ℤ) (s : ℝ) :
    ∀ᵐ p ∂volume.restrict (cyl E.rad), n < p.1 → (orb u k s).fst p = 0 ∧ (orb u k s).snd p = 0 := by
  obtain ⟨C, hC, hV⟩ := Uniq.pot_decay hn
  have hg := H.b1
  set w := C * Real.exp (-n) with hw
  have hw0 : 0 ≤ w := by positivity
  have hwV : ∀ m ≥ n, ∀ p ∈ cyl E.rad, m < p.1 → |E.pot p| ≤ w := fun m hm p _ hp => (hV p.1 (by linarith) p.2).trans (by rw [hw]; gcongr; linarith)
  have hA : 0 < 1 + w * g := by positivity
  -- far away
  obtain ⟨n₀, h0, h0'⟩ : ∃ n₀ ≥ n, 2 * (C * Real.exp (-n₀) / 1) * (1 + w * g) ≤ 1 / 2 := by
    have : Tendsto (fun x : ℝ => 2 * (C * Real.exp (-x) / 1) * (1 + w * g)) atTop (𝓝 (2 * (C * 0 / 1) * (1 + w * g))) :=
      (((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).div_const 1).const_mul 2).mul_const _
    simp only [mul_zero, zero_div, zero_mul] at this
    obtain ⟨x, h1, h2⟩ := ((this.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_ge_atTop n)).exists
    exact ⟨x, h2, h1⟩
  have z0 := all_zero H hN hfar (Fun.rad_up hn h0) (K := C * Real.exp (-n₀)) (by positivity) one_pos hw0 (hwV n₀ h0) h0' fun s hs k s' => .of_forall fun p hp => .inl
    ((hV p.1 (by linarith) p.2).trans (by rw [mul_assoc, ← Real.exp_add]; gcongr; linarith))
  -- one step
  set δ := 1 / (4 * (w * Real.exp 1 + 1) * (1 + w * g)) with hδ
  have hδ0 : 0 < δ := by positivity
  have step : ∀ m m', n ≤ m' → m ≤ m' + δ → (∀ k s, ∀ᵐ p ∂volume.restrict (cyl E.rad), m < p.1 → (orb u k s).fst p = 0 ∧ (orb u k s).snd p = 0) →
      ∀ k s, ∀ᵐ p ∂volume.restrict (cyl E.rad), m' < p.1 → (orb u k s).fst p = 0 ∧ (orb u k s).snd p = 0 := by
    intro m m' h1 h2 hz
    refine all_zero H hN hfar (Fun.rad_up hn h1) (K := w * Real.exp 1) (l := 1 / δ) (by positivity) (by positivity) hw0 (hwV m' h1) ?_ fun s hs k s' => ?_
    · rw [div_div_eq_mul_div, div_one, hδ, show 2 * (w * Real.exp 1 * (1 / (4 * (w * Real.exp 1 + 1) * (1 + w * g)))) * (1 + w * g) = 1 / 2 * (w * Real.exp 1 / (w * Real.exp 1 + 1)) by
        field_simp; ring]
      have : w * Real.exp 1 / (w * Real.exp 1 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      linarith
    · filter_upwards [hz k s', ae_restrict_mem (CutW.meas E)] with p h3 h4 h5
      by_cases h6 : m < p.1
      · exact .inr (h3 h6)
      · refine .inl ((hwV m' h1 p h4 (by linarith)).trans ?_)
        have h7 : 1 / δ * s ≤ 1 := by
          rw [one_div, inv_mul_le_iff₀ hδ0]; linarith
        rw [mul_assoc, ← Real.exp_add]
        exact le_mul_of_one_le_right hw0 (Real.one_le_exp (by linarith))
  have hj : ∀ j : ℕ, ∀ k s, ∀ᵐ p ∂volume.restrict (cyl E.rad), max n (n₀ - j * δ) < p.1 → (orb u k s).fst p = 0 ∧ (orb u k s).snd p = 0 := by
    intro j
    induction j with
    | zero => simpa [max_eq_right h0] using z0
    | succ j ih =>
      refine step _ _ (le_max_left _ _) (max_le (by linarith [le_max_left n (n₀ - ((j + 1 : ℕ) : ℝ) * δ)]) ?_) ih
      have := le_max_right n (n₀ - ((j + 1 : ℕ) : ℝ) * δ)
      push_cast at this ⊢
      linarith
  obtain ⟨j, hj'⟩ := exists_nat_ge ((n₀ - n) / δ)
  have := hj j k s
  rwa [max_eq_left (by rw [div_le_iff₀ hδ0] at hj'; linarith)] at this

/-- **The closing argument**. -/
theorem eq_zero (hN : Inv E.graph N) (hfar : Far N) {h : P2 E} (hh : h ∈ N) : h = 0 := by
  refine norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨D, g, u, H, hu⟩ := exists_chain (Close.graph_closed E) hN hh hε
  have hz : ∀ᵐ p ∂volume.restrict (cyl E.rad), (u 0).fst p = 0 ∧ (u 0).snd p = 0 := by
    have : ∀ q : ℚ, ∀ᵐ p ∂volume.restrict (cyl E.rad), (q : ℝ) ∈ E.rad → (q : ℝ) < p.1 → (u 0).fst p = 0 ∧ (u 0).snd p = 0 := fun q => by
      by_cases hq : (q : ℝ) ∈ E.rad
      · have := chain_zero H hN.closed hfar hq 0 0
        rw [H.orb_zero] at this
        filter_upwards [this] with p hp _ using hp
      · exact .of_forall fun p h => absurd h hq
    filter_upwards [ae_all_iff.2 this, ae_restrict_mem (CutW.meas E)] with p h1 h2
    obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.1 (Fun.rad_open E) p.1 h2.1
    obtain ⟨q, h3, h4⟩ := exists_rat_btwn (show p.1 - e < p.1 by linarith)
    exact h1 q (hb (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)) h4
  have h0 : ‖u 0‖ ^ 2 = 0 := by
    rw [norm_pair, norm_sq, norm_sq, integral_eq_zero_of_ae, integral_eq_zero_of_ae, add_zero]
    · filter_upwards [hz] with p hp; simp [hp.2]
    · filter_upwards [hz] with p hp; simp [hp.1]
  rw [norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0), sub_zero] at hu
  linarith

end WaveTransform.Mover

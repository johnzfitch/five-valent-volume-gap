/-
The transform, part 8: movers. A pair `(α(y - R s) sin (R t / 2), ± α(y - R s) cos (R t / 2))` solves the free evolution; along the evolution with the potential the pairing with an orbit
changes only by the potential.
-/
import WaveTransform.TransformVec
import WaveTransform.TransformOrbit
import ZeroWaves.WaveUniq

namespace WaveTransform.Mover

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves ZeroWaves.Wall Omega Vec Test
open scoped ContDiff

variable {E : End} {η α : ℝ → ℝ} {c d n : ℝ} {R L : ℕ}

noncomputable def sn (R : ℕ) (t : ℝ) : ℝ := Real.sin (R / 2 * t)
noncomputable def cs (R : ℕ) (t : ℝ) : ℝ := Real.cos (R / 2 * t)

theorem sn_cont (R : ℕ) : Continuous (sn R) := by unfold sn; fun_prop
theorem cs_cont (R : ℕ) : Continuous (cs R) := by unfold cs; fun_prop

theorem zero_Icc (h : Tst E η c d) (y : ℝ) (hy : y ∉ Icc c d) : η y = 0 := h.zero y fun h' => hy (Ioo_subset_Icc_self h')

theorem ae_sn (h : Tst E η c d) (R : ℕ) : vec E.rad η (sn R) =ᵐ[volume.restrict (cyl E.rad)] fun p => η p.1 * sn R p.2 := vec_ae _ h.smooth.continuous (zero_Icc h) (sn_cont R)
theorem ae_cs (h : Tst E η c d) (R : ℕ) : vec E.rad η (cs R) =ᵐ[volume.restrict (cyl E.rad)] fun p => η p.1 * cs R p.2 := vec_ae _ h.smooth.continuous (zero_Icc h) (cs_cont R)
theorem ae_sn' (h : Tst E η c d) (R : ℕ) : vec E.rad (deriv η) (sn R) =ᵐ[volume.restrict (cyl E.rad)] fun p => deriv η p.1 * sn R p.2 := vec_ae _ h.cd (fun _ => h.dz) (sn_cont R)
theorem ae_cs' (h : Tst E η c d) (R : ℕ) : vec E.rad (deriv η) (cs R) =ᵐ[volume.restrict (cyl E.rad)] fun p => deriv η p.1 * cs R p.2 := vec_ae _ h.cd (fun _ => h.dz) (cs_cont R)

/-- The products with the potential are in `L²`. -/
theorem memV (h : Tst E η c d) {b : ℝ → ℝ} (hb : Continuous b) : MemLp (fun p => E.pot p * (η p.1 * b p.2)) 2 (volume.restrict (cyl E.rad)) := by
  refine memLp_box (d := d) h.mem ((pot_cont E).mul ?_) fun p _ h1 => by rw [zero_Icc h _ h1, zero_mul, mul_zero]
  exact ((h.smooth.continuous.comp continuous_fst).mul (hb.comp continuous_snd)).continuousOn

theorem inner_fun {z x : Cyl E.rad} {f : ℝ × ℝ → ℝ} (h : x =ᵐ[volume.restrict (cyl E.rad)] f) : inner ℝ z x = ∫ p in cyl E.rad, z p * f p :=
  Pair.inner_int (Eventually.of_forall fun _ => rfl) h

/-- The skew operator against the sines. -/
theorem skew_sn (h : Tst E η c d) (hR : E.Freq R) {u v : WithLp 2 (Cyl E.rad × Cyl E.rad)} (huv : Sk E.graph u v) :
    inner ℝ v.fst (vec E.rad η (sn R)) = R * inner ℝ u.snd (vec E.rad (deriv η) (cs R)) + ∫ p in cyl E.rad, u.snd p * (E.pot p * (η p.1 * sn R p.2)) := by
  have hs : ContDiff ℝ ∞ (sn R) := by unfold sn; fun_prop
  have hV := memV h (sn_cont R)
  set y : Cyl E.rad := (R : ℝ) • vec E.rad (deriv η) (cs R) + hV.toLp _ with hy
  have e : y =ᵐ[volume.restrict (cyl E.rad)] endOp E.pot fun p => η p.1 * sn R p.2 := by
    filter_upwards [Lp.coeFn_add ((R : ℝ) • vec E.rad (deriv η) (cs R)) (hV.toLp _), Lp.coeFn_smul (R : ℝ) (vec E.rad (deriv η) (cs R)), ae_cs' h R, hV.coeFn_toLp,
      ae_restrict_mem (CutW.meas E)] with p e1 e2 e3 e4 hp
    rw [hy, e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, op_tst h hs hp, smul_eq_mul]
    unfold sn cs
    rw [ds]; ring
  have := huv.2 _ (mem_graph (x := (vec E.rad η (sn R), y)) h hs (by simp [sn]) (fun hI => sin_pi R (hR.2.2 hI)) (ae_sn h R) e)
  rw [real_inner_comm, ← this, real_inner_comm, hy, inner_add_right, inner_smul_right, inner_fun hV.coeFn_toLp]

/-- The skew operator against the cosines. -/
theorem skew_cs (h : Tst E η c d) (hR : Even R ↔ E.Integral) {u v : WithLp 2 (Cyl E.rad × Cyl E.rad)} (huv : Sk E.graph u v) :
    inner ℝ v.snd (vec E.rad η (cs R)) = R * inner ℝ u.fst (vec E.rad (deriv η) (sn R)) - ∫ p in cyl E.rad, u.fst p * (E.pot p * (η p.1 * cs R p.2)) := by
  have hV := memV h (cs_cont R)
  set y : Cyl E.rad := -((R : ℝ) • vec E.rad (deriv η) (sn R)) + hV.toLp _ with hy
  have e : y =ᵐ[volume.restrict (cyl E.rad)] fun p => -(R * (deriv η p.1 * Real.sin (R / 2 * p.2))) + E.pot p * (η p.1 * Real.cos (R / 2 * p.2)) := by
    filter_upwards [Lp.coeFn_add (-((R : ℝ) • vec E.rad (deriv η) (sn R))) (hV.toLp _), Lp.coeFn_neg ((R : ℝ) • vec E.rad (deriv η) (sn R)),
      Lp.coeFn_smul (R : ℝ) (vec E.rad (deriv η) (sn R)), ae_sn' h R, hV.coeFn_toLp] with p e1 e2 e3 e4 e5
    rw [hy, e1, Pi.add_apply, e2, Pi.neg_apply, e3, Pi.smul_apply, e4, e5, smul_eq_mul]
    rfl
  have := adj_cos h hR (ae_cs h R) e _ huv.1
  simp only [inner_neg_left] at this
  rw [← neg_neg (inner ℝ v.snd _), this, hy, inner_add_right, inner_neg_right, inner_smul_right, inner_fun hV.coeFn_toLp]
  ring

theorem shift (h : Tst E η c d) {a : ℝ} (ha : 0 ≤ a) : Tst E (fun y => η (y - a)) (c + a) (d + a) where
  smooth := h.smooth.comp (contDiff_id.sub contDiff_const)
  lt := by linarith [h.lt]
  mem := Fun.rad_up h.mem (by linarith)
  zero := fun y hy => h.zero _ fun h' => hy ⟨by linarith [h'.1], by linarith [h'.2]⟩

variable {N : Submodule ℝ (WithLp 2 (Cyl E.rad × Cyl E.rad))} {D b : ℝ} {u : ℤ → WithLp 2 (Cyl E.rad × Cyl E.rad)} {ε : ℝ}

/-- The pairing of an orbit with a mover of one frequency. -/
noncomputable def pr (u : ℤ → WithLp 2 (Cyl E.rad × Cyl E.rad)) (s₀ ε : ℝ) (k : ℤ) (R : ℕ) (α : ℝ → ℝ) (s : ℝ) : ℝ :=
  inner ℝ (orb u k (s₀ + ε * s)).fst (vec E.rad (fun y => α (y - R * s)) (sn R)) + ε * inner ℝ (orb u k (s₀ + ε * s)).snd (vec E.rad (fun y => α (y - R * s)) (cs R))

theorem pr_deriv (H : Chain E.graph N D b u) (hε : ε * ε = 1) (h : Tst E α c d) (hR : E.Freq R) (k : ℤ) (s₀ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (pr u s₀ ε k R α) (ε * (∫ p in cyl E.rad, (orb u k (s₀ + ε * s)).snd p * (E.pot p * (α (p.1 - R * s) * sn R p.2))) -
      ∫ p in cyl E.rad, (orb u k (s₀ + ε * s)).fst p * (E.pot p * (α (p.1 - R * s) * cs R p.2))) s := by
  have hz : HasDerivAt (fun s => orb u k (s₀ + ε * s)) (ε • orb u (k + 1) (s₀ + ε * s)) s := by
    have := (H.orb_deriv k (s₀ + ε * s)).scomp s (((hasDerivAt_id s).const_mul ε).const_add s₀)
    simp only [mul_one] at this
    exact this
  have h1 : HasDerivAt (fun s => (orb u k (s₀ + ε * s)).fst) (ε • (orb u (k + 1) (s₀ + ε * s)).fst) s :=
    (WithLp.fstL 2 ℝ (Cyl E.rad) (Cyl E.rad)).hasFDerivAt.comp_hasDerivAt s hz
  have h2 : HasDerivAt (fun s => (orb u k (s₀ + ε * s)).snd) (ε • (orb u (k + 1) (s₀ + ε * s)).snd) s :=
    (WithLp.sndL 2 ℝ (Cyl E.rad) (Cyl E.rad)).hasFDerivAt.comp_hasDerivAt s hz
  have g1 := deriv_vec E.rad h.smooth (zero_Icc h) (sn_cont R) R s
  have g2 := deriv_vec E.rad h.smooth (zero_Icc h) (cs_cont R) R s
  have hT := shift h (mul_nonneg (Nat.cast_nonneg (α := ℝ) R) hs)
  have hd : deriv (fun y => α (y - R * s)) = fun y => deriv α (y - R * s) := funext fun y => deriv_comp_sub_const _ _ _
  have sk := H.orb_sk (Close.graph_closed E) k (s₀ + ε * s)
  have a1 := skew_sn hT hR sk
  have a2 := skew_cs hT hR.2 sk
  rw [hd] at a1 a2
  refine ((h1.inner ℝ g1).add ((h2.inner ℝ g2).const_mul ε)).congr_deriv ?_
  simp only [inner_smul_left, inner_smul_right, a1, a2, RCLike.conj_to_real]
  linear_combination (R * inner ℝ (orb u k (s₀ + ε * s)).fst (vec E.rad (fun y => deriv α (y - R * s)) (sn R)) - ∫ p in cyl E.rad, (orb u k (s₀ + ε * s)).fst p * (E.pot p * (α (p.1 - R * s) * cs R p.2))) * hε

end WaveTransform.Mover

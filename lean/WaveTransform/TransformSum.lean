/-
The transform, part 9: finite sums of movers over the frequencies: their norms, and the bound of their pairing with the potential.
-/
import WaveTransform.TransformMover

namespace WaveTransform.Mover

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves ZeroWaves.Wall Omega Vec Test
open scoped ContDiff

variable {E : End} {n d s : ℝ} {S : Finset ℕ} {α : ℕ → ℝ → ℝ}

/-- One smooth profile for every frequency in `S`, supported between `n` and `d`. -/
structure Prof (E : End) (n d : ℝ) (S : Finset ℕ) (α : ℕ → ℝ → ℝ) : Prop where
  freq : ∀ R ∈ S, E.Freq R
  tst : ∀ R ∈ S, Tst E (α R) n d

noncomputable def Q (S : Finset ℕ) (α : ℕ → ℝ → ℝ) : ℝ := ∑ R ∈ S, ∫ y, α R y ^ 2

theorem Q_nonneg (S : Finset ℕ) (α : ℕ → ℝ → ℝ) : 0 ≤ Q S α := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

noncomputable def mv (α : ℕ → ℝ → ℝ) (s : ℝ) (R : ℕ) (y : ℝ) : ℝ := α R (y - R * s)

theorem Q_mv (S : Finset ℕ) (α : ℕ → ℝ → ℝ) (s : ℝ) : Q S (mv α s) = Q S α :=
  Finset.sum_congr rfl fun R _ => integral_sub_right_eq_self (fun y => α R y ^ 2) (R * s)

/-- The two sums. -/
noncomputable def SF (E : End) (S : Finset ℕ) (α : ℕ → ℝ → ℝ) : Cyl E.rad := ∑ R ∈ S, vec E.rad (α R) (sn R)
noncomputable def SC (E : End) (S : Finset ℕ) (α : ℕ → ℝ → ℝ) : Cyl E.rad := ∑ R ∈ S, vec E.rad (α R) (cs R)

theorem inner_vec {η η' b b' : ℝ → ℝ} {c d c' d' : ℝ} (h : Tst E η c d) (h' : Tst E η' c' d') (hb : Continuous b) (hb' : Continuous b') :
    inner ℝ (vec E.rad η b) (vec E.rad η' b') = (∫ y, η y * η' y) * ∫ t in (0 : ℝ)..Real.pi, b t * b' t := by
  rw [Pair.inner_int (vec_ae _ h.smooth.continuous (zero_Icc h) hb) (vec_ae _ h'.smooth.continuous (zero_Icc h') hb'), intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := E.rad) fun y hy => ?_, ← setIntegral_prod_mul]
  · exact integral_congr_ae (.of_forall fun p => by simp only; ring)
  · rw [h.zero y fun h1 => hy (h.sub (Ioo_subset_Icc_self h1)), zero_mul]

theorem norm_sums {d' : ℕ → ℝ} {c : ℕ → ℝ} (hf : ∀ R ∈ S, E.Freq R) (h : ∀ R ∈ S, Tst E (α R) (c R) (d' R)) : ‖SF E S α‖ ^ 2 = Real.pi / 2 * Q S α ∧ ‖SC E S α‖ ^ 2 = Real.pi / 2 * Q S α := by
  have key : ∀ b : ℕ → ℝ → ℝ, (∀ R, Continuous (b R)) → (∀ R ∈ S, ∀ L ∈ S, ∫ t in (0 : ℝ)..Real.pi, b R t * b L t = if R = L then Real.pi / 2 else 0) →
      ‖∑ R ∈ S, vec E.rad (α R) (b R)‖ ^ 2 = Real.pi / 2 * Q S α := by
    intro b hb ho
    rw [← real_inner_self_eq_norm_sq, sum_inner, Q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [inner_sum, Finset.sum_eq_single R]
    · rw [inner_vec (h R hR) (h R hR) (hb R) (hb R), ho R hR R hR]
      simp only [ite_true, ← sq]; ring
    · intro L hL hne
      rw [inner_vec (h R hR) (h L hL) (hb R) (hb L), ho R hR L hL, ite_eq_right (fun e => (hne e.symm).elim), mul_zero]
    · exact fun h' => absurd hR h'
  have t : ∀ R ∈ S, ∀ L ∈ S, _ := fun R hR L hL => OvB.trig (R := R) (L := L) (hf R hR).1 ((hf R hR).2.trans (hf L hL).2.symm)
  exact ⟨key sn sn_cont fun R hR L hL => (t R hR L hL).1, key cs cs_cont fun R hR L hL => (t R hR L hL).2⟩

theorem ae_sum {b : ℕ → ℝ → ℝ} (hb : ∀ R, Continuous (b R)) {d' : ℕ → ℝ} {c : ℕ → ℝ} (h : ∀ R ∈ S, Tst E (α R) (c R) (d' R)) :
    (∑ R ∈ S, vec E.rad (α R) (b R) : Cyl E.rad) =ᵐ[volume.restrict (cyl E.rad)] fun p => ∑ R ∈ S, α R p.1 * b R p.2 := by
  have h1 : ∀ᵐ p ∂volume.restrict (cyl E.rad), ∀ R ∈ S, vec E.rad (α R) (b R) p = α R p.1 * b R p.2 := by
    rw [eventually_all_finset]
    exact fun R hR => vec_ae _ (h R hR).smooth.continuous (zero_Icc (h R hR)) (hb R)
  filter_upwards [Lp.coeFn_finsetSum S fun R => vec E.rad (α R) (b R), h1] with p e1 e2
  rw [e1, Finset.sum_apply]
  exact Finset.sum_congr rfl fun R hR => e2 R hR

theorem hoelder {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2) ⟨by norm_num, by norm_num, by norm_num⟩ (.of_forall f0) (.of_forall g0) (by simpa using hf) (by simpa using hg)
  simpa [Real.sqrt_eq_rpow] using this

/-- The mass of a pair beyond `n` is at most `M²`. -/
def Mass (n M : ℝ) (z : WithLp 2 (Cyl E.rad × Cyl E.rad)) : Prop := ∫ p in cyl E.rad, (Ioi n ×ˢ univ).indicator (fun p => z.fst p ^ 2 + z.snd p ^ 2) p ≤ M ^ 2

theorem pot_bound {z : WithLp 2 (Cyl E.rad × Cyl E.rad)} {M W ε : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W) (hε : ε * ε = 1) (hz : Mass n M z) (hf : ∀ R ∈ S, E.Freq R)
    {d' : ℕ → ℝ} {c : ℕ → ℝ} (h : ∀ R ∈ S, Tst E (α R) (c R) (d' R)) (hc : ∀ R ∈ S, n + s ≤ c R) (hs : 0 ≤ s)
    (hV : ∀ᵐ p ∂volume.restrict (cyl E.rad), n + s < p.1 → |E.pot p| ≤ W ∨ (z.fst p = 0 ∧ z.snd p = 0)) :
    |∑ R ∈ S, (ε * (∫ p in cyl E.rad, z.snd p * (E.pot p * (α R p.1 * sn R p.2))) - ∫ p in cyl E.rad, z.fst p * (E.pot p * (α R p.1 * cs R p.2)))| ≤
      W * (M * √(Real.pi * Q S α)) := by
  set F := SF E S α
  set C := SC E S α
  have eF : F =ᵐ[_] _ := ae_sum sn_cont h
  have eC : C =ᵐ[_] _ := ae_sum cs_cont h
  have iS : ∀ R ∈ S, Integrable (fun p => z.snd p * (E.pot p * (α R p.1 * sn R p.2))) (volume.restrict (cyl E.rad)) := fun R hR =>
    (Lp.memLp z.snd).integrable_mul (memV (h R hR) (sn_cont R))
  have iC : ∀ R ∈ S, Integrable (fun p => z.fst p * (E.pot p * (α R p.1 * cs R p.2))) (volume.restrict (cyl E.rad)) := fun R hR =>
    (Lp.memLp z.fst).integrable_mul (memV (h R hR) (cs_cont R))
  have e : ∑ R ∈ S, (ε * (∫ p in cyl E.rad, z.snd p * (E.pot p * (α R p.1 * sn R p.2))) - ∫ p in cyl E.rad, z.fst p * (E.pot p * (α R p.1 * cs R p.2))) =
      ∫ p in cyl E.rad, ∑ R ∈ S, (ε * (z.snd p * (E.pot p * (α R p.1 * sn R p.2))) - z.fst p * (E.pot p * (α R p.1 * cs R p.2))) := by
    have iD : ∀ R ∈ S, Integrable (fun p => ε * (z.snd p * (E.pot p * (α R p.1 * sn R p.2))) - z.fst p * (E.pot p * (α R p.1 * cs R p.2))) (volume.restrict (cyl E.rad)) :=
      fun R hR => ((iS R hR).const_mul ε).sub (iC R hR)
    rw [integral_finsetSum _ iD]
    refine Finset.sum_congr rfl fun R hR => ?_
    rw [integral_sub ((iS R hR).const_mul ε) (iC R hR), integral_const_mul]
  set X : ℝ × ℝ → ℝ := (Ioi n ×ˢ univ).indicator fun p => √(z.fst p ^ 2 + z.snd p ^ 2) with hX
  set Y : ℝ × ℝ → ℝ := fun p => √(F p ^ 2 + C p ^ 2) with hY
  have mn : ∀ f g : Cyl E.rad, MemLp (fun p => √(f p ^ 2 + g p ^ 2)) 2 (volume.restrict (cyl E.rad)) := fun f g => by
    refine MemLp.mono' (g := fun p => |f p| + |g p|) ((Lp.memLp f).abs.add (Lp.memLp g).abs) ?_ (.of_forall fun p => ?_)
    · exact (((Lp.aestronglyMeasurable f).aemeasurable.pow_const 2).add ((Lp.aestronglyMeasurable g).aemeasurable.pow_const 2)).sqrt.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [sq_abs (f p), sq_abs (g p), mul_nonneg (abs_nonneg (f p)) (abs_nonneg (g p))]
  have mX : MemLp X 2 (volume.restrict (cyl E.rad)) := (mn z.fst z.snd).indicator (measurableSet_Ioi.prod .univ).nullMeasurableSet
  have mY : MemLp Y 2 (volume.restrict (cyl E.rad)) := mn F C
  have hXY : Integrable (fun p => X p * Y p) (volume.restrict (cyl E.rad)) := mX.integrable_mul mY
  have eY : ∫ p in cyl E.rad, Y p ^ 2 = Real.pi * Q S α := by
    have a := norm_sums hf h
    rw [norm_sq, norm_sq] at a
    rw [show (fun p => Y p ^ 2) = fun p => F p ^ 2 + C p ^ 2 from funext fun p => Real.sq_sqrt (by positivity),
      integral_add (Lp.memLp F).integrable_sq (Lp.memLp C).integrable_sq, a.1, a.2]
    ring
  have eX : ∫ p in cyl E.rad, X p ^ 2 ≤ M ^ 2 := by
    refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun p => ?_))) hz
    simp only [hX]
    by_cases hp : p ∈ Ioi n ×ˢ (univ : Set ℝ)
    · rw [indicator_of_mem hp, indicator_of_mem hp, Real.sq_sqrt (by positivity)]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]; norm_num
  rw [e, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hXY.const_mul W) ?_).trans ?_
  · filter_upwards [eF, eC, hV] with p h1 h2 h3
    have g : ∑ R ∈ S, (ε * (z.snd p * (E.pot p * (α R p.1 * sn R p.2))) - z.fst p * (E.pot p * (α R p.1 * cs R p.2))) = E.pot p * (ε * z.snd p * F p - z.fst p * C p) := by
      rw [h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun R _ => by ring
    rw [g]
    have hX0 : 0 ≤ X p := indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _
    have hY0 : 0 ≤ Y p := Real.sqrt_nonneg _
    by_cases hp : n + s < p.1
    · have hp' : p ∈ Ioi n ×ˢ (univ : Set ℝ) := ⟨show n < p.1 by linarith, trivial⟩
      rcases h3 hp with h4 | ⟨h4, h5⟩
      · rw [norm_mul, Real.norm_eq_abs]
        refine mul_le_mul h4 ?_ (norm_nonneg _) hW
        simp only [hX, hY, indicator_of_mem hp']
        rw [← Real.sqrt_mul (by positivity), Real.norm_eq_abs]
        refine Real.abs_le_sqrt ?_
        nlinarith [sq_nonneg (ε * z.snd p * C p + z.fst p * F p), congrArg (fun x => x * (z.snd p ^ 2 * (F p ^ 2 + C p ^ 2))) hε]
      · rw [h4, h5]; simp; positivity
    · have z1 : ∀ R ∈ S, α R p.1 = 0 := fun R hR => (h R hR).zero _ fun h' => hp ((hc R hR).trans_lt h'.1)
      rw [h1, h2, Finset.sum_eq_zero fun R hR => by rw [z1 R hR, zero_mul], Finset.sum_eq_zero fun R hR => by rw [z1 R hR, zero_mul]]
      simp; positivity
  · rw [integral_const_mul]
    gcongr
    refine (hoelder mX mY (fun p => indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _) fun p => Real.sqrt_nonneg _).trans ?_
    rw [eY]
    gcongr
    exact Real.sqrt_le_iff.2 ⟨hM, eX⟩

end WaveTransform.Mover

/-
The transform, part 11: the bound of an orbit beyond `n` by itself, with a small factor.
-/
import WaveTransform.TransformDual

namespace WaveTransform.Mover

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves ZeroWaves.Wall Omega Vec Test
open scoped ContDiff

variable {E : End} {n d K l M ε s₀ : ℝ} {S : Finset ℕ} {α β a b : ℕ → ℝ → ℝ} {N : Submodule ℝ (P2 E)} {D g : ℝ} {u : ℤ → P2 E} {k : ℤ}

/-- The movers that are far away are almost orthogonal to `N`. -/
def Far (N : Submodule ℝ (P2 E)) : Prop := ∀ R, E.Freq R → ∀ η n d, Tst E η n d → ∀ ε : ℝ, ε * ε = 1 → ∀ δ > 0, ∀ᶠ τ : ℝ in atTop, ∀ z ∈ N,
  |inner ℝ z.fst (vec E.rad (fun y => η (y - R * τ)) (sn R)) + ε * inner ℝ z.snd (vec E.rad (fun y => η (y - R * τ)) (cs R))| ≤ δ * ‖z‖

/-- The potential, where the orbits do not vanish. -/
def Small (n K l : ℝ) (u : ℤ → P2 E) : Prop := ∀ s ≥ 0, ∀ k s', ∀ᵐ p ∂volume.restrict (cyl E.rad),
  n + s < p.1 → |E.pot p| ≤ K * Real.exp (-(l * s)) ∨ ((orb u k s').fst p = 0 ∧ (orb u k s').snd p = 0)

theorem mover_bound (H : Chain E.graph N D g u) (hN : IsClosed (N : Set (P2 E))) (hfar : Far N) (hε : ε * ε = 1) (hf : ∀ R ∈ S, E.Freq R) (h : ∀ R ∈ S, Tst E (α R) n d)
    (hK : 0 ≤ K) (hl : 0 < l) (hM : 0 ≤ M) (hz : ∀ s, Mass n M (orb u k s)) (hV : Small n K l u) (s₀ : ℝ) :
    |inner ℝ (orb u k s₀).fst (SF E S α) + ε * inner ℝ (orb u k s₀).snd (SC E S α)| ≤ K / l * (M * √(Real.pi * Q S α)) := by
  set B := M * √(Real.pi * Q S α)
  have hB : 0 ≤ B := by positivity
  set φ : ℝ → ℝ := fun s => ∑ R ∈ S, pr u s₀ ε k R (α R) s
  set φ' : ℝ → ℝ := fun s => ∑ R ∈ S, (ε * (∫ p in cyl E.rad, (orb u k (s₀ + ε * s)).snd p * (E.pot p * (mv α s R p.1 * sn R p.2))) -
      ∫ p in cyl E.rad, (orb u k (s₀ + ε * s)).fst p * (E.pot p * (mv α s R p.1 * cs R p.2)))
  have e0 : φ 0 = inner ℝ (orb u k s₀).fst (SF E S α) + ε * inner ℝ (orb u k s₀).snd (SC E S α) := by
    simp only [φ, pr, mul_zero, add_zero, sub_zero, SF, SC, inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hd : ∀ s ≥ 0, HasDerivAt φ (φ' s) s := fun s hs => HasDerivAt.fun_sum fun R hR => pr_deriv H hε (h R hR) (hf R hR) k s₀ hs
  have hb : ∀ s ≥ 0, |φ' s| ≤ K * Real.exp (-(l * s)) * B := fun s hs => by
    have := pot_bound (E := E) (S := S) (α := mv α s) (s := s) (c := fun R => n + R * s) (d' := fun R => d + R * s) hM (W := K * Real.exp (-(l * s))) (by positivity) hε
      (hz (s₀ + ε * s)) hf (fun R hR => shift (h R hR) (by positivity)) (fun R hR => ?_) hs (hV s hs k _)
    · rwa [Q_mv] at this
    · have : (1 : ℝ) ≤ R := by exact_mod_cast (hf R hR).1
      have := mul_le_mul_of_nonneg_right this hs
      linarith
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
  rw [← e0]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hz0 : ∀ s, ‖orb u k s‖ ≤ D * g ^ k.natAbs := H.orb_norm (Close.graph_closed E) k
  have hD : 0 ≤ D * g ^ k.natAbs := (norm_nonneg _).trans (hz0 0)
  have h3 : ∀ᶠ τ : ℝ in atTop, ∀ R ∈ S, |pr u s₀ ε k R (α R) τ| ≤ δ / (S.card + 1) := by
    rw [eventually_all_finset]
    intro R hR
    filter_upwards [hfar R (hf R hR) (α R) n d (h R hR) ε hε (δ / (S.card + 1) / (D * g ^ k.natAbs + 1)) (by positivity)] with τ hτ
    refine (hτ _ (H.orb_mem hN k _)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith [hz0 (s₀ + ε * τ)]
  obtain ⟨τ, h4, h5⟩ := (h3.and (eventually_ge_atTop 0)).exists
  have h6 : |φ τ| ≤ δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h4).trans ?_)
    rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h7 := key τ h5
  rw [abs_le] at *
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]

theorem Q_split (ha : Full E n d S a) (hb : Full E n d S b) :
    Q S (fun R s => 1 / 2 * a R s + 1 / 2 * b R s) + Q S (fun R s => 1 / 2 * a R s + -(1 / 2) * b R s) = (Q S a + Q S b) / 2 := by
  have i : ∀ {η η' : ℝ → ℝ}, Tst E η n d → Tst E η' n d → Integrable fun y => η y * η' y := fun {η η'} h h' =>
    (h.smooth.continuous.mul h'.smooth.continuous).integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc fun y hy => by
      show η y * η' y = 0
      rw [zero_Icc h y hy, zero_mul])
  unfold Q
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun R _ => ?_
  have i1 : ∀ {η : ℝ → ℝ}, Tst E η n d → Integrable fun y => η y ^ 2 := fun h => by simpa only [sq] using i h h
  rw [← integral_add (i1 (tst_comb (ha.tst R) (hb.tst R) _ _)) (i1 (tst_comb (ha.tst R) (hb.tst R) _ _)), ← integral_add (i1 (ha.tst R)) (i1 (hb.tst R)), ← integral_div]
  exact integral_congr_ae (.of_forall fun y => by simp only; ring)

/-- The pairing with a test pair without mean. -/
theorem pair_bound (H : Chain E.graph N D g u) (hN : IsClosed (N : Set (P2 E))) (hfar : Far N) (hf : ∀ R ∈ S, E.Freq R) (ha : Full E n d S a) (hb : Full E n d S b)
    (hK : 0 ≤ K) (hl : 0 < l) (hM : 0 ≤ M) (hz : ∀ s, Mass n M (orb u k s)) (hV : Small n K l u) (s₀ : ℝ) :
    |inner ℝ (orb u k s₀).fst (SF E S a) + inner ℝ (orb u k s₀).snd (SC E S b)| ≤ 2 * (K / l) * M * √(Real.pi / 2 * (Q S a + Q S b)) := by
  have h1 := ha.comb hb (1 / 2) (1 / 2)
  have h2 := ha.comb hb (1 / 2) (-(1 / 2))
  have b1 := mover_bound H hN hfar (ε := 1) (by norm_num) hf (fun R _ => h1.tst R) hK hl hM hz hV s₀
  have b2 := mover_bound H hN hfar (ε := -1) (by norm_num) hf (fun R _ => h2.tst R) hK hl hM hz hV s₀
  have q := Q_split ha hb
  set q1 := Q S (fun R s => 1 / 2 * a R s + 1 / 2 * b R s)
  set q2 := Q S (fun R s => 1 / 2 * a R s + -(1 / 2) * b R s)
  have r1 : √(Real.pi * q1) ≤ √(Real.pi / 2 * (Q S a + Q S b)) := Real.sqrt_le_sqrt (by
    have := Q_nonneg S (fun R s => 1 / 2 * a R s + -(1 / 2) * b R s)
    nlinarith [Real.pi_pos])
  have r2 : √(Real.pi * q2) ≤ √(Real.pi / 2 * (Q S a + Q S b)) := Real.sqrt_le_sqrt (by
    have := Q_nonneg S (fun R s => 1 / 2 * a R s + 1 / 2 * b R s)
    nlinarith [Real.pi_pos])
  rw [(sum_comb ha hb _ _).1, (sum_comb ha hb _ _).2] at b1 b2
  simp only [inner_add_right, inner_smul_right] at b1 b2
  have c1 := b1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r1 hM) (by positivity : 0 ≤ K / l))
  have c2 := b2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r2 hM) (by positivity : 0 ≤ K / l))
  rw [abs_le] at *
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]

theorem rep_norm {e : ℝ → ℝ} {v : P2 E} (h : Rep E n d S a b e v) : ‖v‖ ^ 2 = Real.pi / 2 * (Q S a + Q S b) + ‖vec E.rad e (cs 0)‖ ^ 2 := by
  have h1 := (norm_sums h.freq fun R _ => h.fa.tst R).1
  have h2 := (norm_sums h.freq fun R _ => h.fb.tst R).2
  have h3 : inner ℝ (SC E S b) (vec E.rad e (cs 0)) = 0 := by
    by_cases hI : E.Integral
    · unfold SC
      rw [sum_inner]
      refine Finset.sum_eq_zero fun R hR => ?_
      have hq := h.freq R hR
      have := (OvB.trig (R := R) (L := 0) hq.1 (by simp [hq.2, hI])).2
      rw [inner_vec (h.fb.tst R) h.fe (cs_cont R) (cs_cont 0), show (∫ t in (0 : ℝ)..Real.pi, cs R t * cs 0 t) = 0 from this.trans (ite_eq_right hq.1.ne'), mul_zero]
    · rw [h.e0 hI, vec_zero _ _ (cs_cont 0), inner_zero_right]
  rw [norm_pair, h.fst, h.snd, @norm_add_sq_real, h1, h2, h3]; ring

end WaveTransform.Mover

/-
The left end, part 20: all pairs for a free wall as a linear function of the image and of `m` numbers.
-/
import PrescribedMean.LeftFlip
import PrescribedMean.LeftComp

namespace PrescribedMean.LeftPhi

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri LeftLimit LeftHom LeftNorm LeftSeq LeftExt LeftFred
open FreeEnd.LeftEnd (fam trf tr)

theorem ev1 {P : Prop} : Even 1 → P := fun h => absurd h (by decide)

theorem exists_sf (m : ℕ) : ∃ S : H → ℝ × ℝ → ℝ, ∃ C, 0 ≤ C ∧ ∀ G : H, Sol m 1 (S G) G ∧ eg (S G) G ≤ C * ‖G‖ ^ 2 ∧
    ∀ j < m, ∫ p in Bn, S G p * fam m 1 j p = 0 := by
  obtain ⟨C, hC, h⟩ := LeftComp.exists_pair (m := m) (Or.inr rfl) ev1
  choose S hS using fun G : H => h G ((mem_rng_iff (Or.inr rfl) ev1).2 (free_onto m G))
  exact ⟨S, C, hC, hS⟩

/-- The normalised pair. -/
noncomputable def sf (m : ℕ) : H → ℝ × ℝ → ℝ := (exists_sf m).choose

/-- The numbers as a sequence. -/
noncomputable def sq {m : ℕ} (a : Fin m → ℝ) (j : ℕ) : ℝ := if h : j < m then a ⟨j, h⟩ else 0

theorem sq_sum {m : ℕ} (a : Fin m → ℝ) (f : ℕ → ℝ) : ∑ j ∈ Finset.range m, sq a j * f j = ∑ j : Fin m, a j * f j := by
  rw [Finset.sum_range]; exact Finset.sum_congr rfl fun j _ => by rw [sq, dite_eq_left j.2]

/-- The general pair. -/
noncomputable def phi (m : ℕ) (a : Fin m → ℝ) (G : H) (p : ℝ × ℝ) : ℝ := sf m G p + ∑ j : Fin m, a j * fam m 1 j p

theorem phi_eq (m : ℕ) (a : Fin m → ℝ) (G : H) : phi m a G = fun p => sf m G p + ∑ j ∈ Finset.range m, sq a j * fam m 1 j p := by
  funext p; rw [phi, sq_sum a fun j => fam m 1 j p]

theorem phi_sol (m : ℕ) (a : Fin m → ℝ) (G : H) : Sol m 1 (phi m a G) G := by
  obtain ⟨C, -, h⟩ := (exists_sf m).choose_spec
  rw [phi_eq]; exact LeftNorm.Sol.sum (Or.inr rfl) ev1 (h G).1 (sq a)

theorem sf_lin (m : ℕ) (G G' : H) (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) : sf m (G + c • G') p = sf m G p + c * sf m G' p := by
  obtain ⟨C, -, h⟩ := (exists_sf m).choose_spec
  refine norm_unique (Or.inr rfl) ev1 (h (G + c • G')).1 (LeftApri.Sol.add_smul (Or.inr rfl) (h G).1 (h G').1 c) ?_ (h _).2.2 (fun j hj => ?_) p hp
  · filter_upwards [Lp.coeFn_add G (c • G'), Lp.coeFn_smul c G'] with p a1 a2
    rw [a1, Pi.add_apply, a2]; rfl
  · have i1 := (memLp_bn (h G).1.1.cont).integrable_mul (memLp_bn (fam_cont m 1 j))
    have i2 := (memLp_bn (h G').1.1.cont).integrable_mul (memLp_bn (fam_cont m 1 j))
    have e1 := (h G).2.2 j hj
    have e2 := (h G').2.2 j hj
    calc _ = ∫ p in Bn, (sf m G p * fam m 1 j p + c * (sf m G' p * fam m 1 j p)) := by congr 1; funext p; change (sf m G p + c * sf m G' p) * _ = _; ring
      _ = _ := by
        rw [integral_add (f := fun p => sf m G p * fam m 1 j p) (g := fun p => c * (sf m G' p * fam m 1 j p)) i1 (i2.const_mul c), integral_const_mul]
        change (∫ p in Bn, sf m G p * fam m 1 j p) = 0 at e1
        change (∫ p in Bn, sf m G' p * fam m 1 j p) = 0 at e2
        rw [e1, e2]; ring

theorem phi_lin (m : ℕ) (a a' : Fin m → ℝ) (G G' : H) (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    phi m (a + c • a') (G + c • G') p = phi m a G p + c * phi m a' G' p := by
  simp only [phi, sf_lin m G G' c hp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, mul_assoc]; ring

theorem phi_onto {m : ℕ} {F G : ℝ × ℝ → ℝ} (h : Sol m 1 F G) (g : H) (hg : g =ᵐ[volume.restrict strip] G) :
    ∃ a, ∀ p ∈ closedStrip, F p = phi m a g p := by
  have h1 := LeftApri.Sol.add_smul (Or.inr rfl) h (phi_sol m 0 g) (-1)
  obtain ⟨c, hc⟩ := hom_span ev1 h1 (hg.mono fun p hp => by simp [hp])
  refine ⟨fun j => c j, fun p hp => ?_⟩
  have h2 := hc p hp
  rw [Finset.sum_range] at h2
  have h3 : phi m 0 g p = sf m g p := by simp [phi]
  rw [h3] at h2
  rw [phi, ← h2]; ring

/-- A combination of the products that vanishes on the lower half has zero coefficients. -/
theorem fam_indep {m dn : ℕ} (a : Fin m → ℝ) (h : ∀ p ∈ closedStrip, p.2 < Real.pi / 2 → ∑ j : Fin m, a j * fam m dn j p = 0) : a = 0 := by
  have hpi := Real.pi_pos
  set S : ℝ → ℝ := fun t => ∑ j ∈ Finset.range m, sq a j * trf m dn j t with hS
  have h1 : ∀ t ∈ Ioo 0 (Real.pi / 2), S t = 0 := fun t ht => by
    have ht' : t ∈ Ioo 0 Real.pi := ⟨ht.1, by linarith [ht.2]⟩
    have h2 : ∀ j, Tendsto (fun s => fam m dn j (s, t)) atTop (𝓝 (trf m dn j t)) := fun j => by
      obtain ⟨C, hC, hr⟩ := FreeEnd.LeftEnd.zz_rate (decide (Even dn)) j (FreeEnd.LeftEnd.xp j (m - 1 - j)) (FreeEnd.LeftEnd.qp (decide (Even dn)) j (FreeEnd.LeftEnd.kk dn j))
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h3 : Tendsto (fun s : ℝ => C * Real.exp (-s)) atTop (𝓝 0) := by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul C
      refine squeeze_zero' (.of_forall fun s => norm_nonneg _) ?_ h3
      filter_upwards [eventually_ge_atTop 1] with s hs using (hr s hs).1 t ⟨ht'.1.le, ht'.2.le⟩
    have h4 : Tendsto (fun s => ∑ j ∈ Finset.range m, sq a j * fam m dn j (s, t)) atTop (𝓝 (S t)) := tendsto_finsetSum _ fun j _ => (h2 j).const_mul _
    refine tendsto_nhds_unique h4 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [sq_sum a fun j => fam m dn j (s, t)]; exact (h (s, t) ⟨hs, ht'.1.le, ht'.2.le⟩ ht.2).symm
  have h2 : AnalyticOnNhd ℝ S univ := fun t _ => by
    refine Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul ?_
    have e : trf m dn j = fun t => (if decide (Even dn) then Real.sin t else √2 * Real.sin (t / 2)) ^ (2 * j + 1) *
        (FreeEnd.LeftEnd.xp j (m - 1 - j)).eval (-Real.cos t) * (FreeEnd.LeftEnd.qp (decide (Even dn)) j (FreeEnd.LeftEnd.kk dn j)).eval (Real.cos t) :=
      funext fun t => FreeEnd.LeftEnd.tr_eq _ _ _ _ _
    have pa : ∀ (p : Polynomial ℝ) (x : ℝ), AnalyticAt ℝ (fun x => p.eval x) x := fun p x => by simpa using AnalyticAt.aeval_polynomial (analyticAt_id (𝕜 := ℝ) (z := x)) p
    have hsin : ∀ x, AnalyticAt ℝ Real.sin x := fun x => Real.analyticAt_sin
    have hcos : ∀ x, AnalyticAt ℝ Real.cos x := fun x => Real.analyticAt_cos
    rw [e]
    refine (AnalyticAt.mul ?_ ((pa _ _).comp (hcos t).neg)).mul ((pa _ _).comp (hcos t))
    by_cases hd : Even dn
    · simp only [hd, decide_true, ite_true]; exact (hsin t).pow _
    · simp only [hd, decide_false, Bool.false_eq_true, ite_false]
      exact (analyticAt_const.mul ((hsin _).comp (analyticAt_id.div_const))).pow _
  have h3 : EqOn S 0 univ := h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ (Real.pi / 4))
    (by filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < Real.pi / 4 by linarith) (show Real.pi / 4 < Real.pi / 2 by linarith)] with t ht using h1 t ht)
  have h4 := FreeEnd.LeftEnd.trf_indep (sq a) fun t _ => h3 (mem_univ t)
  funext j
  have := h4 j j.2
  rwa [sq, dite_eq_left j.2] at this

theorem phi_zero {m : ℕ} (a : Fin m → ℝ) (h : ∀ p ∈ closedStrip, p.2 < Real.pi / 2 → phi m a 0 p = 0) : a = 0 := by
  refine fam_indep (dn := 1) a fun p hp hl => ?_
  have h1 := h p hp hl
  have h2 := sf_lin m 0 0 (-1) hp
  rw [smul_zero, add_zero] at h2
  rw [phi] at h1; linarith

/-- The bound of the energy. -/
theorem phi_eg (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ a G, eg (phi m a G) G ≤ C * (∑ j, a j ^ 2 + ‖G‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := (exists_sf m).choose_spec
  set D := ∫ p in Bn, ∑ j : Fin m, fam m 1 j p ^ 2 with hD
  have hD0 : 0 ≤ D := integral_nonneg fun p => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hfi : Integrable (fun p => ∑ j : Fin m, fam m 1 j p ^ 2) (volume.restrict Bn) := integrable_finsetSum _ fun j _ => (memLp_bn (fam_cont m 1 j)).integrable_sq
  refine ⟨1 + 2 * C + 2 * D, by positivity, fun a G => ?_⟩
  have h1 : ∫ p in Bn, sf m G p ^ 2 ≤ C * ‖G‖ ^ 2 := by
    have h2 := (h G).2.1
    have h3 : 0 ≤ ∫ p in strip, G p ^ 2 := integral_nonneg fun _ => sq_nonneg _
    change (∫ p in strip, G p ^ 2) + ∫ p in Bn, sf m G p ^ 2 ≤ _ at h2
    linarith
  have h2 : ∫ p in strip, G p ^ 2 = ‖G‖ ^ 2 := by rw [← norm_toLp_sq (Lp.memLp G), Lp.toLp_coeFn]
  have hsf : MemLp (sf m G) 2 (volume.restrict Bn) := memLp_bn (h G).1.1.cont
  have hs : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h3 : ∫ p in Bn, phi m a G p ^ 2 ≤ ∫ p in Bn, (2 * sf m G p ^ 2 + 2 * ((∑ j, a j ^ 2) * ∑ j : Fin m, fam m 1 j p ^ 2)) := by
    refine integral_mono (memLp_bn (phi_sol m a G).1.cont).integrable_sq ((hsf.integrable_sq.const_mul 2).add ((hfi.const_mul _).const_mul 2)) fun p => ?_
    simp only [phi]
    have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a fun j : Fin m => fam m 1 j p
    have h5 := sq_add_le (sf m G p) (∑ j : Fin m, a j * fam m 1 j p)
    linarith
  rw [integral_add (hsf.integrable_sq.const_mul 2) ((hfi.const_mul _).const_mul 2), integral_const_mul, integral_const_mul, integral_const_mul] at h3
  rw [eg, h2]
  have h6 : 0 ≤ C * ∑ j, a j ^ 2 := by positivity
  have h7 : 0 ≤ D * ‖G‖ ^ 2 := by positivity
  change ‖G‖ ^ 2 + ∫ p in Bn, phi m a G p ^ 2 ≤ _
  nlinarith

end PrescribedMean.LeftPhi

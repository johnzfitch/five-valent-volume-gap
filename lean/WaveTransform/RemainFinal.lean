/-
Theorem 8.1, right end, part 13: the right end from the zero-energy wave, and the statement for both ends.
-/
import WaveTransform.RemainEdge

namespace WaveTransform.RFinal

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right ZeroWaves ZeroWaves.Fun RComp RSrc RKer RLim RProf
open scoped ContDiff

variable {lam : ℤ} {F₀ G₀ : ℝ × ℝ → ℝ}

theorem cut_low (h : CutW.CutP (.right lam) 0 F₀ G₀) (n : ℝ) : ∃ χ : ℝ → ℝ, ((∀ y ≤ n, χ y = 1) ∧ ∀ y, n + 1 ≤ y → χ y = 0) ∧ ∃ g k : Cyl univ, g =ᵐ[μc] (fun p => χ p.1 * G₀ p) ∧
    k =ᵐ[μc] (fun p => 2 * deriv χ p.1 * dt G₀ p) ∧ ∀ x ∈ rightGraph lam, inner ℝ x.2 g = inner ℝ x.1 k := by
  refine ⟨fun y => Real.smoothTransition (n + 1 - y), ⟨fun y hy => Real.smoothTransition.one_of_one_le (by linarith),
    fun y hy => Real.smoothTransition.zero_of_nonpos (by linarith)⟩, ?_⟩
  obtain ⟨-, g, k, h1, h2, h3⟩ := h (fun y => Real.smoothTransition (n + 1 - y)) (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
    ⟨n, mem_univ _, n + 1, fun y => ⟨fun hy => Real.smoothTransition.one_of_one_le (by linarith), fun hy => Real.smoothTransition.zero_of_nonpos (by linarith)⟩⟩
  exact ⟨g, k, h1, h2.trans (ae_of_all _ fun p => by ring), h3⟩

theorem meas (h : CutW.CutP (.right lam) 0 F₀ G₀) : AEStronglyMeasurable G₀ μc := by
  choose χ hχ g k h1 h2 h3 using fun n : ℕ => cut_low h (n : ℝ)
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (Lp.aestronglyMeasurable (g n)).congr (h1 n)) (ae_of_all _ fun p => ?_)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge p.1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  rw [(hχ n).1 _ (hn₀.trans this), one_mul]

theorem low (h : CutW.CutP (.right lam) 0 F₀ G₀) : MemLp (fun p : ℝ × ℝ => (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) p.1 * G₀ p) 2 μc := by
  obtain ⟨χ, hχ, g, k, h1, -, -⟩ := cut_low h 1
  have hm : Measurable fun p : ℝ × ℝ => (Iic (1 : ℝ)).indicator (fun _ => (1 : ℝ)) p.1 := (measurable_const.indicator measurableSet_Iic).comp measurable_fst
  refine (Lp.memLp g).mono (hm.aestronglyMeasurable.mul (meas h)) ?_
  filter_upwards [h1] with p hp
  rw [hp]
  by_cases hs : p.1 ≤ 1
  · rw [indicator_of_mem (show p.1 ∈ Iic (1 : ℝ) from hs), hχ.1 _ hs]
  · rw [indicator_of_notMem (show p.1 ∉ Iic (1 : ℝ) from hs), zero_mul, norm_zero]; exact norm_nonneg _

theorem weak (h : CutW.CutP (.right lam) 0 F₀ G₀) (F : ℝ × ℝ → ℝ) (hF : IsRightCore (Even lam) F) : ∫ p, G₀ p * endOp (rightV lam) F p ∂μc = 0 := by
  obtain ⟨S, hS⟩ := hF.2.1
  obtain ⟨χ, hχ, g, k, h1, h2, h3⟩ := cut_low h (S + 1)
  have hin : ∀ᵐ p ∂μc, p ∈ cyl univ := ae_restrict_mem measurableSet_cyl
  have hx := h3 ((memLp_core hF).toLp _, (memLp_endOp lam hF).toLp _)
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F, hF, (memLp_core hF).coeFn_toLp, (memLp_endOp lam hF).coeFn_toLp⟩))
  simp only at hx
  rw [inner_eq, inner_eq] at hx
  have e1 : ∫ p, G₀ p * endOp (rightV lam) F p ∂μc = ∫ p, (memLp_endOp lam hF).toLp _ p * g p ∂μc := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_endOp lam hF).coeFn_toLp, h1, hin] with p a1 a2 a3
    rw [a1, a2]
    by_cases hp : p.1 ≤ S + 1
    · rw [hχ.1 _ hp]; ring
    · rw [endOp_zero lam hS a3 (lt_of_lt_of_le (by linarith) (le_abs_self _))]; ring
  rw [e1, hx]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(memLp_core hF).coeFn_toLp, h2, hin] with p a1 a2 a3
  rw [a1, a2]
  by_cases hp : p.1 < S + 1
  · have : deriv χ p.1 = 0 := by
      have : χ =ᶠ[𝓝 p.1] fun _ => 1 := by filter_upwards [Iio_mem_nhds hp] with y hy using hχ.1 y (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    rw [this]; simp
  · have : F p = 0 := hS p.1 p.2 (Ioo_subset_Icc_self a3.2) ((by linarith : S ≤ p.1).trans (le_abs_self _))
    rw [this, zero_mul]; rfl

theorem split (hI : Even lam) : ∃ (σ : ℤ) (k : ℕ), σ ^ 2 = 1 ∧ lam = 2 * (σ * k) := by
  obtain ⟨j, hj⟩ := hI
  rcases Int.natAbs_eq j with h | h
  · exact ⟨1, j.natAbs, by norm_num, by omega⟩
  · exact ⟨-1, j.natAbs, by norm_num, by omega⟩

theorem qual_right (hI : Even lam) : REnd.Qual (.right lam) := by
  obtain ⟨σ, k, hσ, rfl⟩ := split hI
  exact RRight.qual hσ k

theorem edge_right (hI : Even lam) (h : CutW.CutP (.right lam) 0 F₀ G₀) : REnd.Edge (.right lam) (if lam = 0 then 2 else 1) (if lam = 0 then -1 / 16 else -(lam : ℝ) / 4) G₀ := by
  obtain ⟨σ, k, hσ, rfl⟩ := split hI
  have h1 := RRight.edge hσ k (meas h) (low h) (weak h)
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  have e : (2 * (σ * (k : ℤ)) = 0) ↔ k = 0 := by simp [hσ0]
  have e1 : dd k = if 2 * (σ * (k : ℤ)) = 0 then 2 else 1 := by simp only [dd, e]
  have e2 : RRight.Ar σ k = if 2 * (σ * (k : ℤ)) = 0 then -1 / 16 else -((2 * (σ * (k : ℤ)) : ℤ) : ℝ) / 4 := by
    simp only [RRight.Ar, e]
    split_ifs
    · rfl
    · push_cast; ring
  rw [← e1, ← e2]; exact h1

/-- The statement of Theorem 8.1 with the exponent `d` and the factor `A`. -/
def Rest (E : End) (d : ℕ) (A : ℝ) : Prop := ∃ B K : ℝ → X →L[ℝ] X,
      (∀ Y ∈ E.rad, (B Y).IsPositive ∧ IsCompactOperator (B Y) ∧ ‖B Y‖ < 1 ∧ means E.graph (Ioi Y) = univ ∧
        ∀ (h : X) (L : Cyl E.rad), L =ᵐ[volume.restrict (cyl E.rad)] (Ioi Y).indicator (fun y => h (y - Y) / √Real.pi) ∘ Prod.fst →
          inner ℝ h (B Y h) = Metric.infDist L (zeroModes E.graph : Set (Cyl E.rad)) ^ 2) ∧
        (∀ Y (h : X), K Y h =ᵐ[volume.restrict (Ioi 0)] fun x => ∫ x' in Ioi 0, Real.exp (-(d * (x + x'))) * (Y + min x x' - E.deficit d) * h x') ∧
        Tendsto (fun Y => ‖Real.exp (2 * d * Y) • B Y - (A ^ 2 / (8 * d ^ 2)) • K Y‖) atTop (𝓝 0) ∧
        Tendsto (fun Y => Real.exp (2 * d * Y) * ‖B Y‖ * (16 * d ^ 3 / A ^ 2) - (Y + 1 / (4 * d) - E.deficit d)) atTop (𝓝 0)

theorem right (hI : Even lam) : Rest (.right lam) (if lam = 0 then 2 else 1) (if lam = 0 then -1 / 16 else -(lam : ℝ) / 4) :=
  REnd.assemble (E := .right lam) trivial (RPot.lead_right hI) (qual_right hI) fun _ _ hU => edge_right hI ((hU.solution _ (RPot.lead_right hI).freq 0).cutoff)

theorem left {m dn : ℕ} (hE : (End.left m dn).Adm) (hI : Even dn) :
    Rest (.left m dn) (if dn = 2 * m then 2 else 1) (if dn = 2 * m then 4 * (1 - 4 * (m : ℝ) ^ 2) else 4 * (((dn : ℝ) / 2) ^ 2 - (m : ℝ) ^ 2)) :=
  REnd.assemble hE (RPot.lead_left hE hI) (REnd.qual_left hI (hE hI)) fun _ _ _ => REnd.edge_left hI (hE hI) _ _ _

end WaveTransform.RFinal

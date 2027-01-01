/-
"Which Wave at Zero?" (`masses.tex`), Section 3: the pairing of two cut solutions, and the uniform bounds of the constructed waves on a band.
-/
import ZeroWaves.WaveCut
import ZeroWaves.WaveBand
import ZeroWaves.WaveGram

namespace ZeroWaves.Pair

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.Ser ZeroWaves.LeftC ZeroWaves.CutW ZeroWaves.Band
open scoped ContDiff

variable {E : End} {R : ℕ} {θ : ℝ → ℝ}

/-- The four vectors of a cut solution. -/
structure Cutd (E : End) (σ : ℝ) (χ : ℝ → ℝ) (F G : ℝ × ℝ → ℝ) (f u p r : Cyl E.rad) : Prop where
  hf : f =ᵐ[volume.restrict (cyl E.rad)] fun x => χ x.1 * F x
  hu : u =ᵐ[volume.restrict (cyl E.rad)] fun x => χ x.1 * G x
  hp : p =ᵐ[volume.restrict (cyl E.rad)] fun x => 2 * deriv χ x.1 * dt F x
  hr : r =ᵐ[volume.restrict (cyl E.rad)] fun x => 2 * deriv χ x.1 * dt G x
  graph : (f, σ • u + p) ∈ E.graph
  adj : ∀ x ∈ E.graph, inner ℝ x.2 u = inner ℝ x.1 (σ • f + r)

theorem exists_cutd {σ : ℝ} {F G : ℝ × ℝ → ℝ} (h : CutP E σ F G) {χ : ℝ → ℝ} {a b : ℝ} (hχ : Cut χ a b) (ha : a ∈ E.rad) : ∃ f u p r, Cutd E σ χ F G f u p r := by
  obtain ⟨⟨q, q1, q2, q3⟩, u, v, u1, u2, u3⟩ := h χ hχ.smooth ⟨a, ha, b, fun y => ⟨hχ.one y, hχ.zero y⟩⟩
  refine ⟨q.1, u, q.2 - σ • u, v - σ • q.1, q2, u1, ?_, ?_, ?_, fun x hx => ?_⟩
  · filter_upwards [q3, u1, Lp.coeFn_sub q.2 (σ • u), Lp.coeFn_smul σ u] with x a1 a2 a3 a4
    rw [a3, Pi.sub_apply, a4, Pi.smul_apply, a1, a2, smul_eq_mul]; ring
  · filter_upwards [q2, u2, Lp.coeFn_sub v (σ • q.1), Lp.coeFn_smul σ q.1] with x a1 a2 a3 a4
    rw [a3, Pi.sub_apply, a4, Pi.smul_apply, a1, a2, smul_eq_mul]; ring
  · rw [add_sub_cancel]; exact q1
  · rw [add_sub_cancel]; exact u3 x hx

theorem Cutd.cutP {σ : ℝ} {F G : ℝ × ℝ → ℝ} (h : ∀ χ a b, Cut χ a b → a ∈ E.rad → ∃ f u p r, Cutd E σ χ F G f u p r) : CutP E σ F G := by
  rintro χ hχ ⟨a, ha, b, hab⟩
  obtain ⟨f, u, p, r, h1⟩ := h χ a b ⟨hχ, fun y => (hab y).1, fun y => (hab y).2⟩ ha
  refine ⟨⟨_, h1.graph, h1.hf, ?_⟩, u, σ • f + r, h1.hu, ?_, h1.adj⟩
  · filter_upwards [Lp.coeFn_add (σ • u) p, Lp.coeFn_smul σ u, h1.hu, h1.hp] with x a1 a2 a3 a4
    rw [a1, Pi.add_apply, a2, Pi.smul_apply, a3, a4, smul_eq_mul]
  · filter_upwards [Lp.coeFn_add (σ • f) r, Lp.coeFn_smul σ f, h1.hf, h1.hr] with x a1 a2 a3 a4
    rw [a1, Pi.add_apply, a2, Pi.smul_apply, a3, a4, smul_eq_mul]

/-- An inner product as an integral. -/
theorem inner_int {I : Set ℝ} {x y : Cyl I} {X Y : ℝ × ℝ → ℝ} (hx : x =ᵐ[volume.restrict (cyl I)] X) (hy : y =ᵐ[volume.restrict (cyl I)] Y) :
    inner ℝ x y = ∫ p in cyl I, X p * Y p := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hx, hy] with p a1 a2
  rw [a1, a2]; simp [mul_comm]

theorem integrable_mul {I : Set ℝ} {x y : Cyl I} {X Y : ℝ × ℝ → ℝ} (hx : x =ᵐ[volume.restrict (cyl I)] X) (hy : y =ᵐ[volume.restrict (cyl I)] Y) :
    Integrable (fun p => X p * Y p) (volume.restrict (cyl I)) := by
  refine ((Lp.memLp x).integrable_mul (Lp.memLp y)).congr ?_
  filter_upwards [hx, hy] with p a1 a2
  simp only [Pi.mul_apply, a1, a2]

/-- The boundary density of two pairs. -/
noncomputable def bdry (F G F' G' : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := F p * dt G' p - F' p * dt G p - (dt F p * G' p - dt F' p * G p)

/-- **The pairing of two cut solutions.** -/
theorem Cutd.pair {σ τ : ℝ} {χ : ℝ → ℝ} {F G F' G' : ℝ × ℝ → ℝ} {f u p r f' u' p' r' : Cyl E.rad} (h : Cutd E σ χ F G f u p r) (h' : Cutd E τ χ F' G' f' u' p' r') :
    (σ - τ) * (inner ℝ f f' + inner ℝ u u') = ∫ x in cyl E.rad, 2 * χ x.1 * deriv χ x.1 * bdry F G F' G' x := by
  have e1 := h'.adj _ h.graph
  have e2 := h.adj _ h'.graph
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at e1 e2
  have c1 : inner ℝ u' u = inner ℝ u u' := real_inner_comm _ _
  have c2 : inner ℝ f' f = inner ℝ f f' := real_inner_comm _ _
  rw [c1, c2] at e2
  have e3 : (σ - τ) * (inner ℝ f f' + inner ℝ u u') = (inner ℝ f r' - inner ℝ f' r) - (inner ℝ p u' - inner ℝ p' u) := by linear_combination e1 - e2
  rw [e3, inner_int h.hf h'.hr, inner_int h'.hf h.hr, inner_int h.hp h'.hu, inner_int h'.hp h.hu]
  have i1 := integrable_mul h.hf h'.hr
  have i2 := integrable_mul h'.hf h.hr
  have i3 := integrable_mul h.hp h'.hu
  have i4 := integrable_mul h'.hp h.hu
  rw [← integral_sub i1 i2, ← integral_sub i3 i4]
  refine (integral_sub (i1.sub i2) (i3.sub i4)).symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [bdry, Pi.sub_apply]; ring

/-! ### The band -/

/-- The derivative in the energy. -/
noncomputable def F1 (E : End) (R : ℕ) (θ : ℝ → ℝ) (l : List (ℂ × ℕ × ℕ)) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  cst * ((deriv (KK (pa E) R θ l p.1 (-p.2)) σ - deriv (KK (pa E) R θ l p.1 p.2) σ) / 2)
noncomputable def G1 (E : End) (R : ℕ) (θ : ℝ → ℝ) (l : List (ℂ × ℕ × ℕ)) (σ : ℝ) (p : ℝ × ℝ) : ℝ :=
  cst * ((deriv (KK (pa E) R θ l p.1 p.2) σ + deriv (KK (pa E) R θ l p.1 (-p.2)) σ) / 2)

theorem band_sub {a b : ℝ} (ha : a ∈ E.rad) : Icc a b ×ˢ Ioo 0 Real.pi ⊆ cyl E.rad := fun _ hp => ⟨rad_up ha hp.1.1, hp.2⟩

theorem bd (H : Good E R θ) {l} (hl : Rch l) {a : ℝ} (ha : a ∈ E.rad) (b S : ℝ) :
    ∃ C, Bd S (Icc a b ×ˢ Ioo 0 Real.pi) (Fs (pa E) R θ l) (F1 E R θ l) C ∧ Bd S (Icc a b ×ˢ Ioo 0 Real.pi) (Gs (pa E) R θ l) (G1 E R θ l) C := by
  obtain ⟨C₀, h0, b0⟩ := Fam.bounds H.pos H.hol H.gate hl (ok_rad ha) 0 S
  obtain ⟨C₁, h1, b1⟩ := Fam.bounds H.pos H.hol H.gate hl (ok_rad ha) 1 S
  obtain ⟨C₂, h2, b2⟩ := Fam.bounds H.pos H.hol H.gate hl (ok_rad ha) 2 S
  have hA : MeasurableSet (Icc a b ×ˢ Ioo 0 Real.pi) := measurableSet_Icc.prod measurableSet_Ioo
  set X := Real.exp ((|a| + |b|) / 4) with hX
  have hexp : ∀ y ∈ Icc a b, Real.exp (|y| / 4) ≤ X := fun y hy => Real.exp_le_exp.2 (by
    have : |y| ≤ |a| + |b| := abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b, hy.1], by linarith [le_abs_self b, abs_nonneg a, hy.2]⟩
    linarith)
  have hc : 0 ≤ cst := Real.sqrt_nonneg _
  have B : ∀ y ∈ Icc a b, ∀ t, ∀ σ ∈ Icc (-S) S, |KK (pa E) R θ l y t σ| ≤ C₀ * X ∧ |deriv (KK (pa E) R θ l y t) σ| ≤ C₁ * X ∧ |iteratedDeriv 2 (KK (pa E) R θ l y t) σ| ≤ C₂ * X := by
    intro y hy t σ hσ
    have a0 := (b0 y hy.1 t σ hσ).1
    have a1 := (b1 y hy.1 t σ hσ).1
    have a2 := (b2 y hy.1 t σ hσ).1
    rw [iteratedDeriv_zero] at a0
    rw [iteratedDeriv_one] at a1
    exact ⟨a0.trans (mul_le_mul_of_nonneg_left (hexp y hy) h0), a1.trans (mul_le_mul_of_nonneg_left (hexp y hy) h1), a2.trans (mul_le_mul_of_nonneg_left (hexp y hy) h2)⟩
  have hX0 : 0 < X := Real.exp_pos _
  set C := (C₀ + C₁ + C₂) * X with hC
  have hC0 : 0 ≤ C := by positivity
  have l0 : C₀ * X ≤ C := by rw [hC]; gcongr; linarith
  have l1 : C₁ * X ≤ C := by rw [hC]; gcongr; linarith
  have l2 : C₂ * X ≤ C := by rw [hC]; gcongr; linarith
  have comb : ∀ {x y D : ℝ}, |x| ≤ D → |y| ≤ D → |cst * ((x - y) / 2)| ≤ cst * D ∧ |cst * ((y + x) / 2)| ≤ cst * D := fun {x y D} h1 h2 => by
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    obtain ⟨h5, h6⟩ := abs_le.1 h2
    rw [abs_mul, abs_mul, abs_of_nonneg hc]
    exact ⟨mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hc, mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hc⟩
  have sl : ∀ y ∈ Icc a b, ∀ t, ∀ s ∈ Icc (-S) S, ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S,
      |KK (pa E) R θ l y t σ - KK (pa E) R θ l y t τ - (σ - τ) * deriv (KK (pa E) R θ l y t) s| ≤ C * (|σ - s| + |τ - s|) * |σ - τ| := fun y hy t s hs σ hσ τ hτ =>
    (slope_of_second (fun σ => (KK_an H.pos H.hol H.gate hl (ok_rad (rad_up ha hy.1)) t σ).contDiffAt) (fun σ hσ => (B y hy t σ hσ).2.2) hs hσ hτ).trans (by gcongr)
  have hsub : Icc a b ×ˢ Ioo 0 Real.pi ⊆ E.rad ×ˢ univ := fun p hp => ⟨rad_up ha hp.1.1, trivial⟩
  refine ⟨cst * C, ⟨by positivity, fun σ => ((Fs_smooth H hl σ).continuousOn.mono hsub).aestronglyMeasurable hA, fun p hp σ hσ => ?_, fun p hp s hs σ hσ τ hτ => ?_⟩,
    ⟨by positivity, fun σ => ((Gs_smooth H hl σ).continuousOn.mono hsub).aestronglyMeasurable hA, fun p hp σ hσ => ?_, fun p hp s hs σ hσ τ hτ => ?_⟩⟩
  · obtain ⟨a1, a2, -⟩ := B p.1 hp.1 p.2 σ hσ
    obtain ⟨a3, a4, -⟩ := B p.1 hp.1 (-p.2) σ hσ
    exact ⟨(comb (a3.trans l0) (a1.trans l0)).1, (comb (a4.trans l1) (a2.trans l1)).1⟩
  · have := (comb (sl p.1 hp.1 (-p.2) s hs σ hσ τ hτ) (sl p.1 hp.1 p.2 s hs σ hσ τ hτ)).1
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    congr 1; simp only [Fs, F1]; ring
  · obtain ⟨a1, a2, -⟩ := B p.1 hp.1 p.2 σ hσ
    obtain ⟨a3, a4, -⟩ := B p.1 hp.1 (-p.2) σ hσ
    exact ⟨(comb (a3.trans l0) (a1.trans l0)).2, (comb (a4.trans l1) (a2.trans l1)).2⟩
  · have := (comb (sl p.1 hp.1 (-p.2) s hs σ hσ τ hτ) (sl p.1 hp.1 p.2 s hs σ hσ τ hτ)).2
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
    congr 1; simp only [Gs, G1]; ring

end ZeroWaves.Pair

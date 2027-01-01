/-
Proposition 9.1 of "The Spectrum on the Half-Strip" (`strip.tex`): the trial functions with continuous piecewise polynomials are sums of modes on
each slab, and so are their images under the strip operator.
-/
import HalfStrip.TrialsSlab

namespace HalfStrip.Trial

open MeasureTheory Set Corner Filter Topology

/-- The trial functions (12). -/
noncomputable def tr (D : ℕ) (P : ℕ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-p.1) ^ 3 * (1 + Real.exp (-p.1) ^ 2 - 2 * Real.exp (-p.1) * Real.cos p.2) ^ 2 *
    ∑ n ∈ Finset.range (D + 1), P n (Real.exp (-p.1)) * Real.sin ((n + 1 / 2) * p.2)

/-- Piecewise polynomials with coefficients in `K`. -/
def Poly (K : Type*) [Field K] [Algebra K ℝ] (N : ℕ) (x : ℕ → ℝ) (P : ℝ → ℝ) : Prop :=
  ∀ i < N, ∃ p : Polynomial K, ∀ y ∈ Icc (x i) (x (i + 1)), P y = (p.map (algebraMap K ℝ)).eval y

variable {K : Type*} [Field K] [Algebra K ℝ] {N D : ℕ} {x : ℕ → ℝ} {P : ℕ → ℝ → ℝ}

theorem poly_mode (φ : ℕ → ℝ → ℝ) (p : Polynomial K) (n : ℕ) : (fun q : ℝ × ℝ => (p.map (algebraMap K ℝ)).eval q.1 * φ n q.2) ∈ Mode K φ := by
  induction p using Polynomial.induction_on' with
  | add p r h1 h2 =>
    convert add_mem h1 h2 using 2 with q
    simp [add_mul]
  | monomial j a =>
    convert mode_const a (mode_gen (K := K) (φ := φ) j n) using 2 with q
    simp [mul_assoc]

/-- On a closed slab a trial function is `x³ H²` times a sum of modes. -/
theorem tr_slab (hP : ∀ n, Poly K N x (P n)) (D : ℕ) {i : ℕ} (hi : i < N) :
    ∃ r ∈ Mode K sn, ∀ p : ℝ × ℝ, Real.exp (-p.1) ∈ Icc (x i) (x (i + 1)) → tr D P p = up (pre r) p := by
  choose p hp using fun n => hP n i hi
  refine ⟨∑ n ∈ Finset.range (D + 1), fun q : ℝ × ℝ => ((p n).map (algebraMap K ℝ)).eval q.1 * sn n q.2, sum_mem fun n _ => poly_mode sn (p n) n,
    fun q hq => ?_⟩
  unfold tr up pre hh
  congr 1
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun n _ => by rw [hp n _ hq]; rfl

theorem mixed_congr {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : F =ᶠ[𝓝 p] G) : mixed F p = mixed G p := by
  have h1 : ∀ᶠ s in 𝓝 p.1, ∀ᶠ t in 𝓝 p.2, F (s, t) = G (s, t) := Filter.Eventually.curry_nhds h
  exact EventuallyEq.deriv_eq (h1.mono fun s hs => EventuallyEq.deriv_eq hs)

theorem tr_near (hP : ∀ n, Poly K N x (P n)) (D : ℕ) {i : ℕ} (hi : i < N) : ∃ r ∈ Mode K sn, (∀ p : ℝ × ℝ, Real.exp (-p.1) ∈ Icc (x i) (x (i + 1)) →
    tr D P p = up (pre r) p) ∧ ∀ p : ℝ × ℝ, Real.exp (-p.1) ∈ Ioo (x i) (x (i + 1)) → tr D P =ᶠ[𝓝 p] up (pre r) := by
  obtain ⟨r, hr, h⟩ := tr_slab hP D hi
  refine ⟨r, hr, h, fun p hp => ?_⟩
  have hc : ContinuousAt (fun p : ℝ × ℝ => Real.exp (-p.1)) p := by fun_prop
  filter_upwards [hc.eventually (Ioo_mem_nhds hp.1 hp.2)] with q hq
  exact h q (Ioo_subset_Icc_self hq)

/-- The breakpoints are a null set. -/
theorem ae_ne (a : ℝ) : ∀ᵐ p : ℝ × ℝ, Real.exp (-p.1) ≠ a := by
  have h1 : {s : ℝ | Real.exp (-s) = a}.Countable :=
    Set.Subsingleton.countable fun s hs t ht => neg_injective (Real.exp_injective ((show _ = _ from hs).trans (show _ = _ from ht).symm))
  have h2 : ∀ᵐ s : ℝ, Real.exp (-s) ≠ a := h1.ae_notMem volume
  exact Measure.quasiMeasurePreserving_fst.ae h2

theorem ae_slab (a b : ℝ) : ∀ᵐ p ∂volume.restrict (slab a b), p ∈ strip ∧ Real.exp (-p.1) ∈ Ioo a b := by
  filter_upwards [ae_restrict_mem (measurableSet_slab a b), ae_restrict_of_ae (ae_ne b)] with p h1 h2
  exact ⟨slab_subset _ _ h1, (slab_mem h1).1, lt_of_le_of_ne (slab_mem h1).2 h2⟩

theorem pw_tr (hP : ∀ n, Poly K N x (P n)) (D : ℕ) : Pw K sn N x (tr D P) := fun i hi => by
  obtain ⟨r, hr, h, -⟩ := tr_near hP D hi
  obtain ⟨g, hg, h1⟩ := pre_eq hr
  refine ⟨_, mode_xn 2 hg, ?_⟩
  filter_upwards [ae_slab _ _] with p hp
  rw [h p (Ioo_subset_Icc_self hp.2)]
  simp only [up, h1]
  ring

/-- `x⁻² F`. -/
theorem pw_tr' (hP : ∀ n, Poly K N x (P n)) (D : ℕ) : Pw K sn N x (fun p => (Real.exp (-p.1) ^ 2)⁻¹ * tr D P p) := fun i hi => by
  obtain ⟨r, hr, h, -⟩ := tr_near hP D hi
  obtain ⟨g, hg, h1⟩ := pre_eq hr
  refine ⟨g, hg, ?_⟩
  filter_upwards [ae_slab _ _] with p hp
  rw [h p (Ioo_subset_Icc_self hp.2)]
  simp only [up, h1]
  field_simp

theorem pw_mixed (hP : ∀ n, Poly K N x (P n)) (D : ℕ) : Pw K cs N x (mixed (tr D P)) := fun i hi => by
  obtain ⟨r, hr, -, h⟩ := tr_near hP D hi
  obtain ⟨g, hg, h1⟩ := mixed_up (pre_mem hr)
  refine ⟨g, hg, ?_⟩
  filter_upwards [ae_slab _ _] with p hp
  rw [mixed_congr (h p hp.2), h1]

theorem pw_stripL {lam : ℤ} {c : ℝ} {q : K} (hq : c ^ 2 = algebraMap K ℝ q) (hP : ∀ n, Poly K N x (P n)) (D : ℕ) :
    Pw K cs N x (stripL 0 (1 / 2) lam c (tr D P)) := fun i hi => by
  obtain ⟨r, hr, h0, h⟩ := tr_near hP D hi
  obtain ⟨g, hg, h1⟩ := stripL_pre hq hr (lam := lam)
  refine ⟨g, hg, ?_⟩
  filter_upwards [ae_slab _ _] with p hp
  rw [← h1 p hp.1]
  change 2 * mixed (tr D P) p + _ = 2 * mixed (up (pre r)) p + _
  rw [mixed_congr (h p hp.2), h0 p (Ioo_subset_Icc_self hp.2)]

/-- **Proposition 9.1**, the Gram matrices. -/
theorem tr_rational {lam : ℤ} {c : ℝ} (hc : ∃ q : ℚ, c ^ 2 = q) (hx : Part N x) (hxq : ∀ i ≤ N, ∃ q : ℚ, x i = q) {Q : ℕ → ℝ → ℝ}
    (hP : ∀ n, Poly ℚ N x (P n)) (hQ : ∀ n, Poly ℚ N x (Q n)) (D : ℕ) :
    (∃ q : ℚ, ∫ p in strip, tr D P p * tr D Q p = q * (Real.pi / 2)) ∧
      ∃ q : ℚ, ∫ p in strip, stripL 0 (1 / 2) lam c (tr D P) p * stripL 0 (1 / 2) lam c (tr D Q) p = q * (Real.pi / 2) := by
  obtain ⟨q, hq⟩ := hc
  have hq' : c ^ 2 = algebraMap ℚ ℝ q := hq
  exact ⟨pw_rational orth_sn hx hxq (pw_tr hP D) (pw_tr hQ D), pw_rational orth_cs hx hxq (pw_stripL hq' hP D) (pw_stripL hq' hQ D)⟩

end HalfStrip.Trial

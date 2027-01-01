/-
The domain of the strip operator, between the finite operators and the closure of the test functions: the interface of Lemma 2.1, Lemmas 3.1
and 4.1 and Proposition 5.1 of "Four Outer Spins at Fixed Differences" (`patterns.tex`) and of Lemmas 2.1, 3.1 and Proposition 3.2 of
"The Spectrum on the Half-Strip" (`strip.tex`).
-/
import HalfStrip.Operator
import HalfStrip.Sampling
import HalfStrip.Compact
import HalfStrip.Corner
import HalfStrip.FreeCorner
import HalfStrip.Regular
import HalfStrip.Density
import HalfStrip.AbstractConvergence

namespace HalfStrip

open MeasureTheory Set VolumeGap Filter Topology

/-! ### FROZEN statements -/

variable {m dn : ℕ} {lam : ℤ} {c : ℝ} {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ}

/-- Almost all points of the strip have almost all their properties also at the reflected point. -/
theorem ae_reflect {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂volume.restrict strip, P p) :
    ∀ᵐ p ∂volume.restrict strip, P (p.1, Real.pi - p.2) := by
  have h1 : MeasurePreserving (fun p : ℝ × ℝ => (p.1, Real.pi - p.2)) volume volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume Real.pi)
  have h2 : (fun p : ℝ × ℝ => (p.1, Real.pi - p.2)) ⁻¹' strip = strip := by
    ext p
    simp only [strip, mem_preimage, mem_prod, mem_Ioi, mem_Ioo, sub_pos, sub_lt_self_iff]
    tauto
  have hs : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
  have h3 := h1.restrict_preimage hs
  rw [h2] at h3
  exact h3.quasiMeasurePreserving.ae h

theorem dist_reflect (p : ℝ × ℝ) : dist ((p.1, Real.pi - p.2) : ℝ × ℝ) (0, 0) = dist p (0, Real.pi) := by
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
  rw [abs_sub_comm Real.pi]

/-- A pair of the domain that vanishes near both corners is a graph limit of test functions. -/
theorem InDomain.mem_of_regular {m n lam c : ℝ} {closed : Prop} (hc : 0 < c) {q : H × H} (hq : InDomain m n lam c closed q)
    (hr : ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → q.1 p = 0) :
    q ∈ stripGraph m n lam c closed := by
  obtain ⟨s₁, hs, ht⟩ := tail_density (m := m) (n := n) (lam := lam) (closed := closed) hc
  obtain ⟨q₁, q₂, rfl, h1, h2, h3, ⟨s₀, h4⟩, h5⟩ := regular_split hq hr hs
  exact add_mem (regular_local h1 h3 h4) (ht q₂ h2 h5)

/-- The second corner with a closed wall, by reflection. -/
theorem corner_closed_right (n : ℕ) {m lam c : ℝ} {q : H × H} (hq : InDomain m n lam c True q)
    (h0 : ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, dist p (0, 0) < r → q.1 p = 0) :
    ∃ q₁ q₂ : H × H, q = q₁ + q₂ ∧ q₁ ∈ stripGraph m n lam c True ∧ InDomain m n lam c True q₂ ∧
      ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → q₂.1 p = 0 := by
  obtain ⟨T, hT1, -, hTT, hT⟩ := exists_reflection
  obtain ⟨r₀, hr₀, h0⟩ := h0
  obtain ⟨p₁, p₂, hp, h1, h2, h3, r, hr, h4⟩ := corner_closed n ((hT m n lam c).1 q hq) one_pos
  have hback : ∀ x : ℝ, - -x = x := neg_neg
  refine ⟨T p₁, T p₂, ?_, ?_, ?_, min (min r₀ r) 1, lt_min (lt_min hr₀ hr) one_pos, ?_⟩
  · rw [← map_add, ← hp, hTT]
  · simpa only [hback] using (hT n m (-lam) c).2 p₁ h1
  · simpa only [hback] using (hT n m (-lam) c).1 p₂ h2
  · have hq' : T p₂ = q - T p₁ := by rw [eq_sub_iff_add_eq, add_comm, ← map_add, ← hp, hTT]
    have h5 : (T p₂).1 =ᵐ[volume.restrict strip] fun p => q.1 p - (T p₁).1 p := by
      rw [hq']
      exact Lp.coeFn_sub q.1 (T p₁).1
    filter_upwards [h0, h5, hT1 p₁, hT1 p₂, ae_reflect h3, ae_reflect h4] with p e1 e2 e3 e4 e5 e6 hp
    rcases hp with hp | hp
    · rw [e2, e1 (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))), e3, e5 ?_, sub_zero]
      rw [dist_reflect]
      have h7 := dist_triangle ((0, 0) : ℝ × ℝ) p (0, Real.pi)
      have h8 : dist ((0, 0) : ℝ × ℝ) (0, Real.pi) = Real.pi := by simp [Prod.dist_eq, Real.pi_pos.le, abs_of_pos Real.pi_pos]
      have h9 := hp.trans_le (min_le_right _ _)
      rw [dist_comm p] at h9
      linarith [Real.pi_gt_three]
    · rw [e4, e6]
      rw [dist_reflect]
      exact hp.trans_le ((min_le_left _ _).trans (min_le_right _ _))

/-- The density of the test functions: every pair of the domain is in the closed graph. -/
theorem InDomain.mem_stripGraph (hc : 0 < c) {q : H × H}
    (hq : InDomain m (dn / 2) lam c (Even dn) q) : q ∈ stripGraph m (dn / 2) lam c (Even dn) := by
  obtain ⟨q₁, q₂, rfl, h1, h2, -, h3⟩ := corner_closed m hq one_pos
  refine add_mem h1 ?_
  rcases Nat.even_or_odd' dn with ⟨k, rfl | rfl⟩
  · have e1 : ((2 * k : ℕ) : ℝ) / 2 = k := by push_cast; ring
    have e2 : Even (2 * k) = True := eq_true (even_two_mul k)
    rw [e1, e2] at h2 ⊢
    obtain ⟨p₁, p₂, rfl, h4, h5, h6⟩ := corner_closed_right k h2 h3
    exact add_mem h4 (h5.mem_of_regular hc h6)
  · have e1 : ((2 * k + 1 : ℕ) : ℝ) / 2 = k + 1 / 2 := by push_cast; ring
    have e2 : Even (2 * k + 1) = False := eq_false (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))
    rw [e1, e2] at h2 ⊢
    obtain ⟨p₁, p₂, rfl, h4, h5, h6⟩ := corner_free k h2 h3
    exact add_mem h4 (h5.mem_of_regular hc h6)

/-! ### Assembly -/

/-- The finite graphs converge to the graph of the strip operator. -/
theorem graphConverges (_hpar : (lam - dn) % 2 = 0) (hc : 0 < c) (h : Grids m dn lam c S o) :
    GraphConverges (fun k => Submodule.span ℝ (finiteGraph (S k) (o k 0) (o k 1) (o k 2) (o k 3)))
      (stripGraph m (dn / 2) lam c (Even dn)) := by
  refine ⟨⟨testGraph m (dn / 2) lam c (IsCore (Even dn)), fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩, fun φ q hφ hq hb => ?_⟩
  · exact Submodule.le_topologicalClosure _ (Submodule.subset_span hq)
  · rwa [stripGraph, SetLike.mem_coe, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hq
  · obtain ⟨p, hp, hlim⟩ := sampling hc h hq
    exact ⟨p, fun k => Submodule.subset_span (hp k), hlim⟩
  · obtain ⟨ψ, hψ, p, hp, h1, h2⟩ := compactness hc (h.comp hφ) (fun k => mem_span_finiteGraph.1 (hq k)) hb
    exact ⟨ψ, hψ, p, hp.mem_stripGraph hc, h1, h2⟩

end HalfStrip

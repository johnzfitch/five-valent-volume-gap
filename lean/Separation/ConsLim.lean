/-
The forward half of "Completeness of Separation": the operator `Q` of the grids, scaled and shifted, on samples of a smooth function with compact support tends in `L²` to a differential
operator of second order.
-/
import Separation.ConsStep

namespace Separation.Cons

open Finset VolumeGap HalfStrip HalfStrip.Sampling HalfStrip.Op UniformGap Filter Topology MeasureTheory

variable {m dn : ℕ} {lam : ℤ} {c : ℝ} {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ}

/-- Compact support in `X > 1`, `|Y| < 1`. -/
structure Core (ψ : ℝ × ℝ → ℝ) (δ X : ℝ) : Prop where
  δ0 : 0 < δ
  supp : ∀ z, ψ z ≠ 0 → 1 + δ ≤ z.1 ∧ z.1 ≤ X ∧ |z.2| ≤ 1 - δ

/-- The parameters of the grids. -/
lemma par_of_grids (hc : 0 < c) (h : Grids m dn lam c S o) :
    Par (fun k => kk (S k)) (fun k => pairSum (o k 0) (o k 1)) (fun k => pairSum (o k 2) (o k 3)) lam c ∧ (∀ k, hd (o k 0) (o k 1) = m) ∧ ∀ k, hd (o k 2) (o k 3) = dn / 2 := by
  have hs := sq_of_grids hc h
  exact ⟨⟨hc, fun k => kk_pos _, fun k => by unfold pairSum; positivity, kk_tendsto hs.hS, hs.ha, hs.b_eq, hs.hka⟩, hs.m_eq, hs.n_eq⟩

lemma Par.comp {K a b : ℕ → ℝ} {lam c : ℝ} (hp : Par K a b lam c) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : Par (K ∘ φ) (a ∘ φ) (b ∘ φ) lam c :=
  ⟨hp.c0, fun _ => hp.K0 _, fun _ => hp.a0 _, hp.hK.comp hφ, hp.ha.comp hφ, fun _ => hp.hb _, hp.hKa.comp hφ⟩

/-- The values of the operator are bounded with a compact support. -/
theorem dOp_bd {K a b : ℕ → ℝ} {lam c m n : ℝ} (hp : Par K a b lam c) {ψ p1 p11 p2 p22 : ℝ × ℝ → ℝ} (hj : Jet ψ p1 p11 p2 p22) {δ X : ℝ} (hs : Core ψ δ X) :
    ∃ B, ∀ᶠ k in atTop, ∀ z : ℝ × ℝ, |dOp (K k) (a k) (b k) m n ψ z.1 z.2| ≤ B ∧ (dOp (K k) (a k) (b k) m n ψ z.1 z.2 ≠ 0 → z.1 ≤ X + 2) := by
  set Kc : Set (ℝ × ℝ) := Set.Icc (1 + δ / 2) (X + 2) ×ˢ Set.Icc (-(1 - δ / 2)) (1 - δ / 2) with hKc
  have hcp : IsCompact Kc := isCompact_Icc.prod isCompact_Icc
  have hd : Tendsto (fun k => 2 / K k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hp.hK
  have hδ := hs.δ0
  have hsup : ∀ᶠ k in atTop, ∀ z : ℝ × ℝ, dOp (K k) (a k) (b k) m n ψ z.1 z.2 ≠ 0 → z ∈ Kc := by
    filter_upwards [hd.eventually_le_const (show (0 : ℝ) < min (δ / 2) 2 by positivity)] with k hk z hz
    have h0 : 0 < 2 / K k := by have := hp.K0 k; positivity
    have h1 := hk.trans (min_le_left _ _)
    have h2 := hk.trans (min_le_right _ _)
    by_contra hcon
    refine hz ?_
    have key : ∀ x y : ℝ, |x - z.1| ≤ 2 / K k → |y - z.2| ≤ 2 / K k → ψ (x, y) = 0 := fun x y hx hy => by
      by_contra hne
      obtain ⟨s1, s2, s3⟩ := hs.supp _ hne
      dsimp only at s1 s2 s3
      have hx' := abs_le.1 hx; have hy' := abs_le.1 hy; have s3' := abs_le.1 s3
      exact hcon ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    unfold dOp
    rw [key z.1 z.2 (by simpa using h0.le) (by simpa using h0.le), key (z.1 + 2 / K k) z.2 (by simp [abs_of_pos h0]) (by simpa using h0.le),
      key (z.1 - 2 / K k) z.2 (by simp [abs_of_pos h0]) (by simpa using h0.le), key z.1 (z.2 + 2 / K k) (by simpa using h0.le) (by simp [abs_of_pos h0]),
      key z.1 (z.2 - 2 / K k) (by simpa using h0.le) (by simp [abs_of_pos h0])]
    ring
  have hbd : ∃ B : ℕ, ∀ᶠ k in atTop, ∀ z ∈ Kc, |dOp (K k) (a k) (b k) m n ψ z.1 z.2| ≤ B := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ N : ℕ, ∃ᶠ k in atTop, ∃ z ∈ Kc, (N : ℝ) < |dOp (K k) (a k) (b k) m n ψ z.1 z.2| := hcon
    obtain ⟨φ, hφ, h2⟩ := extraction_forall_of_frequently h1
    choose z hz h3 using h2
    obtain ⟨z₀, hz₀, χ, hχ, hl⟩ := hcp.tendsto_subseq hz
    have h4 := dOp_lim (m := m) (n := n) (hp.comp (hφ.comp hχ).tendsto_atTop) ((continuous_fst.tendsto z₀).comp hl) ((continuous_snd.tendsto z₀).comp hl)
      (by linarith [hz₀.1.1]) (abs_lt.2 ⟨by linarith [hz₀.2.1], by linarith [hz₀.2.2]⟩) hj
    have h5 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hχ.tendsto_atTop
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono (fun k => (h3 (χ k)).le) h5) _ h4.abs
  obtain ⟨B, hB⟩ := hbd
  refine ⟨B, ?_⟩
  filter_upwards [hsup, hB] with k h1 h2 z
  by_cases h0 : dOp (K k) (a k) (b k) m n ψ z.1 z.2 = 0
  · exact ⟨by rw [h0, abs_zero]; exact Nat.cast_nonneg B, fun h => absurd h0 h⟩
  · exact ⟨h2 z (h1 z h0), fun _ => (h1 z h0).1.2⟩

/-- The points of the lattice in the support are sites. -/
theorem site_ev (hc : 0 < c) (h : Grids m dn lam c S o) {ψ : ℝ × ℝ → ℝ} {δ X : ℝ} (hs : Core ψ δ X) :
    ∀ᶠ k in atTop, ∀ q : ℤ × ℤ, (q.1 - o k 0 - o k 1) % 2 = 0 → (q.2 - o k 2 - o k 3) % 2 = 0 → (q.1 + q.2 - S k) % 2 = 0 → ψ (cX (S k) q, cY (S k) q) ≠ 0 → q ∈ gr (S k) (o k) := by
  have hq := sq_of_grids hc h
  have hK := kk_tendsto hq.hS
  have hδ := hs.δ0
  filter_upwards [K_small hq (X + 1) (|(lam : ℝ)| + 2), (hK.const_mul_atTop hδ).eventually_ge_atTop (2 * m + dn + 2)] with k h1 h2 q p1 p2 p3 hne
  obtain ⟨s1, s2, s3⟩ := hs.supp _ hne
  have s3' := abs_le.1 s3
  have hK0 := kk_pos (S k)
  have hS := kk_two (S k)
  have h1' : (X + 1) * kk (S k) + (|(lam : ℝ)| + 2) ≤ pairSum (o k 0) (o k 1) := h1
  have h2' : 2 * (m : ℝ) + dn + 2 ≤ δ * kk (S k) := h2
  have hb : pairSum (o k 2) (o k 3) = pairSum (o k 0) (o k 1) - lam / 2 := hq.b_eq k
  have hm : |(o k 0 : ℝ) - o k 1| / 2 = m := hq.m_eq k
  have hn : |(o k 2 : ℝ) - o k 3| / 2 = dn / 2 := hq.n_eq k
  have e1 : cX (S k) q * kk (S k) = ((q.1 : ℝ) + q.2) / 2 + 1 := by unfold cX; field_simp
  have e2 : cY (S k) q * kk (S k) = ((q.2 : ℝ) - q.1) / 2 := by unfold cY; field_simp
  dsimp only at s1 s2 s3'
  have f1 := mul_le_mul_of_nonneg_right s1 hK0.le
  have f2 := mul_le_mul_of_nonneg_right s2 hK0.le
  have f3 := mul_le_mul_of_nonneg_right s3'.1 hK0.le
  have f4 := mul_le_mul_of_nonneg_right s3'.2 hK0.le
  rw [e1] at f1 f2
  rw [e2] at f3 f4
  have hl1 := le_abs_self (lam : ℝ); have hl0 := abs_nonneg (lam : ℝ)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg dn
  have m1 := abs_le.1 (show |(o k 0 : ℝ) - o k 1| ≤ 2 * m by linarith)
  have n1 := abs_le.1 (show |(o k 2 : ℝ) - o k 3| ≤ dn by linarith)
  unfold pairSum at h1' hb
  have r1 : (o k 0 : ℝ) - o k 1 ≤ q.1 := by linarith
  have r2 : (o k 1 : ℝ) - o k 0 ≤ q.1 := by linarith
  have r3 : (q.1 : ℝ) ≤ o k 0 + o k 1 := by linarith
  have r4 : (o k 2 : ℝ) - o k 3 ≤ q.2 := by linarith
  have r5 : (o k 3 : ℝ) - o k 2 ≤ q.2 := by linarith
  have r6 : (q.2 : ℝ) ≤ o k 2 + o k 3 := by linarith
  have r7 : (q.1 : ℝ) - q.2 ≤ S k := by linarith
  have r8 : (q.2 : ℝ) - q.1 ≤ S k := by linarith
  have r9 : (S k : ℝ) ≤ q.1 + q.2 := by linarith
  exact mem_gridSite.2 ⟨⟨by exact_mod_cast r1, by exact_mod_cast r2, by exact_mod_cast r3, p1⟩, ⟨by exact_mod_cast r4, by exact_mod_cast r5, by exact_mod_cast r6, p2⟩,
    by exact_mod_cast r7, by exact_mod_cast r8, by exact_mod_cast r9, p3⟩

/-- The scaled and shifted `Q` on samples. -/
noncomputable def qSc (S : ℕ) (o : Fin 4 → ℕ) (m n : ℝ) (ψ : ℝ × ℝ → ℝ) (p : ℤ × ℤ) : ℝ :=
  8 / pairSum (o 0) (o 1) ^ 2 * Grid.qOp S (o 0) (o 1) (o 2) (o 3) (samp S ψ) p - sh (kk S) (pairSum (o 0) (o 1)) (pairSum (o 2) (o 3)) m n * samp S ψ p

/-- **Consistency of `Q`.** -/
theorem consistency (hc : 0 < c) (h : Grids m dn lam c S o) {ψ p1 p11 p2 p22 : ℝ × ℝ → ℝ} (hj : Jet ψ p1 p11 p2 p22) {δ X : ℝ} (hs : Core ψ δ X) {q₀ q₁ : H}
    (h0 : q₀ =ᵐ[volume.restrict strip] fun x => √(Real.sinh x.1 * Real.sin x.2) * ψ (Real.cosh x.1, Real.cos x.2))
    (h1 : q₁ =ᵐ[volume.restrict strip] fun x => √(Real.sinh x.1 * Real.sin x.2) * dLim m (dn / 2) lam c ψ p1 p11 p2 p22 (Real.cosh x.1, Real.cos x.2)) {ε : ℕ} (hε : ε ≤ 1) :
    Tendsto (fun k => stepCls (S k) (gr (S k) (o k)) (decide (ε = 1)) (samp (S k) ψ)) atTop (𝓝 q₀) ∧
      Tendsto (fun k => stepCls (S k) (gr (S k) (o k)) (decide (ε = 1)) (qSc (S k) (o k) m (dn / 2) ψ)) atTop (𝓝 q₁) := by
  obtain ⟨hp, hm, hn⟩ := par_of_grids hc h
  constructor
  · obtain ⟨B, hB⟩ : ∃ B, ∀ z, |ψ z| ≤ B := by
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (1 : ℝ) X ×ˢ Set.Icc (-1 : ℝ) 1)).exists_bound_of_continuousOn hj.c0.continuousOn
      refine ⟨max B 0, fun z => ?_⟩
      by_cases hz : ψ z = 0
      · rw [hz, abs_zero]; exact le_max_right _ _
      · obtain ⟨s1, s2, s3⟩ := hs.supp z hz
        have := hs.δ0
        have s3' := abs_le.1 s3
        exact (hB z ⟨⟨by linarith, s2⟩, ⟨by linarith, by linarith⟩⟩).trans (le_max_left _ _)
    exact step_lim hc h hε (g := fun _ => ψ) (B := B) (X := X) (Eventually.of_forall fun k p _ _ => rfl)
      (fun x y x₀ y₀ _ _ hx hy => (hj.c0.tendsto (x₀, y₀)).comp (hx.prodMk_nhds hy)) (Eventually.of_forall fun k z => ⟨hB z, fun hz => (hs.supp z hz).2.1⟩) h0
  · obtain ⟨B, hB⟩ := dOp_bd (m := m) (n := dn / 2) hp hj hs
    refine step_lim hc h hε (g := fun k z => dOp (kk (S k)) (pairSum (o k 0) (o k 1)) (pairSum (o k 2) (o k 3)) m (dn / 2) ψ z.1 z.2)
      (g₀ := dLim m (dn / 2) lam c ψ p1 p11 p2 p22) (B := B) (X := X + 2) ?_ (fun x y x₀ y₀ hx₀ hy₀ hx hy => dOp_lim hp hx hy hx₀ hy₀ hj) hB h1
    filter_upwards [site_ev hc h hs] with k hk p hpk _
    have := qOp_samp ψ hpk fun q hq hne => hk q (by have := mem_gridSite.1 hpk; rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
      (by have := mem_gridSite.1 hpk; rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
      (by have := mem_gridSite.1 hpk; rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> omega) hne
    rw [hm, hn] at this
    exact this

end Separation.Cons

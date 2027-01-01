/-
"The Spectrum on the Half-Strip" (`strip.tex`), Corollary 8.2: grids with `c_a` near a given `c` in a window, and the passage to the minimum.
-/
import HalfStrip.Main

namespace HalfStrip

open Set VolumeGap Filter Topology

theorem pairSum_self (o : ℕ) : pairSum o o = (o : ℝ) + 1 := by unfold pairSum; ring

theorem ratio_self (S o : ℕ) : ratio S o o = ((S : ℝ) + 1) / 2 / √((o : ℝ) + 1) := by rw [ratio, pairSum_self]

theorem sqrt_tendsto : Tendsto (fun o : ℕ => √((o : ℝ) + 1)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- The spins `(o, o)`, `(o₄, o₄ + 1)` with the shift `λ`. -/
theorem exists_halfStep {lam : ℤ} (hl : Odd lam) {o : ℕ} (ho : |lam| + 2 ≤ o) {S : ℕ} (hS : Odd S) :
    ∃ o₄ : ℕ, IsHalfStep lam S o o o₄ (o₄ + 1) := by
  obtain ⟨k, rfl⟩ := hl
  obtain ⟨r, rfl⟩ := hS
  have h1 := le_abs_self (2 * k + 1)
  have h2 := neg_abs_le (2 * k + 1)
  refine ⟨((o : ℤ) - k - 1).toNat, ⟨⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, ?_, ?_, by omega⟩, rfl, rfl⟩⟩
  · simp
  · rw [show ((((o : ℤ) - k - 1).toNat : ℕ) : ℤ) - (((o : ℤ) - k - 1).toNat + 1 : ℕ) = -1 by omega]; rfl

/-- In a window `[u, v]` there are common spins with `K / √a` close to a given `c`. -/
theorem exists_spin {u v c η : ℝ} (hu : 0 < u) (huv : u < v) (hc : c ∈ Icc u v) (hη : 0 < η) :
    ∀ᶠ o : ℕ in atTop, ∃ S : ℕ, Odd S ∧ ratio S o o ∈ Icc u v ∧ |ratio S o o - c| ≤ η := by
  filter_upwards [sqrt_tendsto.eventually_ge_atTop (1 / u), sqrt_tendsto.eventually_ge_atTop (1 / (v - u)),
    sqrt_tendsto.eventually_ge_atTop (1 / η), sqrt_tendsto.eventually_gt_atTop 0] with o h1 h2 h3 h0
  set r := √((o : ℝ) + 1)
  rw [div_le_iff₀ hu] at h1
  rw [div_le_iff₀ (sub_pos.2 huv)] at h2
  rw [div_le_iff₀ hη] at h3
  have hcr : 0 ≤ c * r := mul_nonneg (hu.le.trans hc.1) h0.le
  have h4 := Nat.floor_le hcr
  have h5 := Nat.lt_floor_add_one (c * r)
  have h6 := mul_le_mul_of_nonneg_right hc.1 h0.le
  have h7 := mul_le_mul_of_nonneg_right hc.2 h0.le
  obtain ⟨K, hK, a1, a2, a3, a4⟩ : ∃ K : ℕ, 1 ≤ K ∧ u * r ≤ K ∧ (K : ℝ) ≤ v * r ∧ (K : ℝ) ≤ c * r + 1 ∧ c * r - 1 ≤ K := by
    by_cases h : u * r ≤ ⌊c * r⌋₊
    · refine ⟨⌊c * r⌋₊, ?_, h, h4.trans h7, by linarith, by linarith⟩
      have : (1 : ℝ) ≤ ⌊c * r⌋₊ := by linarith
      exact_mod_cast this
    · refine ⟨⌊c * r⌋₊ + 1, by omega, ?_, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  have e : ratio (2 * K - 1) o o = K / r := by
    rw [ratio_self, Nat.cast_sub (by omega)]
    push_cast
    congr 1; ring
  refine ⟨2 * K - 1, ⟨K - 1, by omega⟩, ?_, ?_⟩ <;> rw [e]
  · exact ⟨(le_div_iff₀ h0).2 a1, (div_le_iff₀ h0).2 a2⟩
  · rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add, div_le_iff₀ h0, ← sub_le_iff_le_add', le_div_iff₀ h0]
    constructor <;> nlinarith

/-- The abstract passage to the minimum: `val` on the finite parameter sets `A o`, close to `lim` on `Λ × [u, v]`. -/
theorem minimum_aux {P : Type*} {Λ : Finset ℤ} (hΛ : Λ.Nonempty) {u v : ℝ} (huv : u < v) {L : ℤ → ℝ → ℝ}
    (hL : ∀ lam ∈ Λ, ContinuousOn (L lam) (Icc u v)) {A : ℕ → Set P} (hfin : ∀ o, (A o).Finite) {val : ℕ → P → ℝ} {sh : P → ℤ} {rat : ℕ → P → ℝ}
    (hA : ∀ o, ∀ p ∈ A o, sh p ∈ Λ ∧ rat o p ∈ Icc u v)
    (hval : ∀ ε > 0, ∀ᶠ o in atTop, ∀ p ∈ A o, |val o p - L (sh p) (rat o p)| ≤ ε)
    (hex : ∀ lam ∈ Λ, ∀ c ∈ Icc u v, ∀ η > 0, ∀ᶠ o in atTop, ∃ p ∈ A o, sh p = lam ∧ |rat o p - c| ≤ η) :
    ∃ μ : ℝ, IsLeast {y | ∃ lam ∈ Λ, ∃ c ∈ Icc u v, y = L lam c} μ ∧ (∀ᶠ o in atTop, IsLeast (val o '' A o) (sInf (val o '' A o))) ∧
      Tendsto (fun o => sInf (val o '' A o)) atTop (𝓝 μ) ∧
      ∀ (o : ℕ → ℕ) (p : ℕ → P), Tendsto o atTop atTop → (∀ k, p k ∈ A (o k)) → (∀ k, val (o k) (p k) = sInf (val (o k) '' A (o k))) →
        ∀ (lam' : ℤ) (c' : ℝ), MapClusterPt (lam', c') atTop (fun k => (sh (p k), rat (o k) (p k))) →
          lam' ∈ Λ ∧ c' ∈ Icc u v ∧ L lam' c' = μ := by
  have hset : {y | ∃ lam ∈ Λ, ∃ c ∈ Icc u v, y = L lam c} = ⋃ lam ∈ Λ, L lam '' Icc u v := by
    ext y; simp only [mem_ofPred_eq, mem_iUnion, mem_image, exists_prop, eq_comm]
  obtain ⟨lam₁, hlam₁⟩ := hΛ
  have hcomp : IsCompact {y | ∃ lam ∈ Λ, ∃ c ∈ Icc u v, y = L lam c} := by
    rw [hset]; exact Λ.isCompact_biUnion fun lam h => isCompact_Icc.image_of_continuousOn (hL lam h)
  obtain ⟨μ, hμ⟩ := hcomp.exists_isLeast ⟨_, lam₁, hlam₁, u, left_mem_Icc.2 huv.le, rfl⟩
  have hleast : ∀ o, (A o).Nonempty → IsLeast (val o '' A o) (sInf (val o '' A o)) := fun o h =>
    ⟨(h.image _).csInf_mem ((hfin o).image _), fun y hy => csInf_le ((hfin o).image _).bddBelow hy⟩
  have hne : ∀ᶠ o in atTop, (A o).Nonempty :=
    (hex lam₁ hlam₁ u (left_mem_Icc.2 huv.le) 1 one_pos).mono fun o ⟨p, hp, _⟩ => ⟨p, hp⟩
  have hlim : Tendsto (fun o => sInf (val o '' A o)) atTop (𝓝 μ) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨lam₀, h0, c₀, hc₀, he⟩ := hμ.1
    obtain ⟨η, hη, hcont⟩ := Metric.continuousOn_iff.1 (hL lam₀ h0) c₀ hc₀ (ε / 4) (by linarith)
    filter_upwards [hne, hval (ε / 4) (by linarith), hex lam₀ h0 c₀ hc₀ (η / 2) (half_pos hη)] with o h1 h2 h3
    obtain ⟨p, hp, h4, h5⟩ := h3
    have h6 := hcont (rat o p) (hA o p hp).2 (by rw [Real.dist_eq]; linarith)
    have h7 := h2 p hp
    rw [h4] at h7
    rw [Real.dist_eq, ← he] at h6
    have h8 := (hleast o h1).2 ⟨p, hp, rfl⟩
    obtain ⟨p', hp', h9⟩ := (hleast o h1).1
    have h10 := h2 p' hp'
    have h11 := hμ.2 ⟨sh p', (hA o p' hp').1, rat o p', (hA o p' hp').2, rfl⟩
    rw [← h9] at h8 ⊢
    rw [Real.dist_eq, abs_lt]
    rw [abs_le] at h7 h10
    rw [abs_lt] at h6
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h10.1, h10.2]
  refine ⟨μ, hμ, hne.mono hleast, hlim, fun o p ho hp hmin lam' c' hcl => ?_⟩
  have hfreq : ∀ η > 0, ∃ᶠ k in atTop, sh (p k) = lam' ∧ |rat (o k) (p k) - c'| < η := fun η hη => by
    have h1 : ({lam'} : Set ℤ) ×ˢ Metric.ball c' η ∈ 𝓝 (lam', c') := prod_mem_nhds (by simp) (Metric.ball_mem_nhds _ hη)
    refine (mapClusterPt_iff_frequently.1 hcl _ h1).mono fun k hk => ⟨hk.1, ?_⟩
    simpa [Real.dist_eq] using hk.2
  have hc' : c' ∈ Icc u v := by
    refine isClosed_Icc.closure_subset (Metric.mem_closure_iff.2 fun η hη => ?_)
    obtain ⟨k, -, h2⟩ := (hfreq η hη).exists
    exact ⟨_, (hA _ _ (hp k)).2, by rwa [dist_comm, Real.dist_eq]⟩
  have hlam' : lam' ∈ Λ := by
    obtain ⟨k, h1, -⟩ := (hfreq 1 one_pos).exists
    exact h1 ▸ (hA _ _ (hp k)).1
  refine ⟨hlam', hc', ?_⟩
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  obtain ⟨η, hη, hcont⟩ := Metric.continuousOn_iff.1 (hL lam' hlam') c' hc' (ε / 3) (by linarith)
  have h1 := (hlim.comp ho).eventually (Metric.closedBall_mem_nhds μ (show 0 < ε / 3 by linarith))
  obtain ⟨k, ⟨h2, h3⟩, h4, h5⟩ := ((hfreq η hη).and_eventually (h1.and (ho.eventually (hval (ε / 3) (by linarith))))).exists
  have h6 := h5 (p k) (hp k)
  have h7 := hcont _ (hA _ _ (hp k)).2 (by rwa [Real.dist_eq])
  rw [h2, hmin k] at h6
  simp only [Function.comp_apply, Real.dist_eq] at h4
  rw [Real.dist_eq] at h7
  rw [abs_le] at h4 h6 ⊢
  rw [abs_lt] at h7
  constructor <;> linarith [h4.1, h4.2, h6.1, h6.2, h7.1, h7.2]

end HalfStrip

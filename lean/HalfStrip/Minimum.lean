/-
"The Spectrum on the Half-Strip" (`strip.tex`): the limit in display (5) and Corollary 8.2, the minimum over a window of `c` and finitely many
shifts `λ`.
-/
import HalfStrip.MinimumProof

namespace HalfStrip

open Set VolumeGap Filter Topology

/-! ### FROZEN definitions -/

/-- `q₁ / (J √B)`. -/
noncomputable def finiteValue (S o₂ o₃ o₄ o₅ : ℕ) : ℝ :=
  level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) 0 / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2))

/-- `(2√2 / c) σ₁(c, λ)`. -/
noncomputable def limitValue (lam : ℤ) (c : ℝ) : ℝ := 2 * √2 / c * familySigma lam c 0

/-- The parameters at the doubled spin `o = 2j`: a shift `λ ∈ Λ` and a common spin with `u ≤ K/√a ≤ v`. The outer spins are `(o, o)` and
`(o₄, o₄ + 1)`. -/
def IsParameter (Λ : Finset ℤ) (u v : ℝ) (o : ℕ) (lam : ℤ) (S o₄ : ℕ) : Prop :=
  lam ∈ Λ ∧ IsHalfStep lam S o o o₄ (o₄ + 1) ∧ ratio S o o ∈ Icc u v

/-- The values that Corollary 8.2 minimises. -/
def valueSet (Λ : Finset ℤ) (u v : ℝ) (o : ℕ) : Set ℝ :=
  {y | ∃ (lam : ℤ) (S o₄ : ℕ), IsParameter Λ u v o lam S o₄ ∧ y = finiteValue S o o o₄ (o₄ + 1)}

/-! ### FROZEN statements -/

/-- Display (5), the limit: for `λ = 1`, with the outer spins `(j, j)`, `(j - 1/2, j)`, `o = 2j`, and `J ~ 2√j`,
`q₁ / (J√j) → 2 σ₁(√2, 1)`. The bound `2 σ₁(√2, 1) < 3.09` is `family_number`. -/
theorem family_limit {S o : ℕ → ℕ} (hS : ∀ k, Odd (S k)) (ho : Tendsto o atTop atTop)
    (hJ : Tendsto (fun k => ((S k : ℝ) / 2) / (2 * √((o k : ℝ) / 2))) atTop (𝓝 1)) :
    Tendsto (fun k => level (gridMatrix 2 2 (S k) (o k) (o k) (o k - 1) (o k)) 0 / ((S k : ℝ) / 2 * √((o k : ℝ) / 2))) atTop
      (𝓝 (2 * familySigma 1 (√2) 0)) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have ho' : Tendsto (fun k => (o k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ho
  have hrat : Tendsto (fun k => ratio (S k) (o k) (o k)) atTop (𝓝 (√2)) := by
    have e1 : Tendsto (fun k => (o k : ℝ) / ((o k : ℝ) + 1)) atTop (𝓝 1) := by
      have h3 := ((tendsto_atTop_add_const_right _ (1 : ℝ) ho').inv_tendsto_atTop).const_sub 1
      rw [sub_zero] at h3
      refine h3.congr fun k => ?_
      have : (o k : ℝ) + 1 ≠ 0 := by positivity
      simp only [Pi.inv_apply]; field_simp; ring
    have e2 : Tendsto (fun k => √(2 * ((o k : ℝ) / ((o k : ℝ) + 1)))) atTop (𝓝 (√2)) := by
      simpa using (e1.const_mul 2).sqrt
    have e3 : Tendsto (fun k => 1 / 2 / √((o k : ℝ) + 1)) atTop (𝓝 0) := (sqrt_tendsto.comp ho).const_div_atTop _
    have e4 := (hJ.mul e2).add e3
    rw [one_mul, add_zero] at e4
    refine e4.congr' ?_
    filter_upwards [ho'.eventually_gt_atTop 0] with k hk
    have h5 : √(2 * ((o k : ℝ) / ((o k : ℝ) + 1))) = 2 * √((o k : ℝ) / 2) / √((o k : ℝ) + 1) := by
      rw [show 2 * ((o k : ℝ) / ((o k : ℝ) + 1)) = 2 ^ 2 * ((o k : ℝ) / 2) / ((o k : ℝ) + 1) by ring, Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
    have h6 : (0 : ℝ) < √((o k : ℝ) / 2) := Real.sqrt_pos.2 (by positivity)
    have h7 : (0 : ℝ) < √((o k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    rw [ratio_self, h5]
    field_simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, a₀, h⟩ := family_levels_limit (lam := 1) odd_one h2 0 (half_pos hε)
  filter_upwards [hrat.eventually (Metric.closedBall_mem_nhds _ hδ), ho'.eventually_ge_atTop a₀, ho.eventually_ge_atTop 2] with k h3 h4 h5
  have hf : IsHalfStep 1 (S k) (o k) (o k) (o k - 1) (o k) := by
    obtain ⟨r, hr⟩ := hS k
    refine ⟨⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, by simp, ?_, by omega⟩, rfl, by omega⟩
    rw [show ((o k - 1 : ℕ) : ℤ) - o k = -1 by omega]; rfl
  have h6 := (h _ _ _ _ _ hf (by rw [pairSum_self]; linarith) (by simpa [Real.dist_eq] using h3)).2
  have h7 : secondSmallest (o k) (o k) (o k - 1) (o k) = o k := by
    unfold secondSmallest
    have hp : [o k, o k, o k - 1, o k].mergeSort (· ≤ ·) = [o k - 1, o k, o k, o k] := by
      refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ ?_ ?_
      · refine (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b)) (fun a b c h1 h2 => ?_) (fun a b => ?_) _).imp fun h => by simpa using h
        · exact decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2))
        · rcases le_total a b with h | h <;> simp [h]
      · simp
      · exact (List.mergeSort_perm _ _).trans (by
          exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
    rw [hp]; rfl
  rw [h7, Int.cast_one, mul_div_assoc, div_self h2.ne', mul_one] at h6
  rw [Real.dist_eq]
  exact h6.trans_lt (half_lt_self hε)

/-- **Corollary 8.2**: the minima of `q₁ / (J√B)` over `λ ∈ Λ` and `u ≤ K/√a ≤ v` are attained for large `j` and converge to the minimum of
`(2√2 / c) σ₁(c, λ)`, and every accumulation point of minimising parameters is a minimiser of the limit. -/
theorem family_minimum {Λ : Finset ℤ} (hΛ : Λ.Nonempty) (hodd : ∀ lam ∈ Λ, Odd lam) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ μ : ℝ, IsLeast {y | ∃ lam ∈ Λ, ∃ c ∈ Icc u v, y = limitValue lam c} μ ∧
      (∀ᶠ o in atTop, IsLeast (valueSet Λ u v o) (sInf (valueSet Λ u v o))) ∧
      Tendsto (fun o => sInf (valueSet Λ u v o)) atTop (𝓝 μ) ∧
      ∀ (o : ℕ → ℕ) (lam : ℕ → ℤ) (S o₄ : ℕ → ℕ), Tendsto o atTop atTop → (∀ k, IsParameter Λ u v (o k) (lam k) (S k) (o₄ k)) →
        (∀ k, finiteValue (S k) (o k) (o k) (o₄ k) (o₄ k + 1) = sInf (valueSet Λ u v (o k))) →
          ∀ (lam' : ℤ) (c' : ℝ), MapClusterPt (lam', c') atTop (fun k => (lam k, ratio (S k) (o k) (o k))) →
            lam' ∈ Λ ∧ c' ∈ Icc u v ∧ limitValue lam' c' = μ := by
  -- the parameters `(λ, S, o₄)`
  let A : ℕ → Set (ℤ × ℕ × ℕ) := fun o => {p | IsParameter Λ u v o p.1 p.2.1 p.2.2}
  have himg : ∀ o, valueSet Λ u v o = (fun p : ℤ × ℕ × ℕ => finiteValue p.2.1 o o p.2.2 (p.2.2 + 1)) '' A o := fun o => by
    ext y
    constructor
    · rintro ⟨lam, S, o₄, h, rfl⟩; exact ⟨(lam, S, o₄), h, rfl⟩
    · rintro ⟨p, h, rfl⟩; exact ⟨p.1, p.2.1, p.2.2, h, rfl⟩
  have hsub : Icc u v ⊆ Ioi 0 := fun x hx => hu.trans_le hx.1
  have hL : ∀ lam ∈ Λ, ContinuousOn (limitValue lam) (Icc u v) := fun lam h =>
    (continuousOn_const.div continuousOn_id fun x hx => (hsub hx).ne').mul ((familySigma_continuous (hodd lam h) 0).mono hsub)
  have hfin : ∀ o, (A o).Finite := fun o => by
    obtain ⟨B, hB⟩ := exists_nat_ge (2 * (v * √((o : ℝ) + 1)))
    obtain ⟨M, hM⟩ := (Λ.image fun lam => lam.natAbs).bddAbove
    refine ((Λ.finite_toSet).prod ((finite_le_nat B).prod (finite_le_nat (2 * o + M)))).subset ?_
    rintro ⟨lam, S, o₄⟩ ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, ?_⟩
    · have h4 := h3.2
      rw [ratio_self, div_le_iff₀ (by positivity)] at h4
      have h5 : (S : ℝ) ≤ B := by linarith
      exact_mod_cast h5
    · have h4 : lam.natAbs ≤ M := hM (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h1))
      have h5 : (o : ℤ) + o - (o₄ + (o₄ + 1 : ℕ)) = lam := h2.1.2.2.2.2
      change o₄ ≤ 2 * o + M
      omega
  have hval : ∀ ε > 0, ∀ᶠ o in atTop, ∀ p ∈ A o, |finiteValue p.2.1 o o p.2.2 (p.2.2 + 1) - limitValue p.1 (ratio p.2.1 o o)| ≤ ε := fun ε hε => by
    have h1 : ∀ lam ∈ Λ, ∀ᶠ o : ℕ in atTop, ∀ p ∈ A o, p.1 = lam →
        |finiteValue p.2.1 o o p.2.2 (p.2.2 + 1) - limitValue p.1 (ratio p.2.1 o o)| ≤ ε := fun lam h => by
      obtain ⟨a₀, h2⟩ := family_levels_uniform (c₁ := v) (hodd lam h) hu 0 hε
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a₀] with o ho p hp he
      obtain ⟨h3, h4, h5⟩ := hp
      rw [he] at h4 ⊢
      exact (h2 _ _ _ _ _ h4 (by rw [pairSum_self]; linarith) h5).2
    filter_upwards [(Finset.eventually_all Λ).2 h1] with o ho p hp using ho p.1 hp.1 p hp rfl
  have hex : ∀ lam ∈ Λ, ∀ c ∈ Icc u v, ∀ η > 0, ∀ᶠ o in atTop, ∃ p ∈ A o, p.1 = lam ∧ |ratio p.2.1 o o - c| ≤ η := fun lam h c hc η hη => by
    filter_upwards [exists_spin hu huv hc hη, eventually_ge_atTop (lam.natAbs + 2)] with o ⟨S, h1, h2, h3⟩ h4
    obtain ⟨o₄, h5⟩ := exists_halfStep (hodd lam h) (o := o) (by rw [Int.abs_eq_natAbs]; omega) h1
    exact ⟨(lam, S, o₄), ⟨h, h5, h2⟩, rfl, h3⟩
  obtain ⟨μ, h1, h2, h3, h4⟩ := minimum_aux hΛ huv hL hfin (fun o p hp => ⟨hp.1, hp.2.2⟩) hval hex
  simp only [himg]
  exact ⟨μ, h1, h2, h3, fun o lam S o₄ ho hp hmin lam' c' hcl => h4 o (fun k => (lam k, S k, o₄ k)) ho hp hmin lam' c' hcl⟩

end HalfStrip

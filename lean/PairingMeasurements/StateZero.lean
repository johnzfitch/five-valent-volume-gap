/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.1 at first order for the sum of the first two pairs: `d_zero_state`, for every order of the outer spins.
-/
import PairingMeasurements.StateInv
import PairingMeasurements.StateGrid
import ThreePairings.WordScale

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip Form PairingMeasurements.StateTurn
open PairingMeasurements.Wave (ew Par)

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- **The exchange of the edges 1 and 3.** -/
theorem near_rev (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {i : ℕ} (h : NearState S (d ∘ Equiv.swap 0 2) i) : NearState S d i := by
  have hev' := even_comp (Equiv.swap 0 2) hev
  obtain ⟨C₅, hC₅, hE⟩ := energy_state hS hev' h
  obtain ⟨θ, C₁, A, hθ, hθ1, hC₁, hA, h⟩ := h
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  have hLL : ∀ b, bigL (d ∘ Equiv.swap 0 2) b = bigL d b := fun b => congrArg Real.log (bigM_comp d _ b)
  have key : ∀ H ∈ sectors S, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ m : Model S d b H, ∃ (t : ℝ) (c : ℂ),
      |t| * bigL d b ≤ A ∧ Near (spins S d b) 1 2 (dat _ _ _ _ m.F) m.e (θ / 6) (scl b) (C / √(bigL d b)) t c (pr (spins S d b) (yy d b H) ψ) := fun H hH => by
    obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, -, hmod⟩ := model_par hev hH
    obtain ⟨al', be', Δ', C₀', hbe', hΔ', hC₀', -, hmod'⟩ := model_par hev' hH
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (d ∘ Equiv.swap 0 2) 0 + (d ∘ Equiv.swap 0 2) 1 + (d ∘ Equiv.swap 0 2) 2 + (d ∘ Equiv.swap 0 2) 3 := ⟨_, rfl⟩
    obtain ⟨C₂, n₁, hC₂, hcr⟩ := near_cross hθ hθ1 al' be' Δ' (C₀' + 2 * (T : ℕ)) A hbe' hΔ' (by positivity) hA
    obtain ⟨C, n₀, hC, hcar⟩ := near_carry al be be Δ A 3 hbe hbe hA (by norm_num)
    refine ⟨C * (C₂ * (C₁ + C₅)), by positivity, ?_⟩
    filter_upwards [h, hE, hmod (max n₀ 1), hmod' (max n₁ 1), hL.eventually_ge_atTop 1, eventually_ge_atTop (8 * (2 + T))] with b hb hbE hm hm' hL1 hb8 ψ hψ m
    obtain ⟨p1, p2, -, -, p5⟩ := hm.2 m
    obtain ⟨m'⟩ := hm'.1
    obtain ⟨p1', p2', p3', p4', -⟩ := hm'.2 m'
    obtain ⟨U, hU, hlink⟩ : ∃ U, Carry (spins S d b) (spins S (d ∘ Equiv.swap 0 2) b) 2 3 (-1) U ∧
        ∀ v, toEuclideanLin (pairCas (spins S (d ∘ Equiv.swap 0 2) b) 1 2) (U v) = U (toEuclideanLin (pairCas (spins S d b) 2 3) v) := by
      rw [spins_comp]; exact exists_rev _
    have hst : IsState S (d ∘ Equiv.swap 0 2) b i (U ψ) := by
      have := carry_state hU (Or.inr rfl) (q := q S d b i) hψ
      unfold IsState; rw [q_comp]; exact this
    obtain ⟨t, c, ht, hN⟩ := hb (U ψ) hst H hH m'
    have hEn := hbE (U ψ) hst H hH
    rw [hLL] at ht hN hEn
    have hsz := size_near (S := S) (d ∘ Equiv.swap 0 2) hC₀' (by rw [← hT]; exact hb8) p4' ((le_max_right _ _).trans p2') p3'
    rw [← hT] at hsz
    obtain ⟨P, P', hP⟩ := model_pair m'
    have ht2 : |t| ≤ A := by nlinarith [abs_nonneg t]
    have hsL : 0 ≤ √(bigL d b) := Real.sqrt_nonneg _
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (C₁ + C₅) / √(bigL d b) := ⟨_, rfl⟩
    have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
    obtain ⟨c', -, hN'⟩ := hcr _ _ 1 2 3 _ _ P P' m'.e hP (by decide) p1' ((le_max_left _ _).trans p2') (scl b) hsz t ht2 δ c _ hδ0
      (near_mono hN (by rw [hδ]; exact div_le_div_of_nonneg_right (by linarith) hsL))
      (fun k hk => (hEn k hk).trans (mul_le_mul_of_nonneg_right (by rw [hδ]; exact div_le_div_of_nonneg_right (by linarith) hsL) (Real.exp_pos _).le))
    have hF' := hP.dual.frame
    have hF := m.he
    have hDD : dat _ _ _ _ m'.F' = dat _ _ _ _ m.F := rfl
    have hsec : pr (spins S (d ∘ Equiv.swap 0 2) b) (yy (d ∘ Equiv.swap 0 2) b H) (U ψ) = U (pr (spins S d b) (yy d b H) ψ) := hU.sec _ ψ
    rw [hsec] at hN'
    rw [hDD] at hN' hF'
    generalize dualF (dat _ _ _ _ m'.F) P m'.e = e' at *
    generalize dat _ _ _ _ m.F = D at *
    obtain ⟨u, hu, hue⟩ := carry_basis (by decide) hU hF hF' rfl rfl (fun j hj => by
      have h1 : pairCas (spins S (d ∘ Equiv.swap 0 2) b) 1 2 *ᵥ (U (WithLp.toLp 2 (m.e (j + 1)))).ofLp = (U (toEuclideanLin (pairCas (spins S d b) 2 3) (WithLp.toLp 2 (m.e (j + 1))))).ofLp := congrArg WithLp.ofLp (hlink _)
      rw [h1, hU.dot]; rfl)
    obtain ⟨c₂, hc₂⟩ := hcar _ _ _ _ 1 2 2 3 D D _ _ m.e e' U u hF hF' p1 p1 rfl ((le_max_left _ _).trans p2) hU.norm (fun f v => hU.one _ v) hu hue (θ / 6) (scl b) (C₂ * δ) (-t) c' _ (by positivity) (by linarith) (scl_nonneg b)
      (by positivity) (scl_exp p5 ((le_max_right _ _).trans p2)) (by rw [abs_neg]; exact ht2) hN'
    refine ⟨-t, c₂, by rw [abs_neg]; exact ht, ?_⟩
    have e1 : C * (C₂ * (C₁ + C₅)) / √(bigL d b) = C * (C₂ * δ) := by rw [hδ]; ring
    rw [e1]; exact hc₂
  choose! C hC hk using key
  refine ⟨θ / 6, ∑ H ∈ sectors S, C H, A, by positivity, by linarith, sum_nonneg hC, hA, ?_⟩
  filter_upwards [(eventually_all_finset _).2 hk] with b hb ψ hψ H hH m
  obtain ⟨t, c, h1, h2⟩ := hb H hH ψ hψ m
  exact ⟨t, c, h1, near_mono h2 (div_le_div_of_nonneg_right (single_le_sum hC hH) (Real.sqrt_nonneg _))⟩

/-- The states in a good order. -/
lemma near_good (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) (h : d 0 % 2 = d 1 % 2 ∨ S % 2 = 1) (i : ℕ) : NearState S d i := by
  obtain ⟨r, hr⟩ := hev
  have hev : Even (S + d 0 + d 1 + d 2 + d 3) := ⟨r, hr⟩
  have A1 : ∀ x y : ℕ, |(x : ℤ) - y| = ((max x y - min x y : ℕ) : ℤ) := fun x y => by
    rcases le_total x y with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by omega)]; omega
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by omega)]; omega
  obtain ⟨u, hu⟩ : ∃ u, u = max (d 0) (d 1) - min (d 0) (d 1) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = max (d 2) (d 3) - min (d 2) (d 3) := ⟨_, rfl⟩
  have hu2 : u % 2 = (d 0 + d 1) % 2 := by rcases le_total (d 0) (d 1) with h | h <;> simp only [max_eq_left h, max_eq_right h, min_eq_left h, min_eq_right h] at hu <;> omega
  have hv2 : v % 2 = (d 2 + d 3) % 2 := by rcases le_total (d 2) (d 3) with h | h <;> simp only [max_eq_left h, max_eq_right h, min_eq_left h, min_eq_right h] at hv <;> omega
  by_cases hc : u % 2 = 0 ∧ (v % 2 = 1 ∨ u ≤ v)
  · refine start_near hS hev (start_grid (m := u / 2) (dn := v) (lam := (d 0 : ℤ) + d 1 - (d 2 + d 3)) hS (by omega) (by omega) (fun he => ?_) ⟨?_, ?_, rfl⟩ i)
    · obtain ⟨k, hk⟩ := he; omega
    · rw [A1, ← hu]; omega
    · rw [A1, ← hv]
  · refine start_near hS hev (start_swap (m := v / 2) (dn := u) (lam := (d 2 : ℤ) + d 3 - (d 0 + d 1)) hS (by omega) (by omega) (fun he => ?_) ⟨?_, ?_, rfl⟩ i)
    · obtain ⟨k, hk⟩ := he; omega
    · rw [A1, ← hv]; omega
    · rw [A1, ← hu]

/-- **The states are waves in the pair `(1, 2)` for every order of the outer spins.** -/
theorem near_all (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) (i : ℕ) : NearState S d i := by
  by_cases h0 : d 0 % 2 = d 1 % 2 ∨ S % 2 = 1
  · exact near_good hS hev h0 i
  · have first : ∀ d : Fin 4 → ℕ, Even (S + d 0 + d 1 + d 2 + d 3) → d 1 % 2 = d 2 % 2 → NearState S d i := fun d hev h =>
      near_rev hS hev (near_good (d := d ∘ Equiv.swap 0 2) hS (even_comp _ hev) (Or.inl (show d 2 % 2 = d 1 % 2 from h.symm)) i)
    by_cases h1 : d 1 % 2 = d 2 % 2
    · exact first d hev h1
    · exact near_swp hev (first (d ∘ Equiv.swap 0 1) (even_comp _ hev) (by change d 0 % 2 = d 2 % 2; omega))

/-- **The sum of the first two pairs at first order**, for every order of the outer spins. -/
theorem d_zero_state (hS : 0 < S) (d : Fin 4 → ℕ) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (i : ℕ) : DOrder S d i :=
  d_order hd (near_all hS hd i) (energy_state hS hd (near_all hS hd i))

end PairingMeasurements.StateSite

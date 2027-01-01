/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.2: the waves with their phase for every order of the outer spins (`ph_all`). The steps are those of `near_swp` and `near_rev`.
-/
import PairingMeasurements.StatePh
import PairingMeasurements.StateOne

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip Form PairingMeasurements.StateTurn
open PairingMeasurements.Wave (ew Par)

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- The exchange of the edges 1 and 2. -/
theorem ph_swp (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {i R : ℕ} {ϑ : ℝ} (h : NearPh S (d ∘ Equiv.swap 0 1) i R ϑ) : NearPh S d i R ϑ := by
  obtain ⟨θ, C₁, A, hθ, hθ1, hC₁, hA, h⟩ := h
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  have hLL : ∀ b, bigL (d ∘ Equiv.swap 0 1) b = bigL d b := fun b => congrArg Real.log (bigM_comp d _ b)
  have key : ∀ H ∈ sectors S, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ m : Model S d b H, ∃ (t : ℝ) (c : ℂ),
      |t| * bigL d b ≤ A ∧ Ph d b H R ϑ A t ∧ Near (spins S d b) 1 2 (dat _ _ _ _ m.F) m.e θ (scl b) (C / √(bigL d b)) t c (pr (spins S d b) (yy d b H) ψ) := fun H hH => by
    obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, -, hmod⟩ := model_par hev hH
    obtain ⟨_, _, _, _, -, -, -, -, hmod'⟩ := model_par (even_comp (Equiv.swap 0 1) hev) hH
    obtain ⟨C, n₀, hC, hcar⟩ := near_carry al be (-be) Δ A 3 hbe (by rw [abs_neg]; exact hbe) hA (by norm_num)
    refine ⟨C * C₁, by positivity, ?_⟩
    filter_upwards [h, hmod (max n₀ 1), hmod' 1, hL.eventually_ge_atTop 1] with b hb hm hm' hL1 ψ hψ m
    obtain ⟨p1, p2, -, -, p5⟩ := hm.2 m
    obtain ⟨m'⟩ := hm'.1
    obtain ⟨U, hU, hlink⟩ : ∃ U, Carry (spins S d b) (spins S (d ∘ Equiv.swap 0 1) b) 1 2 1 U ∧ ∀ (l c : ℝ) (v w : EuclideanSpace ℂ (SpinIndex (spins S d b))), 0 ≤ l → w ∈ invariantSpace (spins S d b) →
        pairCas (spins S d b) 1 2 *ᵥ v.ofLp = ((l * (l + 1) : ℝ) : ℂ) • v.ofLp → pairCas (spins S d b) 1 2 *ᵥ w.ofLp = (((l + 1) * (l + 1 + 1) : ℝ) : ℂ) • w.ofLp → pairCas (spins S d b) 0 4 *ᵥ w.ofLp = (c : ℂ) • w.ofLp →
          star v.ofLp ⬝ᵥ w.ofLp = 0 → star (U v).ofLp ⬝ᵥ (pairCas (spins S (d ∘ Equiv.swap 0 1) b) 2 3 *ᵥ (U w).ofLp) = star v.ofLp ⬝ᵥ (pairCas (spins S d b) 2 3 *ᵥ w.ofLp) := by
      rw [spins_comp]; exact exists_swp _
    have hst : IsState S (d ∘ Equiv.swap 0 1) b i (U ψ) := by
      have := carry_state hU (Or.inl rfl) (q := q S d b i) hψ
      unfold IsState; rw [q_comp]; exact this
    obtain ⟨t, c, ht, hp, hN⟩ := hb (U ψ) hst H hH m'
    replace hp : Ph d b H R ϑ A t := by unfold Ph at hp ⊢; rwa [hLL] at hp
    rw [hLL] at ht hN
    obtain ⟨s1, s2, s3, s4⟩ : (dat _ _ _ _ m'.F).n = (dat _ _ _ _ m.F).n ∧ (dat _ _ _ _ m'.F).al = (dat _ _ _ _ m.F).al ∧ (dat _ _ _ _ m'.F).C - (dat _ _ _ _ m'.F).A = (dat _ _ _ _ m.F).C - (dat _ _ _ _ m.F).A ∧
        (dat _ _ _ _ m'.F).be = -(dat _ _ _ _ m.F).be := dat_swap m.F m'.F
    have hF := m.he; have hF' : Frame (spins S (d ∘ Equiv.swap 0 1) b) (yy d b H) (pairCas _ 1 2) (pairCas _ 2 3) (dat _ _ _ _ m'.F) m'.e := m'.he
    have hN : Near (spins S (d ∘ Equiv.swap 0 1) b) 1 2 (dat _ _ _ _ m'.F) m'.e θ (scl b) (C₁ / √(bigL d b)) t c (U (pr (spins S d b) (yy d b H) ψ)) := by
      have : pr (spins S (d ∘ Equiv.swap 0 1) b) (yy d b H) (U ψ) = U (pr (spins S d b) (yy d b H) ψ) := hU.sec _ ψ
      rw [← this]; exact hN
    have hD' : Par al (-be) Δ (dat _ _ _ _ m'.F) := ⟨s2.trans p1.al, by rw [s4, p1.be], s3.trans p1.CA⟩
    generalize dat _ _ _ _ m.F = D at *
    generalize dat _ _ _ _ m'.F = D' at *
    obtain ⟨u, hu, hue⟩ := carry_basis (by decide) hU hF hF' s1 s2 (fun j hj => hlink (D.ell j) (rcas (yy d b H)) _ _ (D.ell_nonneg j) (by rw [mem_invariantSpace]; exact fun k => congrArg (WithLp.toLp 2) (hF.inv _ hj k))
      (hF.diag j (by omega)) (by have := hF.diag (j + 1) hj; rw [D.ell_succ] at this; exact this) (hF.sec _ hj) ((hF.orth j (by omega) (j + 1) hj).trans (ite_eq_right (by omega))))
    have ht2 : |t| ≤ A := by nlinarith [abs_nonneg t]
    obtain ⟨c₂, hc₂⟩ := hcar _ _ _ _ 1 2 1 2 D D' _ _ m.e m'.e U u hF hF' p1 hD' s1 ((le_max_left _ _).trans p2) hU.norm (fun f v => hU.one _ v) hu hue θ (scl b) (C₁ / √(bigL d b)) t c _ hθ.le hθ1 (scl_nonneg b)
      (by positivity) (scl_exp p5 ((le_max_right _ _).trans p2)) ht2 hN
    exact ⟨t, c₂, ht, hp, by rw [mul_div_assoc]; exact hc₂⟩
  choose! C hC hk using key
  refine ⟨θ, ∑ H ∈ sectors S, C H, A, hθ, hθ1, sum_nonneg hC, hA, ?_⟩
  filter_upwards [(eventually_all_finset _).2 hk] with b hb ψ hψ H hH m
  obtain ⟨t, c, h1, hp, h2⟩ := hb H hH ψ hψ m
  exact ⟨t, c, h1, hp, near_mono h2 (div_le_div_of_nonneg_right (single_le_sum hC hH) (Real.sqrt_nonneg _))⟩

/-- The exchange of the edges 1 and 3. -/
theorem ph_rev (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {i R : ℕ} {ϑ : ℝ} (h : NearPh S (d ∘ Equiv.swap 0 2) i R ϑ) : NearPh S d i R ϑ := by
  have hev' := even_comp (Equiv.swap 0 2) hev
  obtain ⟨C₅, hC₅, hE⟩ := energy_state hS hev' (near_all hS hev' i)
  obtain ⟨θ, C₁, A, hθ, hθ1, hC₁, hA, h⟩ := h
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  have hLL : ∀ b, bigL (d ∘ Equiv.swap 0 2) b = bigL d b := fun b => congrArg Real.log (bigM_comp d _ b)
  have key : ∀ H ∈ sectors S, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ m : Model S d b H, ∃ (t : ℝ) (c : ℂ),
      |t| * bigL d b ≤ A ∧ Ph d b H R ϑ A t ∧ Near (spins S d b) 1 2 (dat _ _ _ _ m.F) m.e (θ / 6) (scl b) (C / √(bigL d b)) t c (pr (spins S d b) (yy d b H) ψ) := fun H hH => by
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
    obtain ⟨t, c, ht, hp, hN⟩ := hb (U ψ) hst H hH m'
    replace hp : Ph d b H R ϑ A t := by unfold Ph at hp ⊢; rwa [hLL] at hp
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
    refine ⟨-t, c₂, by rw [abs_neg]; exact ht, by unfold Ph; rw [abs_neg]; exact hp, ?_⟩
    have e1 : C * (C₂ * (C₁ + C₅)) / √(bigL d b) = C * (C₂ * δ) := by rw [hδ]; ring
    rw [e1]; exact hc₂
  choose! C hC hk using key
  refine ⟨θ / 6, ∑ H ∈ sectors S, C H, A, by positivity, by linarith, sum_nonneg hC, hA, ?_⟩
  filter_upwards [(eventually_all_finset _).2 hk] with b hb ψ hψ H hH m
  obtain ⟨t, c, h1, hp, h2⟩ := hb H hH ψ hψ m
  exact ⟨t, c, h1, hp, near_mono h2 (div_le_div_of_nonneg_right (single_le_sum hC hH) (Real.sqrt_nonneg _))⟩

/-- **The waves in the two sectors of the record**, for every order of the outer spins. -/
theorem ph_all {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) : NearPh S d i r.1 (Real.pi * (r.2 + 1 - PhaseRule.delta m dn lam r.1 / 2)) := by
  obtain ⟨τ, h3, hev, h⟩ := good_order hp
  have hw : NearPh S (d ∘ τ) i r.1 (Real.pi * (r.2 + 1 - PhaseRule.delta m dn lam r.1 / 2)) := by
    obtain ⟨hS, -, hn, hmn, π, hπ⟩ := hp
    have hpar := (pattern_parity hπ).1
    refine start_ph hS hev hr.1.1 hr.1.2.1 hr.1.2.2 ?_
    rcases h with h | h
    · exact rec_grid hS hn hpar hmn h ((record_comp τ).2 hr)
    · exact rec_swap hS hn hpar hmn h ((record_comp τ).2 hr)
  have hS := hp.1
  have hd := hp.2.1
  have key : ∀ σ : Equiv.Perm (Fin 4), σ 3 = 3 → σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 0 1 * Equiv.swap 0 2 ∨ σ = Equiv.swap 0 2 * Equiv.swap 0 1 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 1 := by decide
  have e1 := even_comp (Equiv.swap 0 1) hd
  have e2 := even_comp (Equiv.swap 0 2) hd
  rcases key τ h3 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hw
  · exact ph_swp hd hw
  · exact ph_rev hS hd hw
  · exact ph_swp hd (ph_rev hS e1 hw)
  · exact ph_rev hS hd (ph_swp e2 hw)
  · exact ph_swp hd (ph_rev hS e1 (ph_swp (even_comp (Equiv.swap 0 2) e1) hw))

end PairingMeasurements.StateSite

/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: a state that is a wave in the pair `(1, 2)` has bounded energy in every band (`energy_state`).
-/
import PairingMeasurements.StateEnergyC
import ThreePairings.WordScale

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip Form

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- The norm of a state is small against the error times the spin. -/
lemma one_small (d : Fin 4 → ℕ) {b : ℕ} {C₁ E δ : ℝ} {T : ℕ} (hC₁ : 0 ≤ C₁) (hT : T = d 0 + d 1 + d 2 + d 3) (hEb : E = b + 1) (hL1 : 1 ≤ bigL d b) (hδ : δ = (C₁ + 1) / √(bigL d b)) : 1 ≤ δ ^ 2 * ((1 + T) * E ^ 2) := by
  have hT0 : (0 : ℝ) ≤ T := T.cast_nonneg
  have hE1 : 1 ≤ E := by rw [hEb]; linarith [b.cast_nonneg (α := ℝ)]
  have hsL : 0 < √(bigL d b) := Real.sqrt_pos.2 (by linarith)
  have h1 : bigL d b ≤ (1 + T) * E ^ 2 := by
    have h2 : bigM d b ≤ b + T + 1 := by
      have h3 : secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) ≤ b + T := by
        rcases HalfStrip.Op.secondSmallest_mem (b + d 0) (b + d 1) (b + d 2) (b + d 3) with h | h | h | h <;> rw [h] <;> omega
      unfold bigM
      have : ((secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) : ℕ) : ℝ) ≤ b + T := by exact_mod_cast h3
      linarith
    have h4 : 0 ≤ bigM d b := by unfold bigM; positivity
    have h5 := Real.log_le_self h4
    change Real.log (bigM d b) ≤ _
    nlinarith [mul_nonneg hT0 (by linarith : 0 ≤ E - 1), mul_nonneg hT0 (by nlinarith : 0 ≤ E ^ 2 - E)]
  have h2 : δ ^ 2 * bigL d b = (C₁ + 1) ^ 2 := by rw [hδ, div_pow, Real.sq_sqrt (by linarith)]; field_simp
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg δ)
  nlinarith

lemma root_le {l : ℝ} (hl : 0 ≤ l) : |√(l * (l + 1))| ≤ 1 + l := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_left (by linarith)]; nlinarith

/-- The energy of `V ψ` with the masses of the bands. -/
lemma energy_mass {a : Fin 5 → ℕ} {ψ : EuclideanSpace ℂ (SpinIndex a)} {X E N δ C₂ B : ℝ} {T : ℕ} (hX : 0 ≤ X) (hhigh : Real.log (1 + ((a 1 : ℝ) + a 2) / 2) ≤ X + 1) (hEd : E = Real.exp X) (hN0 : 0 ≤ N) (hδ0 : 0 ≤ δ)
    (hC₂ : 0 ≤ C₂) (hone : 1 ≤ δ ^ 2 * ((1 + T) * E ^ 2)) (hB0 : 0 ≤ B) (hB : B ≤ (1 + T) * E) (hfull : ∀ k : ℕ, ‖op a 1 2 (hat k) ψ‖ ≤ N * δ)
    (he : ‖op a 2 3 (fun l => √(l * (l + 1))) (op a 1 2 (fun l => l * (l + 1)) ψ)‖ ^ 2 ≤ C₂ * (B ^ 2 * (‖op a 1 2 (fun l => √(l * (l + 1))) ψ‖ ^ 2 + 1) + ‖op a 1 2 (fun l => l * (l + 1)) ψ‖ ^ 2)) :
    ‖op a 2 3 (fun l => √(l * (l + 1))) (op a 1 2 (fun l => l * (l + 1)) ψ)‖ ^ 2 ≤ C₂ * ((1 + T) ^ 2 * ((2 * Real.exp 4 * N) ^ 2 + (1 + T)) + (2 * Real.exp 8 * N) ^ 2) * (E ^ 4 * δ ^ 2) := by
  have hα := op_bands (by decide : (1 : Fin 5) ≠ 2) hX (by positivity) hhigh hfull le_rfl (g := fun l => √(l * (l + 1))) (fun l hl => by rw [pow_one]; exact root_le hl)
  have hν := op_bands (by decide : (1 : Fin 5) ≠ 2) hX (by positivity) hhigh hfull one_le_two (g := fun l => l * (l + 1)) (fun l hl => by rw [abs_of_nonneg (by positivity)]; nlinarith)
  have hE2 : Real.exp ((2 : ℕ) * X) = E ^ 2 := by rw [hEd, ← Real.exp_nat_mul]
  rw [hE2] at hν
  rw [Nat.cast_one, one_mul, ← hEd, mul_one] at hα
  rw [show (4 * ((2 : ℕ) : ℝ)) = 8 by norm_num] at hν
  refine he.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₂
  have h1 := pow_le_pow_left₀ hB0 hB 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hα 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) hν 2
  have h4 : ‖op a 1 2 (fun l => √(l * (l + 1))) ψ‖ ^ 2 + 1 ≤ ((2 * Real.exp 4 * N) ^ 2 + (1 + T)) * (E ^ 2 * δ ^ 2) := by linarith
  refine (add_le_add (mul_le_mul h1 h4 (by positivity) (by positivity)) h3).trans (le_of_eq (by ring))

/-- A pair away from the common spin and the last one commutes with the sectors. -/
lemma op_pr {a : Fin 5 → ℕ} {I K : Fin 5} (hIK : I ≠ K) (h1 : I ≠ 0) (h2 : I ≠ 4) (h3 : K ≠ 0) (h4 : K ≠ 4) (f : ℝ → ℝ) (y : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) :
    op a I K f (pr a y v) = pr a y (op a I K f v) := op_far hIK (by decide) h1 h2 h3 h4 _ _ v

/-- The energy in one sector. -/
lemma energy_sec {a : Fin 5 → ℕ} {y : ℕ} {ψ : EuclideanSpace ℂ (SpinIndex a)} {X E δ K₁ : ℝ} {T : ℕ} (hψ1 : ‖ψ‖ ≤ 1) (hhigh' : Real.log (1 + ((a 2 : ℝ) + a 3) / 2) ≤ X + 1) (hEd : E = Real.exp X)
    (hone : 1 ≤ δ ^ 2 * ((1 + T) * E ^ 2)) (hen : ‖op a 2 3 (fun l => √(l * (l + 1))) (op a 1 2 (fun l => l * (l + 1)) ψ)‖ ^ 2 ≤ K₁ * (E ^ 4 * δ ^ 2)) :
    ‖op a 2 3 (fun l => √(l * (l + 1))) (op a 1 2 gl (pr a y ψ))‖ ^ 2 ≤ (2 * K₁ + 2 * Real.exp 1 ^ 2 * (1 + T)) * (E ^ 4 * δ ^ 2) := by
  have hE0 : 0 < E := by rw [hEd]; exact Real.exp_pos _
  have e1 : op a 2 3 (fun l => √(l * (l + 1))) (op a 1 2 gl (pr a y ψ)) =
      pr a y (op a 2 3 (fun l => √(l * (l + 1))) (op a 1 2 (fun l => l * (l + 1)) ψ)) +
        op a 2 3 (fun l => √(l * (l + 1))) (pr a y ψ) := by
    have e2 : op a 1 2 gl (pr a y ψ) = pr a y (op a 1 2 (fun l => l * (l + 1)) ψ) + pr a y ψ := by
      have := op_add a 1 2 (fun l => l * (l + 1)) (fun _ => 1) (pr a y ψ)
      rw [op_const, Complex.ofReal_one, one_smul, op_pr (by decide) (by decide) (by decide) (by decide) (by decide) (fun l => l * (l + 1))] at this
      have hg : gl = fun l => l * (l + 1) + 1 := rfl
      rw [hg]; exact this
    have e3 : ∀ v w : EuclideanSpace ℂ (SpinIndex a), op a 2 3 (fun l => √(l * (l + 1))) (v + w) = op a 2 3 (fun l => √(l * (l + 1))) v + op a 2 3 (fun l => √(l * (l + 1))) w := fun v w => by
      unfold op; rw [map_add]
    rw [e2, e3, op_pr (by decide) (by decide) (by decide) (by decide) (by decide) _ _ (op a 1 2 (fun l => l * (l + 1)) ψ)]
  have h1 := norm_pr a y (op a 2 3 (fun l => √(l * (l + 1))) (op a 1 2 (fun l => l * (l + 1)) ψ))
  have h2 : ‖op a 2 3 (fun l => √(l * (l + 1))) (pr a y ψ)‖ ≤ Real.exp 1 * E := by
    have h3 := op_top (a := a) (by decide : (2 : Fin 5) ≠ 3) (f := fun l => √(l * (l + 1))) (c := Real.exp 1 * E) (by positivity) (fun l hl hl' => (root_le hl).trans (by
      have h4 : Real.log (1 + l) ≤ X + 1 := (Real.log_le_log (by linarith) (by linarith)).trans hhigh'
      have h5 := (Real.log_le_iff_le_exp (by linarith)).1 h4
      rw [Real.exp_add, ← hEd] at h5; linarith)) (pr a y ψ)
    have h4 := (norm_pr a y ψ).trans hψ1
    exact h3.trans (mul_le_of_le_one_right (by positivity) h4)
  rw [e1]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (pr a y (op a 2 3 (fun l => √(l * (l + 1))) (op a 1 2 (fun l => l * (l + 1)) ψ)))
    (op a 2 3 (fun l => √(l * (l + 1))) (pr a y ψ))) 2
  have h6 := add_sq_le (a := ‖pr a y (op a 2 3 (fun l => √(l * (l + 1))) (op a 1 2 (fun l => l * (l + 1)) ψ))‖) (b := ‖op a 2 3 (fun l => √(l * (l + 1))) (pr a y ψ)‖)
  have h7 := mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ Real.exp 1 ^ 2 * E ^ 2)
  linarith

/-- The numbers in one band. -/
lemma band_final {X E δ K₂ G A C : ℝ} {k : ℕ} {P : ℝ} (hEd : E = Real.exp X) (hk : (k : ℝ) ≤ X + 4) (h1 : A ≤ G * E) (h2 : C ≤ G * E) (h3 : 0 ≤ C) (hG : 0 ≤ G) (hsec : P ≤ K₂ * (E ^ 4 * δ ^ 2)) :
    32 * Real.exp (4 - 4 * k) * P + 106624 * (A * C) * Real.exp (4 - 2 * k) * δ ^ 2 + 2 * δ ^ 2 ≤
      (32 * Real.exp 4 * K₂ + 106624 * G ^ 2 * Real.exp 4 * Real.exp 8 + 2 * Real.exp 16) * (Real.exp (X - k) ^ 4 * δ ^ 2) := by
  have hE0 : 0 < E := by rw [hEd]; exact Real.exp_pos _
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = Real.exp (X - k) := ⟨_, rfl⟩
  rw [← hz]
  have hz0 : 0 < z := by rw [hz]; exact Real.exp_pos _
  have hz1 : 1 ≤ Real.exp 4 * z := by rw [hz, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
  have hAC : A * C ≤ G ^ 2 * E ^ 2 := by
    rw [← mul_pow, pow_two]
    exact mul_le_mul h1 h2 h3 (by positivity)
  have r1 : Real.exp (4 - 4 * k) * E ^ 4 = Real.exp 4 * z ^ 4 := by rw [hEd, hz, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have r2 : Real.exp (4 - 2 * k) * E ^ 2 = Real.exp 4 * z ^ 2 := by rw [hEd, hz, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  have r3 : z ^ 2 ≤ Real.exp 8 * z ^ 4 := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ hz1 (n := 2)) (sq_nonneg z)
    have e8 : Real.exp 8 = Real.exp 4 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e8]; linarith
  have r4 : 1 ≤ Real.exp 16 * z ^ 4 := by
    have := one_le_pow₀ hz1 (n := 4)
    have e8 : Real.exp 16 = Real.exp 4 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e8, ← mul_pow]; exact this
  have f1 := mul_le_mul_of_nonneg_left hsec (by positivity : 0 ≤ 32 * Real.exp (4 - 4 * k))
  have f1' : 32 * Real.exp (4 - 4 * k) * (K₂ * (E ^ 4 * δ ^ 2)) = 32 * Real.exp 4 * K₂ * (z ^ 4 * δ ^ 2) := by linear_combination (32 * K₂ * δ ^ 2) * r1
  have f2 := mul_le_mul_of_nonneg_left hAC (by positivity : 0 ≤ 106624 * Real.exp (4 - 2 * k) * δ ^ 2)
  have f2' : 106624 * Real.exp (4 - 2 * k) * δ ^ 2 * (G ^ 2 * E ^ 2) = 106624 * G ^ 2 * Real.exp 4 * δ ^ 2 * z ^ 2 := by linear_combination (106624 * G ^ 2 * δ ^ 2) * r2
  have f3 := mul_le_mul_of_nonneg_left r3 (by positivity : 0 ≤ 106624 * G ^ 2 * Real.exp 4 * δ ^ 2)
  have f4 := mul_le_mul_of_nonneg_left r4 (by positivity : 0 ≤ 2 * δ ^ 2)
  rw [f1'] at f1; rw [f2'] at f2
  linarith

/-- **The energy bound of the states.** -/
theorem energy_state (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {i : ℕ} (hN : NearState S d i) : EnergyState S d i := by
  obtain ⟨C₁, hC₁, hB⟩ := near_mass hev hN
  obtain ⟨C₂, hC₂, hE⟩ := energy_full hS hev i
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = d 0 + d 1 + d 2 + d 3 := ⟨_, rfl⟩
  have hT0 : (0 : ℝ) ≤ T := T.cast_nonneg
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  obtain ⟨N, hNc⟩ : ∃ N : ℝ, N = ((sectors S).card : ℝ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hNc]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℝ, K = C₂ * ((1 + T) ^ 2 * ((2 * Real.exp 4 * N) ^ 2 + (1 + T)) + (2 * Real.exp 8 * N) ^ 2) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K : ℝ, K = 2 * K₁ + 2 * Real.exp 1 ^ 2 * (1 + T) := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have key : ∀ H ∈ sectors S, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → Energy (spins S d b) 1 2 3 (scl b) (C / √(bigL d b)) (pr (spins S d b) (yy d b H) ψ) := fun H hH => by
    obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, -, hmod⟩ := model_par hev hH
    have hal : 0 ≤ al := (abs_nonneg _).trans hbe
    obtain ⟨K₃, hK₃⟩ : ∃ K : ℝ, K = 32 * Real.exp 4 * K₂ + 106624 * (al + 2 + Δ) ^ 2 * Real.exp 4 * Real.exp 8 + 2 * Real.exp 16 := ⟨_, rfl⟩
    have hK₃0 : 0 ≤ K₃ := by rw [hK₃]; positivity
    refine ⟨√K₃ * (C₁ + 1), by positivity, ?_⟩
    filter_upwards [hB, hE, hmod 1, hL.eventually_ge_atTop 1, eventually_ge_atTop (8 * (2 + (d 0 + d 1 + d 2 + d 3))), eventually_ge_atTop S] with b hb he hm hL1 hb8 hbS ψ hψ k hk
    obtain ⟨m⟩ := hm.1
    obtain ⟨p1, p2, p3, p4, p5⟩ := hm.2 m
    have hsz := size_near (S := S) d hC₀ hb8 p4 p2 p3
    have hF := m.he
    generalize dat _ _ _ _ m.F = D at *
    have hψ1 : ψ ∈ invariantSpace (spins S d b) ∧ ‖ψ‖ = 1 := by rcases hψ with h | h <;> exact ⟨h.1, h.2.1⟩
    have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
    obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = Real.exp (scl b) := ⟨_, rfl⟩
    have hEb : E = b + 1 := by rw [hEd]; exact Real.exp_log (by positivity)
    have hE1 : 1 ≤ E := by rw [hEb]; linarith
    have hsL : 0 < √(bigL d b) := Real.sqrt_pos.2 (by linarith)
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (C₁ + 1) / √(bigL d b) := ⟨_, rfl⟩
    have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
    -- the norm is small against the error times the spin
    have hone := one_small d hC₁ hT hEb hL1 hδ
    have hband : ∀ k : ℕ, ‖op (spins S d b) 1 2 (hat k) (pr (spins S d b) (yy d b H) ψ)‖ ≤ δ := fun k => (hb ψ hψ H hH k).trans (by rw [hδ]; exact div_le_div_of_nonneg_right (by linarith) hsL.le)
    have hfull : ∀ k : ℕ, ‖op (spins S d b) 1 2 (hat k) ψ‖ ≤ N * δ := fun k => by
      have h1 : op (spins S d b) 1 2 (hat k) ψ = ∑ H ∈ sectors S, op (spins S d b) 1 2 (hat k) (pr (spins S d b) (yy d b H) ψ) := by
        conv_lhs => rw [← pr_sum d hbS ψ]
        unfold op; rw [map_sum]
      rw [h1, hNc, ← nsmul_eq_mul, ← sum_const]
      exact (norm_sum_le _ _).trans (sum_le_sum fun H' hH' => (hb ψ hψ H' hH' k).trans (by rw [hδ]; exact div_le_div_of_nonneg_right (by linarith) hsL.le))
    have hen := energy_mass hsz.pos hsz.high hEd hN0 hδ0 hC₂ hone (by positivity) (by rw [← hT, hEb]; linarith only [mul_nonneg hT0 hb0]) hfull (he ψ hψ)
    rw [← hK₁] at hen
    -- one sector
    have hsec := energy_sec (y := yy d b H) hψ1.2.le hsz.high' hEd hone hen
    rw [← hK₂] at hsec
    -- one band
    have hloc := loc_energy (by decide) (by decide) hF (pr_mem hψ1.1) hδ0 hband k
    have hD1 : D.A ≤ (al + 2) * E := by unfold Dat.A; rw [p1.al, hEb]; linarith [mul_nonneg hal hb0]
    have hΔE : Δ ≤ Δ * E := le_mul_of_one_le_right hΔ hE1
    have hD2 : D.C ≤ (al + 2 + Δ) * E := by have := p1.CA; linarith only [this, hD1, hΔE]
    have hD3 : 0 ≤ D.C := by have := D.hC; have := D.al_nonneg; have := D.n.cast_nonneg (α := ℝ); linarith
    have hfin := hloc.trans (band_final hEd hk (by linarith only [hD1, hΔE, hΔ]) hD2 hD3 (by positivity) hsec)
    rw [← hK₃] at hfin
    have hgoal : √K₃ * (C₁ + 1) / √(bigL d b) * Real.exp (2 * (scl b - k)) = √K₃ * δ * Real.exp (scl b - k) ^ 2 := by
      rw [hδ, ← Real.exp_nat_mul]; push_cast; ring
    rw [hgoal]
    refine le_of_sq_le_sq (hfin.trans (le_of_eq ?_)) (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hK₃0]; ring
  choose! C hC hk using key
  refine ⟨∑ H ∈ sectors S, C H, sum_nonneg hC, ?_⟩
  filter_upwards [(eventually_all_finset _).2 hk] with b hb ψ hψ H hH k hk'
  exact (hb H hH ψ hψ k hk').trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (single_le_sum hC hH) (Real.sqrt_nonneg _)) (Real.exp_pos _).le)

end PairingMeasurements.StateSite

/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the energy bound of the states (`energy_state`), from the masses of the bands.
-/
import PairingMeasurements.StateEnergyB
import ThreePairings.WordScale

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip Form

/-- A bound on the spins of the pair is enough. -/
lemma op_top {a : Fin 5 → ℕ} {I K : Fin 5} (hIK : I ≠ K) {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ l, 0 ≤ l → l ≤ ((a I : ℝ) + a K) / 2 → |f l| ≤ c) (v : EuclideanSpace ℂ (SpinIndex a)) : ‖op a I K f v‖ ≤ c * ‖v‖ := by
  rw [op_congr hIK (g := fun l => max (-c) (min (f l) c)) (fun l h1 h2 => by
    have := abs_le.1 (h l h1 h2)
    rw [min_eq_left this.2, max_eq_right this.1])]
  exact op_le_const hIK hc (fun l _ => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩) v

lemma cas_real (x : ℕ) : cas x = ((casR x : ℝ) : ℂ) := by unfold cas casR; push_cast; ring

/-- The Casimir values of two outer spins. -/
lemma cas_diff {b x y : ℕ} {T : ℝ} (hx : (x : ℝ) ≤ T) (hy : (y : ℝ) ≤ T) : |casR (b + x) - casR (b + y)| ≤ T * (b + 1 + T) := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have hy0 : (0 : ℝ) ≤ y := y.cast_nonneg
  have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
  have e : casR (b + x) - casR (b + y) = ((x : ℝ) - y) / 2 * (b + ((x : ℝ) + y) / 2 + 1) := by unfold casR; push_cast; ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b + ((x : ℝ) + y) / 2 + 1)]
  exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith) (by positivity) (by linarith)

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- The energy of `V ψ` for the states. -/
theorem energy_full (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
    ‖op (spins S d b) 2 3 (fun l => √(l * (l + 1))) (op (spins S d b) 1 2 (fun l => l * (l + 1)) ψ)‖ ^ 2 ≤
      C * ((b + 1 + (d 0 + d 1 + d 2 + d 3 : ℕ)) ^ 2 * (‖op (spins S d b) 1 2 (fun l => √(l * (l + 1))) ψ‖ ^ 2 + 1) + ‖op (spins S d b) 1 2 (fun l => l * (l + 1)) ψ‖ ^ 2) := by
  obtain ⟨G, hG, hQ⟩ := value_Q hS hev i
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = d 0 + d 1 + d 2 + d 3 := ⟨_, rfl⟩
  have hT0 : (0 : ℝ) ≤ T := T.cast_nonneg
  have hcS : 0 ≤ casR S := by unfold casR; positivity
  obtain ⟨C, hC, h⟩ := StateQuad.energy_poly (s := (S : ℝ) / 2 + 1) (G := T + T ^ 2 + 2 * casR S + 4 * G) (by linarith [S.cast_nonneg (α := ℝ)]) (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hQ] with b hb ψ hψ
  obtain ⟨q, hq, hq1⟩ := hb ψ hψ
  rw [← hT] at hq1 ⊢
  have hψ1 : ψ ∈ invariantSpace (spins S d b) ∧ ‖ψ‖ = 1 := by rcases hψ with h | h <;> exact ⟨h.1, h.2.1⟩
  have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
  have hd : ∀ j, (d j : ℝ) ≤ T := fun j => by
    have : d j ≤ T := by rw [hT]; fin_cases j <;> simp <;> omega
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = b + 1 + T := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hm]; linarith
  have w1 : ∀ x y : Fin 4, |casR (b + d x) - casR (b + d y)| ≤ T * m := fun x y => by rw [hm]; exact cas_diff (hd x) (hd y)
  have w2 : ∀ x : Fin 4, 0 ≤ casR (b + d x) ∧ casR (b + d x) ≤ m ^ 2 := fun x => by
    have := hd x; have h0 := (d x).cast_nonneg (α := ℝ)
    unfold casR; push_cast
    refine ⟨by positivity, ?_⟩
    rw [hm]; nlinarith
  have nn : ∀ z : ℝ, ‖(z : ℂ)‖ = |z| := fun z => by rw [Complex.norm_real, Real.norm_eq_abs]
  have hTm : T * m ≤ (T + T ^ 2 + 2 * casR S + 4 * G) * m := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (T : ℝ)]) (by linarith)
  have key := h (spins S d b) m hm1 le_rfl (fun j hj => ?_) ?_ ?_ ?_ ψ hψ1.1 q hq ?_
  · have e1 := StateQuad.form_dot (StateQuad.pair_herm (a := spins S d b) 2 3) (toEuclideanLin (pairCas (spins S d b) 1 2) ψ)
    have e2 := StateQuad.form_dot (StateQuad.pair_herm (a := spins S d b) 1 2) ψ
    have e3 := (cas_form (by decide : (2 : Fin 5) ≠ 3) (toEuclideanLin (pairCas (spins S d b) 1 2) ψ)).symm.trans (congrArg Complex.re e1)
    have e4 := (cas_form (by decide : (1 : Fin 5) ≠ 2) ψ).symm.trans (congrArg Complex.re e2)
    rw [Complex.ofReal_re] at e3 e4
    rw [← cas_op (by decide : (1 : Fin 5) ≠ 2), e3, e4, ← hm]
    rw [hψ1.2, one_pow] at key
    exact key
  · have hj' : ∃ x : Fin 4, spins S d b j = b + d x := by
      fin_cases j
      · exact absurd rfl hj
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    obtain ⟨x, hx⟩ := hj'
    rw [hx, hm]; push_cast; linarith [hd x]
  · rw [cas_real, cas_real, ← Complex.ofReal_sub, nn]; exact (w1 2 1).trans hTm
  · rw [cas_real, cas_real, cas_real, ← Complex.ofReal_add, ← Complex.ofReal_sub, nn]
    change |casR S + casR (b + d 3) - casR (b + d 1)| ≤ _
    have h1 := abs_le.1 (w1 3 1)
    have h2 : casR S ≤ casR S * m := le_mul_of_one_le_right hcS hm1
    have h3 : 0 ≤ (T ^ 2 + casR S + 4 * G) * m := by positivity
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  · rw [cas_real, cas_real, ← Complex.ofReal_sub, nn]; exact (w1 0 1).trans hTm
  · have e : (2 * (cas (spins S d b 1) * cas (spins S d b 3) + cas (spins S d b 2) * cas (spins S d b 4) - cas (spins S d b 0) * cas (spins S d b 2)) - 4 * q : ℂ) =
        (((casR (b + d 0) - casR (b + d 1)) * (casR (b + d 2) - casR (b + d 3)) - 2 * (casR S * casR (b + d 1)) -
          4 * (q - (casR (b + d 0) + casR (b + d 1)) * (casR (b + d 2) + casR (b + d 3)) / 4) : ℝ) : ℂ) := by
      rw [cas_real, cas_real, cas_real, cas_real, cas_real]
      change (2 * ((casR (b + d 0) : ℂ) * casR (b + d 2) + casR (b + d 1) * casR (b + d 3) - casR S * casR (b + d 1)) - 4 * q : ℂ) = _
      push_cast; ring
    rw [e, nn]
    have h1 := mul_le_mul (w1 0 1) (w1 2 3) (abs_nonneg _) (by positivity)
    rw [← abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (w2 1).2 hcS
    have h3 := mul_nonneg hcS (w2 1).1
    rw [← hm] at hq1
    have h4 := abs_le.1 h1; have h5 := abs_le.1 hq1
    have h6 : 0 ≤ T * m ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

end PairingMeasurements.StateSite

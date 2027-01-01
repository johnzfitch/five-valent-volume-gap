/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: the states at one level for the common spin one, all states with all outer spins as one family (`St`), and the
values of a state at the points of the grid near the low end (`near_point`).
-/
import PairingMeasurements.ProfWave
import PairingMeasurements.ProfIso
import PairingMeasurements.StateGrid

namespace PairingMeasurements.Prof

open Matrix VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave TwoReflections Filter Topology Finset PairingMeasurements.StateSite

/-- The states at the level `i`, for all outer spins. -/
abbrev St (i : ℕ) := Σ b : ℕ, {ψ : EuclideanSpace ℂ (SpinIndex (spins 2 0 b)) // IsState 2 0 b i ψ}

/-- The outer spins tend to infinity. -/
def Fl (i : ℕ) : Filter (St i) := comap Sigma.fst atTop

variable {i : ℕ}

lemma ev_in {p : (b : ℕ) → EuclideanSpace ℂ (SpinIndex (spins 2 0 b)) → Prop} (h : ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ → p b ψ) : ∀ᶠ x in Fl i, p x.1 x.2.1 := by
  refine eventually_comap.2 (h.mono fun b hb x hx => ?_)
  subst hx; exact hb _ x.2.2

lemma ev_out {p : (b : ℕ) → EuclideanSpace ℂ (SpinIndex (spins 2 0 b)) → Prop} (h : ∀ᶠ x in Fl i, p x.1 x.2.1) : ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ → p b ψ :=
  (eventually_comap.1 h).mono fun b hb ψ hψ => hb ⟨b, ψ, hψ⟩ rfl

lemma ev_base {p : ℕ → Prop} (h : ∀ᶠ b in atTop, p b) : ∀ᶠ x in Fl i, p x.1 := tendsto_comap.eventually h

lemma lim_base {β : Type*} {l : Filter β} {f : ℕ → β} (h : Tendsto f atTop l) : Tendsto (fun x : St i => f x.1) (Fl i) l := h.comp tendsto_comap

/-- The isometry of the grid for the outer spins `b / 2`. -/
noncomputable def iso (b : ℕ) : EuclideanSpace ℂ (Gs (spins 2 0 b)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (spins 2 0 b)) := (exists_iso (spins 2 0 b) two_pos).choose

lemma iso_is (b : ℕ) : IsIso (spins 2 0 b) (iso b) := (exists_iso (spins 2 0 b) two_pos).choose_spec.1

lemma iso_cas (b : ℕ) (v : EuclideanSpace ℂ (Gs (spins 2 0 b))) : toEuclideanLin (pairCas (spins 2 0 b) 0 4) (iso b v) =
    iso b (toEuclideanLin (of fun p r : Gs (spins 2 0 b) => (xm (spins 2 0 b) p.1 r.1 : ℂ)) v) := (exists_iso (spins 2 0 b) two_pos).choose_spec.2.1 v

lemma iso_pair (b : ℕ) (f : ℝ → ℂ) (v : EuclideanSpace ℂ (Gs (spins 2 0 b))) : toEuclideanLin (pairFun (spins 2 0 b) 3 4 f) (iso b v) =
    iso b (WithLp.toLp 2 fun p => f ((p.1.2 : ℝ) / 2) * v p) := (exists_iso (spins 2 0 b) two_pos).choose_spec.2.2 f v

lemma state_inv {b : ℕ} {ψ : EuclideanSpace ℂ (SpinIndex (spins 2 0 b))} (h : IsState 2 0 b i ψ) : ψ ∈ invariantSpace (spins 2 0 b) := h.elim (fun h => h.1) fun h => h.1

lemma exists_coord (x : St i) : ∃ F : EuclideanSpace ℂ (Gs (spins 2 0 x.1)), iso x.1 F = x.2.1 := by
  have h := state_inv x.2.2
  rw [← (iso_is x.1).range] at h
  exact h

/-- A state as a function on the grid. -/
noncomputable def coord (x : St i) : EuclideanSpace ℂ (Gs (spins 2 0 x.1)) := (exists_coord x).choose

lemma iso_coord (x : St i) : iso x.1 (coord x) = x.2.1 := (exists_coord x).choose_spec

/-- The function of a state, continued by zero. -/
noncomputable def fld (x : St i) (s : ℤ × ℤ) : ℂ := if h : s ∈ Gs (spins 2 0 x.1) then coord x ⟨s, h⟩ else 0

/-- A state near the low end, at one point of the grid. -/
theorem near_point {R : ℕ} {C p : ℝ} {g : Left.Fun} {W : ℤ × ℤ → ℂ} (x : St i) (h : WaveOn 2 R x.1 i C p g W) : ∃ (z : ℂ) (k : ℕ), ‖z‖ = 1 ∧
    ∀ s ∈ Gs (spins 2 0 x.1), Mode.row s ≤ √((x.1 : ℝ) + 1) →
      ‖((√(2 * Real.log ((x.1 : ℝ) + 1)) : ℝ) : ℂ) * (z * fld x s) - (-1) ^ (k * Mode.dia 2 s) * (((√(2 * Real.log ((x.1 : ℝ) + 1)) * (√(∑ s : gridSite 2 x.1 x.1 x.1 x.1, ‖W s‖ ^ 2))⁻¹ *
        Mode.wt 2 (Mode.dia 2 s) (Mode.row s) : ℝ) : ℂ) * Mode.lat 2 0 0 g (s.1 / 2) (s.2 / 2))‖ ≤ √(2 * Real.log ((x.1 : ℝ) + 1) * (C * ((x.1 : ℝ) + 1) ^ (-(1 / 4) : ℝ))) := by
  obtain ⟨k, u, h1, h2, h3⟩ := state_fun two_pos x.2.2 (iso_is x.1)
  have hF : coord x = ung (spins 2 0 x.1) u := (iso x.1).injective ((iso_coord x).trans h1.symm)
  obtain ⟨κ, hκ, hlow⟩ := h.low
  have hone : ∀ n : ℕ, ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  have hn1 : ∀ n : ℕ, ‖((-1 : ℂ) ^ n)‖ = 1 := fun n => by simp
  obtain ⟨ζ, z1, z2⟩ := h.close (fun s => (-1) ^ (k * Mode.dia 2 s) * u s) (fun s => h3 s) (by
    rw [← h2]; exact sum_congr rfl fun s _ => by rw [norm_mul, hn1, one_mul])
  have hzz : star (ζ * κ) * (ζ * κ) = 1 := by rw [Complex.star_def, Complex.conj_mul', norm_mul, z1, hκ]; simp
  refine ⟨star (ζ * κ), k, by rw [norm_star, norm_mul, z1, hκ, one_mul], fun s hs hr => ?_⟩
  have hL : 0 ≤ 2 * Real.log ((x.1 : ℝ) + 1) := by linarith [h.one]
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = (√(∑ s : gridSite 2 x.1 x.1 x.1 x.1, ‖W s‖ ^ 2))⁻¹ := ⟨_, rfl⟩
  rw [← hν] at z2 ⊢
  have h4 : ‖(-1) ^ (k * Mode.dia 2 s) * u ⟨s, hs⟩ - ζ * ((ν : ℝ) * W s)‖ ^ 2 ≤ C * ((x.1 : ℝ) + 1) ^ (-(1 / 4) : ℝ) :=
    (single_le_sum (f := fun s : gridSite 2 x.1 x.1 x.1 x.1 => ‖(-1) ^ (k * Mode.dia 2 s) * u s - ζ * ((ν : ℝ) * W s)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ (⟨s, hs⟩ : gridSite 2 x.1 x.1 x.1 x.1))).trans z2
  have hc : Complex.I ^ ((s.1 + s.2 - (2 : ℕ)) / 2) = chi 2 s := by
    have h5 := mem_gridSite.1 hs
    have h6 : (0 : ℤ) ≤ (s.1 + s.2 - (2 : ℕ)) / 2 := by
      have : (spins 2 0 x.1 0 : ℤ) = 2 := rfl
      push_cast; omega
    unfold ConservedQuantity.chi
    rw [← zpow_natCast, Int.toNat_of_nonneg h6]
  have hcc := chi_unit (S := 2) s
  have hf : fld x s = star (chi 2 s) * u ⟨s, hs⟩ := by
    unfold fld; rw [dite_eq_left hs, hF]; rfl
  have hW := hlow s hs hr
  rw [hc] at hW
  rw [hf]
  have e : ((√(2 * Real.log ((x.1 : ℝ) + 1)) : ℝ) : ℂ) * (star (ζ * κ) * (star (chi 2 s) * u ⟨s, hs⟩)) - (-1) ^ (k * Mode.dia 2 s) * (((√(2 * Real.log ((x.1 : ℝ) + 1)) * ν *
        Mode.wt 2 (Mode.dia 2 s) (Mode.row s) : ℝ) : ℂ) * Mode.lat 2 0 0 g (s.1 / 2) (s.2 / 2)) =
      ((√(2 * Real.log ((x.1 : ℝ) + 1)) : ℝ) : ℂ) * (star (ζ * κ) * (star (chi 2 s) * ((-1) ^ (k * Mode.dia 2 s) * ((-1) ^ (k * Mode.dia 2 s) * u ⟨s, hs⟩ - ζ * ((ν : ℝ) * W s))))) := by
    have o := hone (k * Mode.dia 2 s)
    rw [hW]
    push_cast
    generalize ((√(2 * Real.log ((x.1 : ℝ) + 1)) : ℝ) : ℂ) = A
    generalize ((-1 : ℂ) ^ (k * Mode.dia 2 s)) = m at *
    generalize Mode.lat 2 0 0 g (s.1 / 2) (s.2 / 2) = B
    generalize (Mode.wt 2 (Mode.dia 2 s) (Mode.row s) : ℂ) = w
    generalize star (ζ * κ) = q at *
    generalize star (chi 2 s) = c at *
    generalize chi 2 s = c' at *
    linear_combination (-(A * q * c * u ⟨s, hs⟩)) * o + (A * m * ν * w * B * c * c') * hzz + (A * m * ν * w * B) * hcc
  rw [e, norm_mul, norm_mul, norm_mul, norm_mul, hn1, norm_star, norm_star, norm_mul, z1, hκ, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hch : ‖chi 2 s‖ = 1 := by rw [← hc, norm_zpow, Complex.norm_I, _root_.one_zpow]
  rw [hch, one_mul, one_mul, one_mul, one_mul, Real.sqrt_mul hL]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le h4) (Real.sqrt_nonneg _)

end PairingMeasurements.Prof

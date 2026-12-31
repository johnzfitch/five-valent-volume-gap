/-
The phases of the links: if the two products of links around each unit square of the grid have a positive
ratio, then the basis vectors can be rescaled by phases so that all links are nonnegative
(`exists_gauge`), used in `VolumeGap.SpinPhases`.
"The Volume Gap at Five-Valent Vertices", Proposition 4.4.
-/
import VolumeGap.SpinLinks

namespace VolumeGap

open Matrix Finset

/-- The phase of a complex number. -/
noncomputable def ph (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

lemma ph_mul (z w : ℂ) : ph (z * w) = ph z * ph w := by
  unfold ph; rw [norm_mul, Complex.ofReal_mul, div_mul_div_comm]

lemma ph_pos {c : ℝ} (hc : 0 < c) : ph c = 1 := by
  unfold ph
  rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  exact div_self (by exact_mod_cast hc.ne')

lemma norm_ph {z : ℂ} (hz : z ≠ 0) : ‖ph z‖ = 1 := by
  unfold ph
  rw [norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.2 hz)

lemma star_ph_mul (z : ℂ) : star (ph z) * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz, ph]
  have h : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  unfold ph
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
    mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_iff h]
  push_cast; ring

/-- The phases, defined from the top of the grid downwards. -/
noncomputable def gauge (R : Finset (ℤ × ℤ)) (zx zy : ℤ × ℤ → ℂ) : ℕ → ℤ × ℤ → ℂ
  | 0, _ => 1
  | N + 1, P =>
    if (P.1 + 2, P.2) ∈ R then ph (zx (P.1 + 2, P.2)) * gauge R zx zy N (P.1 + 2, P.2)
    else if (P.1, P.2 + 2) ∈ R then ph (zy (P.1, P.2 + 2)) * gauge R zx zy N (P.1, P.2 + 2)
    else 1

/-- **Removing the phases.** `zx P` is the link from `P - (2, 0)` to `P`, `zy P` the link from
`P - (0, 2)` to `P`. -/
theorem exists_gauge (R : Finset (ℤ × ℤ)) (zx zy : ℤ × ℤ → ℂ)
    (hx : ∀ P ∈ R, (P.1 + 2, P.2) ∈ R → zx (P.1 + 2, P.2) ≠ 0)
    (hy : ∀ P ∈ R, (P.1, P.2 + 2) ∈ R → zy (P.1, P.2 + 2) ≠ 0)
    (hR : ∀ P ∈ R, (P.1 + 2, P.2) ∈ R → (P.1, P.2 + 2) ∈ R → (P.1 + 2, P.2 + 2) ∈ R)
    (hsq : ∀ P ∈ R, (P.1 + 2, P.2) ∈ R → (P.1, P.2 + 2) ∈ R → ∃ c : ℝ, 0 < c ∧
      zx (P.1 + 2, P.2) * zy (P.1 + 2, P.2 + 2) = c * (zy (P.1, P.2 + 2) * zx (P.1 + 2, P.2 + 2))) :
    ∃ θ : ℤ × ℤ → ℂ, (∀ P ∈ R, ‖θ P‖ = 1) ∧
      (∀ P ∈ R, (P.1 + 2, P.2) ∈ R →
        star (θ P) * zx (P.1 + 2, P.2) * θ (P.1 + 2, P.2) = (‖zx (P.1 + 2, P.2)‖ : ℂ)) ∧
      (∀ P ∈ R, (P.1, P.2 + 2) ∈ R →
        star (θ P) * zy (P.1, P.2 + 2) * θ (P.1, P.2 + 2) = (‖zy (P.1, P.2 + 2)‖ : ℂ)) := by
  obtain ⟨C, hC⟩ : ∃ C : ℤ, ∀ P ∈ R, P.1 + P.2 ≤ C := by
    obtain ⟨C, hC⟩ := (R.image fun P => P.1 + P.2).bddAbove
    exact ⟨C, fun P hP => hC (mem_image_of_mem _ hP)⟩
  -- the value does not depend on the fuel
  have hfuel : ∀ (N M : ℕ) (P : ℤ × ℤ), C < P.1 + P.2 + N → C < P.1 + P.2 + M →
      gauge R zx zy N P = gauge R zx zy M P := by
    intro N
    induction N with
    | zero =>
      intro M P h1 h2
      cases M with
      | zero => rfl
      | succ M =>
        rw [gauge, gauge, ite_eq_right, ite_eq_right]
        · intro h; have := hC _ h; dsimp only at this; push_cast at h1; omega
        · intro h; have := hC _ h; dsimp only at this; push_cast at h1; omega
    | succ N ih =>
      intro M P h1 h2
      cases M with
      | zero =>
        rw [gauge, gauge, ite_eq_right, ite_eq_right]
        · intro h; have := hC _ h; dsimp only at this; push_cast at h2; omega
        · intro h; have := hC _ h; dsimp only at this; push_cast at h2; omega
      | succ M =>
        push_cast at h1 h2
        rw [gauge, gauge, ih M (P.1 + 2, P.2) (by dsimp only; omega) (by dsimp only; omega),
          ih M (P.1, P.2 + 2) (by dsimp only; omega) (by dsimp only; omega)]
  let θ : ℤ × ℤ → ℂ := fun P => gauge R zx zy ((C - (P.1 + P.2)).toNat + 1) P
  have hθ : ∀ P, θ P = if (P.1 + 2, P.2) ∈ R then ph (zx (P.1 + 2, P.2)) * θ (P.1 + 2, P.2)
      else if (P.1, P.2 + 2) ∈ R then ph (zy (P.1, P.2 + 2)) * θ (P.1, P.2 + 2) else 1 := by
    intro P
    change gauge R zx zy ((C - (P.1 + P.2)).toNat + 1) P = _
    rw [gauge]
    split_ifs with h1 h2
    · congr 1
      have := hC _ h1
      dsimp only at this
      exact hfuel _ _ _ (by omega) (by push_cast; omega)
    · congr 1
      have := hC _ h2
      dsimp only at this
      exact hfuel _ _ _ (by omega) (by push_cast; omega)
    · rfl
  have hnorm : ∀ N : ℕ, ∀ P ∈ R, C < P.1 + P.2 + N → ‖θ P‖ = 1 := by
    intro N
    induction N with
    | zero => intro P hP h; have := hC P hP; push_cast at h; omega
    | succ N ih =>
      intro P hP h
      push_cast at h
      rw [hθ]
      split_ifs with h1 h2
      · rw [norm_mul, norm_ph (hx P hP h1), ih _ h1 (by dsimp only; omega), one_mul]
      · rw [norm_mul, norm_ph (hy P hP h2), ih _ h2 (by dsimp only; omega), one_mul]
      · exact norm_one
  have hn : ∀ P ∈ R, ‖θ P‖ = 1 := fun P hP =>
    hnorm ((C - (P.1 + P.2)).toNat + 1) P hP (by push_cast; omega)
  have hgood : ∀ {z t : ℂ}, ‖t‖ = 1 → star (ph z * t) * z * t = (‖z‖ : ℂ) := by
    intro z t ht
    have h1 : star t * t = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ht]; simp
    rw [star_mul]
    calc _ = (star (ph z) * z) * (star t * t) := by ring
      _ = _ := by rw [star_ph_mul, h1, mul_one]
  refine ⟨θ, hn, fun P hP h1 => ?_, ?_⟩
  · rw [hθ P, ite_eq_left h1]
    exact hgood (hn _ h1)
  -- the second direction, by induction from the top
  have key : ∀ N : ℕ, ∀ P ∈ R, C < P.1 + P.2 + N → (P.1, P.2 + 2) ∈ R →
      θ P = ph (zy (P.1, P.2 + 2)) * θ (P.1, P.2 + 2) := by
    intro N
    induction N with
    | zero => intro P hP h; have := hC P hP; push_cast at h; omega
    | succ N ih =>
      intro P hP h h2
      push_cast at h
      by_cases h1 : (P.1 + 2, P.2) ∈ R
      · have h3 := hR P hP h1 h2
        obtain ⟨c, hc, hz⟩ := hsq P hP h1 h2
        have e1 := ih (P.1 + 2, P.2) h1 (by dsimp only; omega) h3
        have e2 := hθ (P.1, P.2 + 2)
        dsimp only at e1 e2
        rw [ite_eq_left h3] at e2
        have e3 := congrArg ph hz
        rw [ph_mul, ph_mul, ph_mul, ph_pos hc, one_mul] at e3
        rw [hθ P, ite_eq_left h1, e1, e2, ← mul_assoc, ← mul_assoc, e3]
      · rw [hθ P, ite_eq_right h1, ite_eq_left h2]
  intro P hP h2
  rw [key ((C - (P.1 + P.2)).toNat + 1) P hP (by push_cast; omega) h2]
  exact hgood (hn _ h2)

end VolumeGap

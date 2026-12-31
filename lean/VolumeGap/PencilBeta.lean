/-
"The Volume Gap at Five-Valent Vertices", Theorem 7.1: the scalar `β_g` of `B` on the part of `V[M₀]` with
`G² = g (g + 1)` lies in `[0, 1]`, and it is positive exactly when `|s - j₅| ≤ g ≤ s + j₅`. The formula for `β_g` is
`pencilB_scalar` in `Pencil.lean`; the doubled spins are `S = 2s`, `a₅ = 2j₅`, `γ = 2g`.
-/
import VolumeGap.Pencil

namespace VolumeGap

open Matrix Finset Module

/-- `β_g = (s + j₅ + 1 - g)_{g - M₀} / (2s + 2)_{g - M₀}` of Theorem 7.1, with `M₀ = s - j₅`, `g = γ/2`. -/
noncomputable def pencilBeta (S a₅ γ : ℕ) : ℝ :=
  (∏ i ∈ range (((γ : ℤ) - S + a₅) / 2).toNat, (((S : ℝ) + a₅ - γ) / 2 + 1 + i)) /
    ∏ i ∈ range (((γ : ℤ) - S + a₅) / 2).toNat, ((S : ℝ) + 2 + i)

/-- `β_g ∈ [0, 1]`, and `β_g > 0` exactly for `g ≤ s + j₅`, for all `g ≥ |M₀|` with `g - M₀` integral. -/
theorem pencilBeta_mem {S a₅ γ : ℕ} (h1 : |(S : ℤ) - a₅| ≤ γ) (h2 : ((γ : ℤ) - S + a₅) % 2 = 0) :
    0 ≤ pencilBeta S a₅ γ ∧ pencilBeta S a₅ γ ≤ 1 ∧ (0 < pencilBeta S a₅ γ ↔ γ ≤ S + a₅) := by
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (γ : ℤ) = S - a₅ + 2 * r := ⟨(((γ : ℤ) - S + a₅) / 2).toNat, by omega⟩
  have hr' : (((γ : ℤ) - S + a₅) / 2).toNat = r := by omega
  have hc : ((S : ℝ) + a₅ - γ) / 2 = a₅ - r := by
    have : (γ : ℝ) = S - a₅ + 2 * r := by exact_mod_cast hr
    rw [this]; ring
  have hS : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have hD : 0 < ∏ i ∈ range r, ((S : ℝ) + 2 + i) := prod_pos fun i _ => by positivity
  rw [pencilBeta, hr', hc]
  rcases le_or_gt r a₅ with hle | hlt
  · have hra : (r : ℝ) ≤ a₅ := by exact_mod_cast hle
    have hN : 0 < ∏ i ∈ range r, ((a₅ : ℝ) - r + 1 + i) := prod_pos fun i _ => by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    refine ⟨(div_pos hN hD).le, (div_le_one hD).2 (prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_),
      ⟨fun _ => by omega, fun _ => div_pos hN hD⟩⟩
    · have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    · have : (a₅ : ℝ) ≤ S + r := by exact_mod_cast (by omega : a₅ ≤ S + r)
      linarith
  · have hN : ∏ i ∈ range r, ((a₅ : ℝ) - r + 1 + i) = 0 := by
      refine prod_eq_zero (i := r - a₅ - 1) (mem_range.2 (by omega)) ?_
      rw [Nat.cast_sub (by omega), Nat.cast_sub hlt.le]
      push_cast; ring
    rw [hN, zero_div]
    exact ⟨le_rfl, zero_le_one, ⟨fun h => absurd h (lt_irrefl _), fun h => by omega⟩⟩

/-- An eigenvalue of `J₊ J₋` is nonnegative. -/
lemma PencilAux.Sl2.eigenvalue_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P M : Module.End ℂ E} (hadj : ∀ x y, inner ℂ (P x) y = inner ℂ x (M y)) {x : E} {c : ℝ}
    (h : P (M x) = (c : ℂ) • x) (h0 : x ≠ 0) : 0 ≤ c := by
  have h1 : inner ℂ (M x) (M x) = (c : ℂ) * inner ℂ x x := by
    rw [← hadj, h, inner_smul_left, Complex.conj_ofReal]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖M x‖ ^ 2 = c * ‖x‖ ^ 2 := Complex.ofReal_injective (by push_cast at h1 ⊢; exact h1)
  have h3 : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 h0; positivity
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg ‖M x‖]

variable {S a₅ : ℕ} {a : Fin 3 → ℕ}

/-- The total spin `g` of a nonzero vector of weight `M₀ = s - j₅` is at least `|M₀|`, and `g - M₀` is an
integer. -/
lemma pencil_spin_ge {γ : ℕ} {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ pencilSpace S a₅ a)
    (hγ : toEuclideanLin (∑ k, gTot a k * gTot a k) v =
      (((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1)) • v) (h0 : v ≠ 0) :
    |(S : ℤ) - a₅| ≤ γ ∧ ((γ : ℤ) - S + a₅) % 2 = 0 := by
  obtain ⟨r, hr, -⟩ := pencilB_scalar hv hγ h0
  have hrep := PencilAux.gT_isRep a
  have hz : toEuclideanLin (PencilAux.gT a 2) v = (((S : ℂ) - a₅) / 2) • v := (mem_pencilSpace S a₅ a v).1 hv
  have e : jPlus (PencilAux.gT a) * jMinus (PencilAux.gT a) = (∑ k, gTot a k * gTot a k) -
      PencilAux.gT a 2 * PencilAux.gT a 2 + PencilAux.gT a 2 := by
    have h1 := hrep.ang.r10
    rw [Fin.sum_univ_three, gTot_eq]
    simp only [jMinus, jPlus, mul_sub, add_mul, mul_smul_comm, smul_mul_assoc, h1]
    match_scalars <;> (ring_nf; try simp only [Complex.I_sq]; try ring_nf)
  have h1 : toEuclideanLin (jPlus (PencilAux.gT a)) (toEuclideanLin (jMinus (PencilAux.gT a)) v) =
      ((((γ : ℝ) + (S - a₅)) / 2 * (((γ : ℝ) - (S - a₅)) / 2 + 1) : ℝ) : ℂ) • v := by
    rw [← PencilAux.op_mul, e, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hγ,
      PencilAux.op_mul, hz, map_smul, hz]
    push_cast; module
  have h2 := PencilAux.Sl2.eigenvalue_nonneg (PencilAux.op_adj' (PencilAux.jPlus_star hrep.herm)) h1 h0
  have hr' : (γ : ℝ) = S - a₅ + 2 * r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h3 : (0 : ℝ) ≤ γ + (S - a₅) := by
    have := nonneg_of_mul_nonneg_left h2 (by rw [hr']; linarith)
    linarith
  have h4 : (0 : ℤ) ≤ γ + (S - a₅) := by exact_mod_cast h3
  exact ⟨abs_le.2 ⟨by omega, by omega⟩, by omega⟩

/-- **Theorem 7.1**, the scalar `β_g`: on the part of `V[M₀]` with `G² = g (g + 1)`, `g = γ/2`, `B` is the scalar
`β_g`. If this part is not zero, then `β_g ∈ [0, 1]`, and `β_g > 0` exactly when `|s - j₅| ≤ g ≤ s + j₅`. -/
theorem pencilB_beta (S a₅ : ℕ) (a : Fin 3 → ℕ) (γ : ℕ) :
    (∀ v ∈ pencilSpace S a₅ a, toEuclideanLin (∑ k, gTot a k * gTot a k) v =
        (((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1)) • v →
      toEuclideanLin (pencilB S a) v = (pencilBeta S a₅ γ : ℂ) • v) ∧
    ((∃ v ∈ pencilSpace S a₅ a, v ≠ 0 ∧ toEuclideanLin (∑ k, gTot a k * gTot a k) v =
        (((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1)) • v) →
      pencilBeta S a₅ γ ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < pencilBeta S a₅ γ ↔ |(S : ℝ) / 2 - a₅ / 2| ≤ γ / 2 ∧ (γ : ℝ) / 2 ≤ S / 2 + a₅ / 2)) := by
  constructor
  · intro v hv hγ
    by_cases h0 : v = 0
    · rw [h0, map_zero, smul_zero]
    obtain ⟨r, hr, h⟩ := pencilB_scalar hv hγ h0
    rw [h, pencilBeta, show (((γ : ℤ) - S + a₅) / 2).toNat = r by omega]
  · rintro ⟨v, hv, h0, hγ⟩
    obtain ⟨h1, h2⟩ := pencil_spin_ge hv hγ h0
    obtain ⟨b0, b1, b2⟩ := pencilBeta_mem h1 h2
    have h1' : |(S : ℝ) - a₅| ≤ γ := by exact_mod_cast h1
    have e1 : |(S : ℝ) / 2 - a₅ / 2| ≤ γ / 2 := by
      rw [← sub_div, abs_div, abs_two]; linarith
    refine ⟨⟨b0, b1⟩, b2.trans ⟨fun h => ⟨e1, ?_⟩, fun h => ?_⟩⟩
    · have : (γ : ℝ) ≤ S + a₅ := by exact_mod_cast h
      linarith
    · have : (γ : ℝ) ≤ S + a₅ := by linarith [h.2]
      exact_mod_cast this

end VolumeGap

/-
Proposition H.1 as an interface: on the coefficients of an invariant vector in the basis `𝔅₂` the operator `X - Y`
is the ladder `sixEqL`, `sixEqR` with entries of the moduli `SixData`.
-/
import VolumeGap.SixRung

namespace VolumeGap

open Matrix Finset Racah

namespace IsSixBasis

variable {n : ℕ} {e : SixSite → SpinIndex (sixSp n) → ℂ} (h : IsSixBasis n e)
include h

omit h in
lemma mul_star_norm (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma XX_block (hn : 1 ≤ n) {p q : SixSite} (hp : p.2.1 ≤ n) :
    sixBr e (opX n * opX n) p q =
      sixBr e (opX n) p (!p.1, p.2.1, false) * star (sixBr e (opX n) q (!p.1, p.2.1, false)) +
      sixBr e (opX n) p (!p.1, p.2.1, true) * star (sixBr e (opX n) q (!p.1, p.2.1, true)) := by
  rw [h.br_mul _ scalarX, sum_block hp (ρ := !p.1) (i := p.2.1) (fun r hr => ?_), X_symm q, X_symm q]
  by_contra hne
  have := h.X_rule hn (left_ne_zero_of_mul hne)
  exact hr ⟨by rw [this.1, Bool.not_not], this.2.symm⟩

/-- The squared norm of a row of a rung. -/
lemma X_row (hn : 1 ≤ n) {p : SixSite} (hp : SixValid n p) :
    ((16 * (‖sixBr e (opX n) p (!p.1, p.2.1, false)‖ ^ 2 + ‖sixBr e (opX n) p (!p.1, p.2.1, true)‖ ^ 2) : ℝ) : ℂ) =
      (n : ℂ) ^ 2 / 2 + n - (2 * valC n p.1 - 1) * sixBr e (opKK n) p p := by
  have h1 := h.XX hn p p
  rw [h.XX_block hn hp.1, mul_star_norm, mul_star_norm] at h1
  push_cast at h1 ⊢
  rw [h1]
  simp [hp]

lemma K_plus (i : ℕ) (hi : i ≤ n) (s : Bool) : sixBr e (opKK n) (true, i, s) (true, i, s) =
    if s then -((i : ℂ) + 1) / 2 else ((i : ℂ) + 1) / 2 := by
  have h1 := h.K_diag (p := (true, i, s)) ⟨hi, by simp⟩
  have hi0 : (i : ℂ) + 1 ≠ 0 := by exact_mod_cast i.succ_ne_zero
  cases s
  · simp only [valH, sixC, cas, ite_true, Bool.false_eq_true, ite_false] at h1 ⊢
    push_cast at h1
    refine mul_left_cancel₀ hi0 ?_
    linear_combination -h1 / 2
  · simp only [valH, sixC, cas, ite_true] at h1 ⊢
    push_cast at h1
    refine mul_left_cancel₀ hi0 ?_
    linear_combination h1 / 2

lemma K_minus (hn : 1 ≤ n) (i : ℕ) (s : Bool) (hv : SixValid n (false, i, s)) :
    ((i : ℂ) + 1) * sixBr e (opKK n) (false, i, s) (false, i, s) =
    if s then ((n : ℂ) + 1 - (i + 1) ^ 2) / 2 else -((n : ℂ) + 1 - (i + 1) ^ 2) / 2 := by
  have h1 := h.K_diag hv
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases s
  · simp only [valH, sixC, cas, Bool.false_eq_true, ite_false, Nat.add_sub_cancel] at h1 ⊢
    push_cast at h1 ⊢
    linear_combination -h1 / 2
  · simp only [valH, sixC, cas, ite_true, Bool.false_eq_true, ite_false, Nat.add_sub_cancel] at h1 ⊢
    push_cast at h1 ⊢
    linear_combination h1 / 2

/-- The rung of the block `i` has rank two: `X = x (u₊ u₋* + u₋ u₊*)`. -/
theorem rung (hn : 1 ≤ n) (i : ℕ) (hi : i ≤ n) :
    ∃ u v : Bool → ℂ, ‖u false‖ ^ 2 = ((n : ℝ) + 1 - i) / (2 * n + 4) ∧
      ‖u true‖ ^ 2 = ((n : ℝ) + 3 + i) / (2 * n + 4) ∧
      ‖v false‖ ^ 2 = ((n : ℝ) + 2 + i) * i / (n * (2 * i + 2)) ∧
      ‖v true‖ ^ 2 = ((n : ℝ) - i) * (i + 2) / (n * (2 * i + 2)) ∧
      ∀ s t, sixBr e (opX n) (true, i, s) (false, i, t) = sixX n * u s * star (v t) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx2 : sixX n ^ 2 = (n : ℝ) * (n + 2) / 16 := by
    rw [sixX, div_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hi0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  let a : Bool → ℝ := fun s => if s then ((n : ℝ) + 3 + i) / (2 * n + 4) else ((n : ℝ) + 1 - i) / (2 * n + 4)
  let b : Bool → ℝ := fun s => if s then ((n : ℝ) - i) * (i + 2) / (n * (2 * i + 2)) else
    ((n : ℝ) + 2 + i) * i / (n * (2 * i + 2))
  have hvp : ∀ s, SixValid n (true, i, s) := fun s => ⟨hi, by simp⟩
  suffices hex : ∃ u v : Bool → ℂ, (∀ s, ‖u s‖ ^ 2 = a s) ∧ (∀ s, ‖v s‖ ^ 2 = b s) ∧
      ∀ s t, sixBr e (opX n) (true, i, s) (false, i, t) = sixX n * u s * star (v t) by
    obtain ⟨u, v, hu, hv, hB⟩ := hex
    exact ⟨u, v, hu false, hu true, hv false, hv true, hB⟩
  refine six_rank_one (sixX_pos hn) (a := a) (b := b)
    (B := fun s t => sixBr e (opX n) (true, i, s) (false, i, t)) ?_ ?_ ?_ ?_ ?_
  · simp only [a, ite_true, Bool.false_eq_true, ite_false]
    rw [← add_div, div_eq_one_iff_eq (by positivity)]; ring
  · simp only [b, ite_true, Bool.false_eq_true, ite_false]; field_simp; ring
  · intro s
    have h1 := h.X_row hn (hvp s)
    rw [h.K_plus i hi s] at h1
    simp only [valC, ite_true, Bool.not_true] at h1
    have h2 : 16 * (‖sixBr e (opX n) (true, i, s) (false, i, false)‖ ^ 2 +
        ‖sixBr e (opX n) (true, i, s) (false, i, true)‖ ^ 2) = (n : ℝ) ^ 2 / 2 + n -
          n * (if s then -((i : ℝ) + 1) / 2 else ((i : ℝ) + 1) / 2) := by
      apply Complex.ofReal_injective
      rw [h1]
      cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> push_cast <;> ring
    rw [hx2]
    have e0 : (n : ℝ) * (n + 2) / 16 * (((n : ℝ) + 1 - i) / (2 * n + 4)) = n * (n + 1 - i) / 32 := by
      field_simp; ring
    have e1 : (n : ℝ) * (n + 2) / 16 * (((n : ℝ) + 3 + i) / (2 * n + 4)) = n * (n + 3 + i) / 32 := by
      field_simp; ring
    cases s <;> simp only [a, ite_true, Bool.false_eq_true, ite_false] at h2 ⊢
    · rw [e0]; linarith
    · rw [e1]; linarith
  · intro s
    have hsym : ∀ t, ‖sixBr e (opX n) (true, i, t) (false, i, s)‖ = ‖sixBr e (opX n) (false, i, s) (true, i, t)‖ :=
      fun t => by rw [X_symm (true, i, t), norm_star]
    simp only [hsym]
    by_cases hval : SixValid n (false, i, s)
    · have h1 := h.X_row hn hval
      have h3 := h.K_minus hn i s hval
      simp only [valC, Bool.false_eq_true, ite_false, Bool.not_false] at h1
      have h2 : ((i : ℝ) + 1) * (16 * (‖sixBr e (opX n) (false, i, s) (true, i, false)‖ ^ 2 +
          ‖sixBr e (opX n) (false, i, s) (true, i, true)‖ ^ 2)) = ((i : ℝ) + 1) * ((n : ℝ) ^ 2 / 2 + n) +
          (n + 2) * (if s then ((n : ℝ) + 1 - (i + 1) ^ 2) / 2 else -((n : ℝ) + 1 - (i + 1) ^ 2) / 2) := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_mul, h1]
        have h4 : ((if s then ((n : ℝ) + 1 - (i + 1) ^ 2) / 2 else -((n : ℝ) + 1 - (i + 1) ^ 2) / 2 : ℝ) : ℂ) =
            ((i : ℂ) + 1) * sixBr e (opKK n) (false, i, s) (false, i, s) := by
          rw [h3]; cases s <;> simp
        rw [Complex.ofReal_add (((i : ℝ) + 1) * ((n : ℝ) ^ 2 / 2 + n)), Complex.ofReal_mul ((n : ℝ) + 2), h4]
        push_cast
        ring
      rw [hx2]
      refine mul_left_cancel₀ (show (16 * ((i : ℝ) + 1)) ≠ 0 by positivity) ?_
      have e0 : 16 * ((i : ℝ) + 1) * (n * (n + 2) / 16 * (((n : ℝ) + 2 + i) * i / (n * (2 * i + 2)))) =
          (n + 2) * ((n + 2 + i) * i) / 2 := by field_simp
      have e1 : 16 * ((i : ℝ) + 1) * (n * (n + 2) / 16 * (((n : ℝ) - i) * (i + 2) / (n * (2 * i + 2)))) =
          (n + 2) * ((n - i) * (i + 2)) / 2 := by field_simp
      cases s <;> simp only [b, ite_true, Bool.false_eq_true, ite_false] at h2 ⊢
      · rw [e0]; linarith
      · rw [e1]; linarith
    · have hz : ∀ t, sixBr e (opX n) (false, i, s) t = 0 := fun t => by simp [sixBr, h.invalid _ hval]
      rw [hz, hz]
      cases s
      · have : i = 0 := by
          by_contra h0
          exact hval ⟨hi, fun _ => ⟨fun _ => by change 1 ≤ i; omega, by simp⟩⟩
        subst this
        simp [b]
      · have : i = n := by
          by_contra h0
          exact hval ⟨hi, fun _ => ⟨by simp, fun _ => by change i < n; omega⟩⟩
        subst this
        simp [b]
  · -- the determinant
    have N : ∀ s t, 16 * (sixBr e (opX n) (true, i, s) (false, i, false) *
        star (sixBr e (opX n) (true, i, t) (false, i, false)) + sixBr e (opX n) (true, i, s) (false, i, true) *
        star (sixBr e (opX n) (true, i, t) (false, i, true))) = ((n : ℂ) ^ 2 / 2 + n) *
          (if s = t then 1 else 0) - n * sixBr e (opKK n) (true, i, s) (true, i, t) := by
      intro s t
      have h1 := h.XX hn (true, i, s) (true, i, t)
      rw [h.XX_block hn hi] at h1
      simp only [valC, ite_true, Bool.not_true] at h1
      rw [h1]
      simp only [Prod.mk.injEq, true_and, hvp s, and_true]
      ring
    have k0 := h.K_plus i hi false
    have k1 := h.K_plus i hi true
    have k2 := h.K_two hn (hvp false)
    dsimp only at k2
    rw [k0] at k2
    simp only [valC, cas, ite_true, Bool.false_eq_true, ite_false] at k0 k1 k2
    have n00 := N false false
    have n01 := N false true
    have n10 := N true false
    have n11 := N true true
    rw [k0] at n00
    rw [k1] at n11
    simp only [ite_true, reduceCtorEq, ite_false, mul_zero, zero_sub, mul_one] at n00 n01 n10 n11
    set A := sixBr e (opX n) (true, i, false) (false, i, false)
    set B := sixBr e (opX n) (true, i, false) (false, i, true)
    set C := sixBr e (opX n) (true, i, true) (false, i, false)
    set D := sixBr e (opX n) (true, i, true) (false, i, true)
    have hz : (A * D - B * C) * star (A * D - B * C) = 0 := by
      have e1 : 256 * ((A * D - B * C) * star (A * D - B * C)) =
          (16 * (A * star A + B * star B)) * (16 * (C * star C + D * star D)) -
            (16 * (A * star C + B * star D)) * (16 * (C * star A + D * star B)) := by
        simp only [star_sub, star_mul']; ring
      rw [n00, n01, n10, n11] at e1
      have e2 : 256 * ((A * D - B * C) * star (A * D - B * C)) = 0 := by
        rw [e1]; linear_combination -(n : ℂ) ^ 2 * k2
      exact (mul_eq_zero.1 e2).resolve_left (by norm_num)
    rcases mul_eq_zero.1 hz with h0 | h0
    · exact sub_eq_zero.1 h0
    · exact sub_eq_zero.1 (star_eq_zero.1 h0)

/-- The dimers. -/
theorem dimer (hn : 1 ≤ n) (ρ : Bool) (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ n) :
    ‖sixBr e (opY n) (ρ, i, false) (ρ, i - 1, true)‖ ^ 2 =
      ((n : ℝ) + 1 - i) * (n + 2 + i) * i * (i + 1) / 16 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hq : SixValid n (ρ, j, true) := ⟨by change j ≤ n; omega, fun _ => ⟨by simp, fun _ => by change j < n; omega⟩⟩
  have hp : SixValid n (ρ, j + 1, false) := ⟨hi, fun _ => ⟨fun _ => by change 1 ≤ j + 1; omega, by simp⟩⟩
  have h2 : sixBr e (opY n * opY n) (ρ, j, true) (ρ, j, true) =
      ((‖sixBr e (opY n) (ρ, j + 1, false) (ρ, j, true)‖ ^ 2 : ℝ) : ℂ) := by
    rw [h.br_mul _ scalarY, sum_eq_single (ρ, j + 1, false)]
    · rw [Y_symm (ρ, j + 1, false), mul_comm, mul_star_norm]
    · intro r _ hr
      by_contra hne
      obtain ⟨a1, a2⟩ := h.Y_rule hn (right_ne_zero_of_mul hne)
      obtain ⟨r1, r2, r3⟩ := r
      dsimp only at a1 a2
      rcases a2 with ⟨a2, -, a3⟩ | ⟨-, a2, -⟩
      · exact hr (by rw [a1, a2, a3])
      · exact absurd a2 (by simp)
    · exact fun h' => absurd (mem_box hp) h'
  have h3 := triple_sq_mulVec (sixSp n) (I := 1) (K := 3) (L := 4) (by decide) (by decide) (by decide) rfl
    (h.cas245 (ρ, j, true))
  have e1 : ((-4 * Complex.I) • tripleProduct (sixSp n) 1 3 4)ᴴ * ((-4 * Complex.I) • tripleProduct (sixSp n) 1 3 4) =
      (16 : ℂ) • (opY n * opY n) := by
    rw [conjTranspose_smul, tripleProduct_isHermitian _ (by decide) (by decide) (by decide), smul_mul_smul_comm]
    change _ • (opY n * opY n) = _
    congr 1
    simp only [star_mul', star_neg, Complex.star_def, Complex.conj_I, map_ofNat]
    linear_combination -16 * Complex.I_mul_I
  rw [e1] at h3
  have h4 := congrArg (fun v => star (e (ρ, j, true)) ⬝ᵥ v) h3
  dsimp only at h4
  rw [smul_mulVec, dotProduct_smul, dotProduct_smul, h.orth, smul_eq_mul, smul_eq_mul] at h4
  simp only [hq, and_self, ite_true, mul_one] at h4
  change 16 * sixBr e (opY n * opY n) (ρ, j, true) (ρ, j, true) = _ at h4
  rw [h2] at h4
  apply Complex.ofReal_injective
  refine mul_left_cancel₀ (show (16 : ℂ) ≠ 0 by norm_num) ?_
  rw [h4]
  change 4 * (cas n + 1 / 4) * (cas (n + 1) + 1 / 4) - (cas (sixH j true) - (cas n + cas (n + 1) + 1 / 4)) ^ 2 = _
  simp only [cas, sixH, ite_true]
  push_cast
  ring

/-- **Proposition H.1.** -/
theorem ladder (hn : 1 ≤ n) : ∃ uL uR η : Bool → ℕ → ℂ, SixData n uL uR η ∧
    ∀ φ, (∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ φ = 0) → ∀ ρ i, i ≤ n →
      star (e (ρ, i, false)) ⬝ᵥ ((opX n - opY n) *ᵥ φ) = sixEqL n uL uR η (fun ρ i => star (e (ρ, i, false)) ⬝ᵥ φ)
        (fun ρ i => star (e (ρ, i, true)) ⬝ᵥ φ) ρ i ∧
      star (e (ρ, i, true)) ⬝ᵥ ((opX n - opY n) *ᵥ φ) = sixEqR n uL uR η (fun ρ i => star (e (ρ, i, false)) ⬝ᵥ φ)
        (fun ρ i => star (e (ρ, i, true)) ⬝ᵥ φ) ρ i := by
  choose! u v hu0 hu1 hv0 hv1 hB using h.rung hn
  let η : Bool → ℕ → ℂ := fun ρ i => if 1 ≤ i ∧ i ≤ n then sixBr e (opY n) (ρ, i, false) (ρ, i - 1, true) else 0
  have hη1 : ∀ ρ i, 1 ≤ i → i ≤ n → η ρ i = sixBr e (opY n) (ρ, i, false) (ρ, i - 1, true) := fun ρ i h1 h2 => by
    simp [η, h1, h2]
  refine ⟨fun ρ i => if ρ then u i false else v i false, fun ρ i => if ρ then u i true else v i true, η,
    ⟨fun i hi => hu0 i hi, fun i hi => hu1 i hi, fun i hi => hv0 i hi, fun i hi => hv1 i hi, fun ρ i hi => ?_⟩, ?_⟩
  · by_cases hc : 1 ≤ i ∧ i ≤ n
    · rw [hη1 ρ i hc.1 hc.2, h.dimer hn ρ i hc.1 hc.2]
    · simp only [η, hc, ite_false, norm_zero]
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · simp
      · have : i = n + 1 := by omega
        subst this
        push_cast; ring
  · intro φ hφ ρ i hi
    -- the coefficients of `(X - Y) φ`
    have key : ∀ p, star (e p) ⬝ᵥ ((opX n - opY n) *ᵥ φ) = ∑ q ∈ sixBox n, sixBr e (opX n) p q *
        (star (e q) ⬝ᵥ φ) - ∑ q ∈ sixBox n, sixBr e (opY n) p q * (star (e q) ⬝ᵥ φ) := by
      intro p
      conv_lhs => rw [h.complete φ hφ]
      rw [mulVec_sum, dotProduct_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [mulVec_smul, dotProduct_smul, sub_mulVec, dotProduct_sub, smul_eq_mul, sixBr, sixBr]; ring
    have hX : ∀ s, ∑ q ∈ sixBox n, sixBr e (opX n) (ρ, i, s) q * (star (e q) ⬝ᵥ φ) =
        sixBr e (opX n) (ρ, i, s) (!ρ, i, false) * (star (e (!ρ, i, false)) ⬝ᵥ φ) +
        sixBr e (opX n) (ρ, i, s) (!ρ, i, true) * (star (e (!ρ, i, true)) ⬝ᵥ φ) := by
      intro s
      refine sum_block hi fun r hr => ?_
      by_contra hne
      have := h.X_rule hn (left_ne_zero_of_mul hne)
      exact hr ⟨by rw [show ρ = !r.1 from this.1, Bool.not_not], this.2.symm⟩
    have hB' : ∀ s t, sixBr e (opX n) (false, i, s) (true, i, t) = sixX n * v i s * star (u i t) := by
      intro s t
      rw [X_symm (true, i, t), hB i hi]
      rw [star_mul', star_mul', star_star, show star (sixX n : ℂ) = sixX n from Complex.conj_ofReal _]
      ring
    constructor
    · rw [key, hX, sixEqL]
      congr 1
      · cases ρ
        · simp only [Bool.not_false, hB', sixQ, ite_true, Bool.false_eq_true, ite_false]; ring
        · simp only [Bool.not_true, hB i hi, sixQ, ite_true, Bool.false_eq_true, ite_false]; ring
      · by_cases h1 : 1 ≤ i
        · rw [hη1 ρ i h1 hi]
          refine sum_eq_single (ρ, i - 1, true) (fun r _ hr => ?_) (fun h' => ?_)
          · by_contra hne
            obtain ⟨a1, a2⟩ := h.Y_rule hn (left_ne_zero_of_mul hne)
            obtain ⟨r1, r2, r3⟩ := r
            dsimp only at a1 a2
            rcases a2 with ⟨-, a2, a3⟩ | ⟨a2, -, -⟩
            · exact hr (by rw [a1, a2, show i - 1 = r2 by omega])
            · exact absurd a2 (by simp)
          · exact absurd (mem_box ⟨by change i - 1 ≤ n; omega, fun _ => ⟨by simp, fun _ => by
              change i - 1 < n; omega⟩⟩) h'
        · have : η ρ i = 0 := by simp [η, h1]
          rw [this, zero_mul]
          refine sum_eq_zero fun r _ => ?_
          by_contra hne
          obtain ⟨-, a2⟩ := h.Y_rule hn (left_ne_zero_of_mul hne)
          dsimp only at a2
          rcases a2 with ⟨-, -, a3⟩ | ⟨a2, -, -⟩
          · omega
          · exact absurd a2 (by simp)
    · rw [key, hX, sixEqR]
      congr 1
      · cases ρ
        · simp only [Bool.not_false, hB', sixQ, ite_true, Bool.false_eq_true, ite_false]; ring
        · simp only [Bool.not_true, hB i hi, sixQ, ite_true, Bool.false_eq_true, ite_false]; ring
      · have hrule : ∀ r : SixSite, sixBr e (opY n) (ρ, i, true) r * (star (e r) ⬝ᵥ φ) ≠ 0 →
            r = (ρ, i + 1, false) := by
          intro r hne
          obtain ⟨a1, a2⟩ := h.Y_rule hn (left_ne_zero_of_mul hne)
          obtain ⟨r1, r2, r3⟩ := r
          dsimp only at a1 a2
          rcases a2 with ⟨a2, -, -⟩ | ⟨-, a2, a3⟩
          · exact absurd a2 (by simp)
          · rw [a1, a2, a3]
        by_cases h1 : i + 1 ≤ n
        · rw [hη1 ρ (i + 1) (by omega) h1, Nat.add_sub_cancel, ← Y_symm]
          refine sum_eq_single (ρ, i + 1, false) (fun r _ hr => ?_) (fun h' => ?_)
          · by_contra hne; exact hr (hrule r hne)
          · exact absurd (mem_box ⟨h1, fun _ => ⟨fun _ => by change 1 ≤ i + 1; omega, by simp⟩⟩) h'
        · have : η ρ (i + 1) = 0 := by simp only [η, h1, and_false, ite_false]
          rw [this, star_zero, zero_mul]
          refine sum_eq_zero fun r hr => ?_
          by_contra hne
          rw [hrule r hne] at hr
          simp only [sixBox, mem_product, mem_univ, mem_range, true_and, and_true] at hr
          omega

end IsSixBasis

end VolumeGap

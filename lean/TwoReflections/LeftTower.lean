/-
"Two Reflections at Fixed Common Spin", the left problem for `J ≥ r`: the expansion in two waves for all levels (`tower`), by induction from `J = r`.
-/
import TwoReflections.LeftRaiseNext
import TwoReflections.LeftMain

namespace TwoReflections.Left

open Approx Filter Asymptotics Complex

variable {P : ℝ}

/-! ### The reflection coefficient -/

lemma norm_div_conj (z : ℂ) : ‖z / (starRingEnd ℂ) z‖ ≤ 1 := by
  rw [norm_div, RCLike.norm_conj]; exact div_self_le_one _

lemma norm_conj_div (z : ℂ) : ‖(starRingEnd ℂ) z / z‖ ≤ 1 := by
  rw [norm_div, RCLike.norm_conj]; exact div_self_le_one _

lemma gammaH_conj (l p : ℝ) : Gamma ((1 + l - p * I) / 2) = (starRingEnd ℂ) (Gamma ((1 + l + p * I) / 2)) := by
  rw [← Gamma_conj]; congr 1
  simp only [map_div₀, map_add, map_mul, map_one, conj_ofReal, conj_I, map_ofNat]; ring

lemma norm_gammaH {l p : ℝ} (hp : p ≠ 0) : ‖gammaH l p‖ = 1 := by
  have h : Gamma ((1 + l + p * I) / 2) ≠ 0 := by
    have := half_Gamma_ne (y := p * I) (by simpa using hp) (1 + l)
    push_cast at this; exact this
  rw [gammaH, gammaH_conj, norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 h)]

lemma norm_gammaWV (J r p : ℝ) : ‖gammaWV J r p‖ ≤ 1 := by
  have c : ∀ b : ℝ, Gamma (b - p * I) = (starRingEnd ℂ) (Gamma (b + p * I)) := fun b => by
    rw [← Gamma_conj]; congr 1; simp only [map_add, map_mul, conj_ofReal, conj_I]; ring
  have a1 := c (J + 1)
  have a2 := c r
  have a3 := c (1 + r)
  push_cast at a1 a2 a3
  rw [gammaWV, a1, a2, a3, ← map_mul, norm_mul]
  exact mul_le_one₀ (norm_conj_div _) (norm_nonneg _) (norm_div_conj _)

lemma norm_reflLeft (S a dn R : ℕ) {p : ℝ} (hp : p ≠ 0) : ‖reflLeft S a dn R p‖ ≤ 1 := by
  rw [reflLeft, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_gammaH hp, norm_gammaH hp, norm_gammaH hp, norm_gammaH hp]
  simpa using norm_gammaWV _ _ _

/-- The step of the reflection coefficient. -/
lemma reflLeft_step (S a dn R : ℕ) (p : ℝ) : (S / 2 + 1 + p * I) * reflLeft (S + 2) a dn R p = (S / 2 + 1 - p * I) * reflLeft S a dn R p := by
  have ne : ∀ q : ℝ, (S / 2 + 1 + q * I : ℂ) ≠ 0 := fun q h => by
    have := congrArg re h
    simp only [add_re, div_ofNat_re, natCast_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, zero_re] at this
    have : (0 : ℝ) < S / 2 + 1 := by positivity
    linarith
  have n1 := ne p
  have n2 := ne (-p)
  rw [show (S / 2 + 1 + (-p : ℝ) * I : ℂ) = S / 2 + 1 - p * I by push_cast; ring] at n2
  have g1 := Gamma_add_one _ n1
  have g2 := Gamma_add_one _ n2
  rw [reflLeft, reflLeft, gammaWV, gammaWV]
  push_cast
  rw [show ((S + 2 : ℂ) / 2 + 1 + p * I) = S / 2 + 1 + p * I + 1 by ring, show ((S + 2 : ℂ) / 2 + 1 - p * I) = S / 2 + 1 - p * I + 1 by ring, g1, g2]
  rw [mul_div_mul_comm]
  have := mul_div_cancel₀ (S / 2 + 1 - p * I : ℂ) n1
  generalize (S / 2 + 1 - p * I : ℂ) / (S / 2 + 1 + p * I) = q at *
  linear_combination (-(Gamma (S / 2 + 1 - p * I) / Gamma (S / 2 + 1 + p * I) *
    (Gamma ((R / 2 : ℂ) + p * I) * Gamma (1 + (R / 2 : ℂ) + p * I) / (Gamma ((R / 2 : ℂ) - p * I) * Gamma (1 + (R / 2 : ℂ) - p * I)))) /
    (gammaH (dn / 2 - a - R / 2) p * gammaH (dn / 2 - a + R / 2) p * (gammaH (dn / 2 + a - R / 2) p * gammaH (dn / 2 + a + R / 2) p))) * this

/-! ### Bounded families -/

/-- Every value is bounded, uniformly in `p`. -/
def Bd (P : ℝ) (G : ℝ → Fun) : Prop := ∀ i k, ∃ C, ∀ p, 0 < p → p ≤ P → ‖G p i k‖ ≤ C

lemma Bd.raise {S : ℕ} {m dn : ℤ} {G : ℝ → Fun} (h : Bd P G) : Bd P (raiseG S m dn G) := fun i k => by
  obtain ⟨C₁, h1⟩ := h (i - 1) k
  obtain ⟨C₂, h2⟩ := h (i + 1) k
  obtain ⟨C₃, h3⟩ := h i (k - 1)
  obtain ⟨C₄, h4⟩ := h i (k + 1)
  refine ⟨‖rW (m : ℂ) i‖ * C₁ + ‖rE (m : ℂ) i‖ * C₂ + ‖rS (dn / 2 : ℂ) (off S + k)‖ * C₃ + ‖rN (dn / 2 : ℂ) (off S + k)‖ * C₄, fun p hp hp' => ?_⟩
  have H : ‖Left.raise (off S) m (dn / 2) (G p) i k‖ ≤ ‖rW (m : ℂ) i‖ * C₁ + ‖rE (m : ℂ) i‖ * C₂ + ‖rS (dn / 2 : ℂ) (off S + k)‖ * C₃ + ‖rN (dn / 2 : ℂ) (off S + k)‖ * C₄ := by
    rw [Left.raise]
    refine norm_add₄_le.trans ?_
    simp only [norm_mul]
    gcongr
    exacts [h1 p hp hp', h2 p hp hp', h3 p hp hp', h4 p hp hp']
  rw [raiseG]
  by_cases hg : OnGrid (S + 2) m dn i k
  · rw [cut_on hg]; exact H
  · rw [cut_off hg, norm_zero]; exact (norm_nonneg _).trans H

/-- What is proved for each level. -/
structure Tow (S R a dn : ℕ) (κ : ℤ) (P : ℝ) (G : ℝ → Fun) (α β : ℝ → ℂ) (c₀ : ℝ) : Prop where
  lev : Lev S R (-a) dn κ P G α β
  bd : Bd P G
  pos : 0 < c₀
  low : ∀ p, 0 < p → p ≤ P → c₀ ≤ ‖α p‖
  refl : ∀ p, 0 < p → p ≤ P → β p = -reflLeft S a dn R p * α p

lemma IsLeft.smul {S R : ℕ} {m dn : ℤ} {x : ℂ} {g : Fun} (h : IsLeft S m dn R x g) (c : ℂ) : IsLeft S m dn R x fun i k => c * g i k where
  support i k hk := by rw [h.support i k hk, mul_zero]
  eqM i k hk := by
    have := h.eqM i k hk
    rw [opM] at this ⊢; linear_combination c * this
  eqC i k hk := by
    have := h.eqC i k hk
    rw [opC] at this ⊢; linear_combination c * this

/-- The first level. -/
theorem tower_base {S a dn : ℕ} {κ : ℤ} (hS : 0 < S) (hpar : dn % 2 = S % 2) (hκ : 2 * κ = S + 4 - 2 * a + dn) (P : ℝ) : ∃ G α β c₀, Tow S S a dn κ P G α β c₀ := by
  obtain ⟨G, hF, K, c₀, t₀, hK, hc, H⟩ := left_main (κ := κ) hS (a := a) (dn := dn) hpar hκ P
  choose! v hv H using H
  have v0 : ∀ p, 0 < p → p ≤ P → v p ≠ 0 := fun p hp hp' => norm_pos_iff.1 (hc.trans_le (hv p hp hp'))
  have B1 : (fun z : ℝ × ℕ => (1 : ℂ)) =O[lim P] fun _ => (1 : ℝ) := isBigO_const_const _ one_ne_zero _
  have B2 : (fun z : ℝ × ℕ => -reflLeft S a dn S z.1) =O[lim P] fun _ => (1 : ℝ) :=
    IsBigO.of_bound 1 (lim_iff.2 ⟨0, fun p hp hp' t _ => by simpa using norm_reflLeft S a dn S hp.ne'⟩)
  refine ⟨fun p i k => (v p)⁻¹ * G (p * I) i k, fun _ => 1, fun p => -reflLeft S a dn S p, 1, ⟨fun p hp hp' => ?_, B1, B2, fun j => ?_, fun j hj => ?_⟩, fun i k => ?_, one_pos,
    fun p _ _ => by simp, fun p _ _ => by simp⟩
  · exact IsLeft.smul ⟨hF.supp _, hF.eqM _, hF.eqC _⟩ _
  · rcases Nat.lt_or_ge S j with hj | hj
    · refine (app_const 0).congr (Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => by rw [pr_out le_rfl rfl hj, zero_mul])
      rw [qf, hF.supp _ _ _ fun hh => ?_, mul_zero, mul_zero]
      have := (abs_le.1 hh.2.2.1).2
      push_cast at this
      omega
    · -- the waves at the row `nu`
      have w1 := (wave_at (P := P) (-1) ((j / 2 : ℕ) + S + 2))
      have w2 := (wave_at (P := P) 1 ((j / 2 : ℕ) + S + 2))
      have W := (app_const (P := P) (pr S S j)).mul (w1.add (((app_const ((-1) ^ j)).mul (app_self B2)).mul w2))
      refine App.congr (F := fun z => (qf S κ (fun p i k => (v p)⁻¹ * G (p * I) i k) j z -
        pr S S j * ((((z.2 : ℝ) + ((j / 2 : ℕ) + S + 2) : ℝ) : ℂ) ^ (((-1 * z.1 : ℝ) : ℂ) * I) + (-1) ^ j * -reflLeft S a dn S z.1 * (((z.2 : ℝ) + ((j / 2 : ℕ) + S + 2) : ℝ) : ℂ) ^ (((1 * z.1 : ℝ) : ℂ) * I))) +
        pr S S j * ((((z.2 : ℝ) + ((j / 2 : ℕ) + S + 2) : ℝ) : ℂ) ^ (((-1 * z.1 : ℝ) : ℂ) * I) + (-1) ^ j * -reflLeft S a dn S z.1 * (((z.2 : ℝ) + ((j / 2 : ℕ) + S + 2) : ℝ) : ℂ) ^ (((1 * z.1 : ℝ) : ℂ) * I)))
        (A := fun z => 0 + pr S S j * (wave (-1) z + (-1) ^ j * -reflLeft S a dn S z.1 * wave 1 z)) (App.add (app_iff_bound ⟨S.choose j * (K / c₀), t₀, fun p hp hp' t ht => ?_⟩ (isBigO_const_const _ one_ne_zero _)) W)
        (Eventually.of_forall fun z => by ring) (Eventually.of_forall fun z => by simp only [ww]; ring)
      have E := H p hp hp' (t + j / 2) (by omega) j hj
      have s1 : si (t + j / 2) j = (t : ℤ) + j := by unfold si; push_cast; omega
      have s2 : sk S (t + j / 2) j = (t : ℤ) + (S / 2 : ℕ) := by unfold sk; push_cast; omega
      have cj : ((S.choose j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
      have cj' : (0 : ℝ) < S.choose j := by exact_mod_cast (Nat.choose_pos hj)
      have n1 : nu S (t + j / 2) = (t : ℝ) + ((j / 2 : ℕ) + S + 2) := by unfold nu; push_cast; ring
      rw [qv, s1, s2, ni_eq, n1] at E
      simp only [qf]
      rw [sub_zero, pr_self]
      have vp := hv p hp hp'
      have v1 := v0 p hp hp'
      have x1 : (((-1 * p : ℝ) : ℂ) * I) = -(p * I) := by push_cast; ring
      have x2 : (((1 * p : ℝ) : ℂ) * I) = p * I := by push_cast; ring
      rw [x1, x2]
      generalize (((t : ℝ) + ((j / 2 : ℕ) + S + 2) : ℝ) : ℂ) ^ (-(p * I)) = w₁ at *
      generalize (((t : ℝ) + ((j / 2 : ℕ) + S + 2) : ℝ) : ℂ) ^ (p * I : ℂ) = w₂ at *
      rw [ofReal_natCast] at E
      have id : (ni S j t : ℂ) ^ κ * ((v p)⁻¹ * G (p * I) ((t : ℤ) + j) ((t : ℤ) + (S / 2 : ℕ))) - (S.choose j : ℂ) * (w₁ + (-1) ^ j * -reflLeft S a dn S p * w₂) =
          (S.choose j : ℂ) * ((v p)⁻¹ * ((ni S j t : ℂ) ^ κ * G (p * I) ((t : ℤ) + j) ((t : ℤ) + (S / 2 : ℕ)) / (S.choose j : ℂ) - v p * (w₁ + (-1) ^ (j + 1) * reflLeft S a dn S p * w₂))) := by
        field_simp; ring
      rw [id, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, mul_div_assoc (S.choose j : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ cj'.le
      have t0 : (0 : ℝ) ≤ t := t.cast_nonneg
      have h5 : (((t : ℝ) + 1) ^ (3 / 4 : ℝ)) ≤ (((t : ℝ) + ((j / 2 : ℕ) + S + 2)) ^ (3 / 4 : ℝ)) := by
        refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
        have : (0 : ℝ) ≤ ((j / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        have : (0 : ℝ) ≤ S := S.cast_nonneg
        linarith
      have h6 : 0 < (((t : ℝ) + 1) ^ (3 / 4 : ℝ)) := by positivity
      calc _ ≤ c₀⁻¹ * (K / (((t : ℝ) + 1) ^ (3 / 4 : ℝ))) := mul_le_mul (inv_anti₀ hc vp) (E.trans (by gcongr)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
  · refine (app_const 0).congr (ev_late S (-a) dn j fun p hp hp' t _ => ?_) (Eventually.of_forall fun z => by rw [zz_self]; ring)
    have hon : OnGrid S (-a) dn ((t : ℤ) + j) ((t : ℤ) + (S / 2 : ℕ)) := by
      rename_i ht
      have h1 := abs_nonneg (-(a : ℤ))
      have h2 := abs_nonneg (dn : ℤ)
      refine ⟨by omega, by push_cast; omega, abs_le.2 ⟨by push_cast; omega, by push_cast; omega⟩, by push_cast; omega⟩
    have L := hF.low (p * I) _ _ hon
    rw [lf]
    rw [lower'] at L ⊢
    simp only at L ⊢
    linear_combination -(ni S j t : ℂ) ^ (κ - 1) * (v p)⁻¹ * L
  · obtain ⟨Q, hQ⟩ := hF.poly i k
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_bound_of_continuousOn (f := fun p : ℝ => G (p * I) i k)
      (by simp only [hQ]; exact (Q.continuous.comp (by fun_prop)).continuousOn)
    refine ⟨c₀⁻¹ * C, fun p hp hp' => ?_⟩
    rw [norm_mul, norm_inv]
    exact mul_le_mul (inv_anti₀ hc (hv p hp hp')) (hC p ⟨hp.le, hp'⟩) (norm_nonneg _) (by positivity)

/-- The next level. -/
theorem Tow.next {S R a dn : ℕ} {κ : ℤ} {G : ℝ → Fun} {α β : ℝ → ℂ} {c₀ : ℝ} (hS : 0 < S) (hRS : R ≤ S) (hR : R % 2 = S % 2) (hpar : dn % 2 = S % 2)
    (hκ : 2 * κ = S + 4 - 2 * a + dn) (h : Tow S R a dn κ P G α β c₀) : Tow (S + 2) R a dn (κ + 1) P (raiseG S (-a) dn G) (nextA S α) (nextB S β) (c₀ / 2) where
  lev := h.lev.next hS hRS hR (by omega) (by linarith)
  bd := h.bd.raise
  pos := by have := h.pos; positivity
  low p hp hp' := by
    have h1 : 1 ≤ ‖(S / 2 + 1 + p * I : ℂ)‖ := by
      refine le_trans ?_ (abs_re_le_norm _)
      simp only [add_re, div_ofNat_re, natCast_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
      refine le_trans ?_ (le_abs_self _)
      have : (0 : ℝ) ≤ S / 2 := by positivity
      linarith
    rw [nextA, norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    have := h.low p hp hp'
    have h0 := h.pos
    nlinarith [norm_nonneg (α p)]
  refl p hp hp' := by
    have := reflLeft_step S a dn R p
    rw [nextA, nextB, h.refl p hp hp']
    linear_combination (-(1 / 2) * α p) * this

/-- **The expansion for all `J ≥ r`.** -/
theorem tower {R a dn : ℕ} (hR0 : 0 < R) (hpar : dn % 2 = R % 2) (P : ℝ) (q : ℕ) {κ : ℤ} (hκ : 2 * κ = (R + 2 * q : ℕ) + 4 - 2 * a + dn) :
    ∃ G α β c₀, Tow (R + 2 * q) R a dn κ P G α β c₀ := by
  induction q generalizing κ with
  | zero => exact tower_base hR0 hpar (by push_cast at hκ ⊢; linarith) P
  | succ q ih =>
    obtain ⟨G, α, β, c₀, h⟩ := ih (κ := κ - 1) (by push_cast at hκ ⊢; linarith)
    have := h.next (by omega) (by omega) (by omega) (by omega) (by push_cast at hκ ⊢; linarith)
    rw [sub_add_cancel] at this
    exact ⟨_, _, _, _, this⟩

end TwoReflections.Left

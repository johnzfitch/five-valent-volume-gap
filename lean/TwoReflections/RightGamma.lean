/-
"Two Reflections at Fixed Common Spin", the high end: the reflection coefficient of Lemma 4.1 in terms of the leading coefficient `κ` at the cap (`CAP.md`, Section 3).
-/
import TwoReflections.RightDefs
import TwoReflections.RightCore

namespace TwoReflections.Right.Gam

open Complex ComplexConjugate Sph Lead

theorem Gamma_ne {s : ℂ} (h : s.im ≠ 0) : Gamma s ≠ 0 := Gamma_ne_zero fun m hm => h (by rw [hm]; simp)

/-- `H_{-l} = (-1)^l H_l`. -/
theorem gammaH_neg (l : ℕ) {p : ℝ} (hp : p ≠ 0) : Left.gammaH (-(l : ℝ)) p = (-1) ^ l * Left.gammaH l p := by
  have i1 : ((1 + ((-(l : ℝ) : ℝ) : ℂ) + p * I) / 2).im = p / 2 := by simp
  have i2 : ((1 + ((-(l : ℝ) : ℝ) : ℂ) - p * I) / 2).im = -(p / 2) := by simp; ring
  have i3 : ((1 + ((l : ℝ) : ℂ) + p * I) / 2).im = p / 2 := by simp
  have i4 : ((1 + ((l : ℝ) : ℂ) - p * I) / 2).im = -(p / 2) := by simp; ring
  have hp2 : p / 2 ≠ 0 := div_ne_zero hp two_ne_zero
  have n1 := Gamma_ne (i1.trans_ne hp2)
  have n2 := Gamma_ne (i2.trans_ne (neg_ne_zero.2 hp2))
  have n3 := Gamma_ne (i3.trans_ne hp2)
  have n4 := Gamma_ne (i4.trans_ne (neg_ne_zero.2 hp2))
  have r1 := Gamma_mul_Gamma_one_sub ((1 + ((-(l : ℝ) : ℝ) : ℂ) + p * I) / 2)
  have r2 := Gamma_mul_Gamma_one_sub ((1 + ((-(l : ℝ) : ℝ) : ℂ) - p * I) / 2)
  rw [show 1 - (1 + ((-(l : ℝ) : ℝ) : ℂ) + p * I) / 2 = (1 + ((l : ℝ) : ℂ) - p * I) / 2 by push_cast; ring] at r1
  rw [show 1 - (1 + ((-(l : ℝ) : ℝ) : ℂ) - p * I) / 2 = (1 + ((l : ℝ) : ℂ) + p * I) / 2 by push_cast; ring] at r2
  have hs : sin (Real.pi * ((1 + ((-(l : ℝ) : ℝ) : ℂ) - p * I) / 2)) = (-1) ^ l * sin (Real.pi * ((1 + ((-(l : ℝ) : ℝ) : ℂ) + p * I) / 2)) := by
    rw [show (Real.pi * ((1 + ((-(l : ℝ) : ℝ) : ℂ) - p * I) / 2) : ℂ) = Real.pi - (Real.pi * ((1 + ((-(l : ℝ) : ℝ) : ℂ) + p * I) / 2) + l * Real.pi) by push_cast; ring,
      sin_pi_sub, sin_antiperiodic.add_nat_mul_eq]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have s1 : sin (Real.pi * ((1 + ((-(l : ℝ) : ℝ) : ℂ) + p * I) / 2)) ≠ 0 := fun h => by
    rw [h, div_zero] at r1; exact mul_ne_zero n1 n4 r1
  have e : ((-1 : ℂ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; simp
  have e0 : ((-1 : ℂ) ^ l) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hs] at r2
  rw [eq_div_iff s1] at r1
  rw [eq_div_iff (mul_ne_zero e0 s1)] at r2
  rw [Left.gammaH, Left.gammaH, ← mul_div_assoc, div_eq_div_iff n2 n4]
  refine mul_right_cancel₀ s1 ?_
  linear_combination r1 - r2

variable {R n : ℕ} {N : ℤ}

noncomputable def gg (R n : ℕ) (N : ℤ) (p : ℝ) : ℂ :=
  Gamma ((zz R p + (N - n).natAbs + ((n - R / 2 : ℝ) : ℂ)) / 2) * Gamma ((zz R p + (N - n).natAbs - ((n - R / 2 : ℝ) : ℂ)) / 2)

theorem gammaH_mul (l : ℕ) {p : ℝ} (hp : p ≠ 0) {x : ℂ} (hx : x = (1 + ((l : ℝ) : ℂ) - p * I) / 2) : Left.gammaH l p * Gamma x = conj (Gamma x) := by
  have i4 : ((1 + ((l : ℝ) : ℂ) - p * I) / 2).im = -(p / 2) := by simp; ring
  have n4 := Gamma_ne (i4.trans_ne (neg_ne_zero.2 (div_ne_zero hp two_ne_zero)))
  rw [hx, Left.gammaH, div_mul_cancel₀ _ n4, ← Gamma_conj]
  congr 1
  simp only [map_div₀, map_sub, map_add, map_mul, map_one, conj_ofReal, conj_I, map_ofNat]; ring

theorem gg_eq (hn : n ≤ R) (h1 : n < R → N ≤ n) (h2 : 0 < n → n ≤ N) {p : ℝ} (hp : p ≠ 0) :
    Left.gammaH (-(N - R / 2) - R / 2) p * Left.gammaH (-(N - R / 2) + R / 2) p * gg R n N p = (-1) ^ n * conj (gg R n N p) := by
  have key : ∀ (a b : ℕ) (e : ℂ), Left.gammaH (-(N - R / 2) - R / 2) p * Left.gammaH (-(N - R / 2) + R / 2) p = e * (Left.gammaH a p * Left.gammaH b p) →
      gg R n N p = Gamma ((1 + ((a : ℝ) : ℂ) - p * I) / 2) * Gamma ((1 + ((b : ℝ) : ℂ) - p * I) / 2) → e = (-1) ^ n →
      Left.gammaH (-(N - R / 2) - R / 2) p * Left.gammaH (-(N - R / 2) + R / 2) p * gg R n N p = (-1) ^ n * conj (gg R n N p) := fun a b e h h' he => by
    rw [h, h', he, map_mul, ← gammaH_mul a hp rfl, ← gammaH_mul b hp rfl]; ring
  rcases lt_trichotomy N n with h | h | h
  · -- `n = 0`, `N < 0`
    have n0 : n = 0 := by by_contra hne; have := h2 (Nat.pos_of_ne_zero hne); omega
    subst n0
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = -m := ⟨N.natAbs, by push_cast at h; omega⟩
    refine key m (m + R) 1 ?_ ?_ (by simp)
    · rw [one_mul]; congr 2 <;> push_cast <;> ring
    · rw [gg, show (-(m : ℤ) - ((0 : ℕ) : ℤ)).natAbs = m by omega, zz]; congr 2 <;> push_cast <;> ring
  · subst h
    refine key n (R - n) ((-1) ^ n) ?_ ?_ rfl
    · rw [← mul_assoc, ← gammaH_neg n hp]; congr 2 <;> push_cast [Nat.cast_sub hn] <;> ring
    · rw [gg, sub_self, zz]; congr 2 <;> push_cast [Nat.cast_sub hn] <;> simp <;> ring
  · have nR : n = R := by by_contra hne; have := h1 (lt_of_le_of_ne hn hne); omega
    subst nR
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = n + m := ⟨(N - n).natAbs, by omega⟩
    refine key (n + m) m ((-1) ^ (n + m) * (-1) ^ m) ?_ ?_ ?_
    · rw [show ∀ a b c d : ℂ, a * b * (c * d) = (a * c) * (b * d) from fun a b c d => by ring, ← gammaH_neg _ hp, ← gammaH_neg _ hp]; congr 2 <;> push_cast <;> ring
    · rw [gg, show ((n : ℤ) + m - n).natAbs = m by omega, zz]; congr 2 <;> push_cast <;> ring
    · rw [pow_add, mul_assoc, ← mul_pow]; simp

noncomputable def pp (R be : ℕ) (p : ℝ) : ℂ := ∏ i ∈ Finset.range be, zz (R + 2 * i) p

theorem Gamma_shift (R be : ℕ) (p : ℝ) : Gamma (zz (R + 2 * be) p) = pp R be p * Gamma (zz R p) := by
  induction be with
  | zero => simp [pp]
  | succ be ih =>
    rw [pp, Finset.prod_range_succ, show zz (R + 2 * (be + 1)) p = zz (R + 2 * be) p + 1 by simp only [zz]; push_cast; ring, Gamma_add_one _ (zz_ne _ _), ih, pp]; ring

theorem conj_zz (S : ℕ) (p : ℝ) : conj (zz S p) = 1 + S / 2 + I * p := by
  simp only [zz, map_sub, map_add, map_mul, map_one, map_div₀, map_natCast, map_ofNat, conj_I, conj_ofReal]; ring

theorem gg_ne (hp : p ≠ 0) : gg R n N p ≠ 0 := by
  have h : ∀ x : ℝ, ((zz R p + (N - n).natAbs + (x : ℂ)) / 2).im ≠ 0 := fun x => by
    have : ((zz R p + (N - n).natAbs + (x : ℂ)) / 2).im = -(p / 2) := by simp [zz]; ring
    rw [this]; exact neg_ne_zero.2 (div_ne_zero hp two_ne_zero)
  refine mul_ne_zero (Gamma_ne (h _)) (Gamma_ne ?_)
  rw [sub_eq_add_neg, ← ofReal_neg]; exact h _

theorem lead_eq (p : ℝ) : ∃ c : ℝ, c ≠ 0 ∧ lead (N - n).natAbs (n - R / 2) (zz R p) = c * (gg R n N p / Gamma (zz R p)) := by
  refine ⟨Real.pi * ((-1) ^ (N - n).natAbs / (N - n).natAbs.factorial), ?_, ?_⟩
  · have := (N - n).natAbs.factorial_ne_zero
    have := Real.pi_ne_zero
    have h3 : (-1 : ℝ) ^ (N - n).natAbs ≠ 0 := pow_ne_zero _ (by norm_num)
    positivity
  · rw [lead, gg]; push_cast; rfl

/-- **The reflection coefficient.** -/
theorem refl_eq {S : ℕ} {lam : ℤ} {be : ℕ} (hS : S = R + 2 * be) (hl : (lam : ℝ) / 2 = N - R / 2) (hn : n ≤ R) (h1 : n < R → N ≤ n) (h2 : 0 < n → n ≤ N) {p : ℝ} (hp : p ≠ 0) :
    reflRight S lam R p * (conj (pp R be p) * conj (zz R p - 1) * conj (lead (N - n).natAbs (n - R / 2) (zz R p))) =
      -(-1) ^ n * (pp R be p * (zz R p - 1) * lead (N - n).natAbs (n - R / 2) (zz R p)) := by
  obtain ⟨c, -, hκ⟩ := lead_eq (R := R) (n := n) (N := N) p
  have hz1 : zz R p - 1 = R / 2 - I * p := by rw [zz]; ring
  have im1 : (zz R p - 1).im ≠ 0 := by rw [hz1]; simpa [div_im] using hp
  have im2 : (zz R p).im ≠ 0 := by rw [zz]; simpa [div_im] using hp
  have g1 := Gamma_ne im1
  have g2 := Gamma_ne im2
  have z1 : zz R p - 1 ≠ 0 := fun h => im1 (by rw [h]; rfl)
  have gz : Gamma (zz R p) = (zz R p - 1) * Gamma (zz R p - 1) := by
    have := Gamma_add_one _ z1; rwa [sub_add_cancel] at this
  have hG := gg_eq hn h1 h2 hp
  have g3 := gg_ne (R := R) (n := n) (N := N) hp
  have P0 : pp R be p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zz_ne _ _
  have cz : ∀ x : ℂ, x ≠ 0 → conj x ≠ 0 := fun x h => (map_ne_zero _).2 h
  -- the factors of `W V`
  have w1 : Gamma (((S / 2 : ℝ) : ℂ) + 1 - p * I) = pp R be p * Gamma (zz R p) := by
    rw [← Gamma_shift, hS, zz]; congr 1; push_cast; ring
  have w2 : Gamma (((S / 2 : ℝ) : ℂ) + 1 + p * I) = conj (pp R be p) * conj (Gamma (zz R p)) := by
    rw [← map_mul, ← w1, ← Gamma_conj]; congr 1
    simp only [map_sub, map_add, map_mul, map_one, conj_I, conj_ofReal]; ring
  have w3 : Gamma (((R / 2 : ℝ) : ℂ) + p * I) = conj (Gamma (zz R p - 1)) := by
    rw [← Gamma_conj, map_sub, conj_zz, map_one]; congr 1; push_cast; ring
  have w4 : Gamma (1 + ((R / 2 : ℝ) : ℂ) + p * I) = conj (Gamma (zz R p)) := by
    rw [← Gamma_conj, conj_zz]; congr 1; push_cast; ring
  have w5 : Gamma (((R / 2 : ℝ) : ℂ) - p * I) = Gamma (zz R p - 1) := by rw [hz1]; congr 1; push_cast; ring
  have w6 : Gamma (1 + ((R / 2 : ℝ) : ℂ) - p * I) = Gamma (zz R p) := by rw [zz]; congr 1; push_cast; ring
  have hH : Left.gammaH (-(N - R / 2) - R / 2) p * Left.gammaH (-(N - R / 2) + R / 2) p ≠ 0 := fun h => by
    rw [h, zero_mul] at hG
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (cz _ g3) hG.symm
  rw [reflRight, hl, Left.gammaWV, w1, w2, w3, w4, w5, w6, hκ]
  set H := Left.gammaH (-(N - R / 2) - R / 2) p * Left.gammaH (-(N - R / 2) + R / 2) p
  have e : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hH' : H = (-1) ^ n * conj (gg R n N p) / gg R n N p := by rw [eq_div_iff g3, hG]
  have e0 : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [hH']
  simp only [map_mul, map_div₀, conj_ofReal, gz]
  have a1 := cz _ g1
  have a2 := cz _ z1
  have a3 := cz _ g3
  have a4 := cz _ P0
  field_simp
  linear_combination (c : ℂ) * e

end TwoReflections.Right.Gam

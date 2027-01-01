/-
The potentials at the two ends, `log (1 + l) - Ψ_s(l)`, and the energy of a wave.
-/
import PairingMeasurements.WaveSize

namespace PairingMeasurements.Wave

open Finset Radial SectorRow Box

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ : ℝ}

lemma lg_bounds {x : ℝ} (hx : 1 / 2 ≤ x) : dg x ≤ Real.log x - 1 / (2 * x) ∧ Real.log x - 1 / x ≤ dg x := by
  have h0 : 0 < x := by linarith
  have h1 := ConstNum.le_lg h0
  have h2 := ConstNum.lg_le h0
  change _ ≤ Real.log x - dg x at h1
  change Real.log x - dg x ≤ _ at h2
  constructor
  · have : 1 / (120 * x ^ 4) ≤ 1 / (12 * x ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ x ^ 2 - 1 / 4 by nlinarith)]
    linarith
  · have : 1 / (12 * x ^ 2) ≤ 1 / (2 * x) := by
      apply one_div_le_one_div_of_le (by positivity); nlinarith
    have e : 1 / x = 1 / (2 * x) + 1 / (2 * x) := by field_simp; ring
    linarith

/-- The potential at the lower end. -/
noncomputable def pot (D : Dat) (i : ℕ) : ℝ := Real.log (1 + D.ell i) - Psi (sg D) (D.ell i)

lemma half_le (D : Dat) (i : ℕ) : ((i : ℝ) + 1) / 2 ≤ ga D + i ∧ (i : ℝ) + 1 ≤ gb D + i := by
  have h1 := ga_pos D
  have h2 := gb_pos D
  have h3 := i.cast_nonneg (α := ℝ)
  constructor <;> linarith

lemma Psi_sg (D : Dat) (i : ℕ) : Psi (sg D) (D.ell i) = (dg (ga D + i) + dg (gb D + i)) / 2 := by
  unfold Psi ga gb Dat.ell; ring_nf

lemma pot_bounds (al be : ℝ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ D : Dat, D.al = al → D.be = be → ∀ i, c / (1 + i) ≤ pot D i ∧ pot D i ≤ C / (1 + i) := by
  by_cases hbe : |be| ≤ al
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun D h1 h2 => absurd (h1 ▸ h2 ▸ D.hbe) hbe⟩
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  let s := (al + be + 1) / 2
  refine ⟨1 / (2 * (1 + al)), 2 * s ^ 2 + 2, by positivity, by positivity, fun D h1 h2 i => ?_⟩
  obtain ⟨a1, a2⟩ := half_le D i
  have hi := i.cast_nonneg (α := ℝ)
  have hs : sg D = s := by unfold sg; rw [h1, h2]
  have b1 := lg_bounds (show 1 / 2 ≤ ga D + i by linarith)
  have b2 := lg_bounds (show 1 / 2 ≤ gb D + i by linarith)
  unfold pot
  rw [Psi_sg]
  have e1 : ga D + i = 1 + D.ell i - s := by unfold ga Dat.ell; rw [hs]; ring
  have e2 : gb D + i = 1 + D.ell i + s := by unfold gb Dat.ell; rw [hs]; ring
  have hx : 0 < 1 + D.ell i := by linarith [D.ell_nonneg i]
  set u := ga D + i
  set v := gb D + i
  have hu : 0 < u := by linarith
  have hv : 0 < v := by linarith
  have huv : u * v = (1 + D.ell i) ^ 2 - s ^ 2 := by rw [e1, e2]; ring
  have huv' : u + v = 2 * (1 + D.ell i) := by rw [e1, e2]; ring
  have l1 : Real.log u + Real.log v ≤ 2 * Real.log (1 + D.ell i) := by
    rw [← Real.log_mul hu.ne' hv.ne', ← Real.log_rpow hx, Real.rpow_two]
    exact Real.log_le_log (by positivity) (by rw [huv]; linarith [sq_nonneg s])
  constructor
  · have h3 : 1 / (1 + D.ell i) ≤ (1 / (2 * u) + 1 / (2 * v)) / 1 := by
      have : (1 / (2 * u) + 1 / (2 * v)) / 1 = (1 + D.ell i) / (u * v) := by field_simp; linarith
      rw [this, div_le_div_iff₀ hx (by positivity), huv]; nlinarith [sq_nonneg s]
    have h4 : 1 / (2 * (1 + al)) / (1 + (i : ℝ)) ≤ 1 / (1 + D.ell i) / 2 := by
      rw [div_div, div_div]
      apply one_div_le_one_div_of_le (by positivity)
      unfold Dat.ell; rw [h1]; nlinarith
    linarith [b1.1, b2.1]
  · have l2 : 2 * Real.log (1 + D.ell i) - Real.log u - Real.log v ≤ s ^ 2 / (u * v) := by
      have h5 := Real.log_le_sub_one_of_pos (show 0 < (1 + D.ell i) ^ 2 / (u * v) by positivity)
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul hu.ne' hv.ne', Real.log_pow] at h5
      have : (1 + D.ell i) ^ 2 / (u * v) - 1 = s ^ 2 / (u * v) := by
        rw [div_sub_one (by positivity), huv]; ring
      push_cast at h5; linarith
    have hi1 : (0 : ℝ) < 1 + i := by positivity
    have l3 : s ^ 2 / (u * v) ≤ 2 * s ^ 2 / (1 + i) := by
      rw [div_le_div_iff₀ (by positivity) hi1]
      have : (1 + (i : ℝ)) ≤ 2 * (u * v) := by nlinarith
      nlinarith [sq_nonneg s]
    have l4 : 1 / u ≤ 2 / (1 + i) := by rw [div_le_div_iff₀ hu hi1]; linarith
    have l5 : 1 / v ≤ 2 / (1 + i) := by rw [div_le_div_iff₀ hv hi1]; linarith
    have e : (2 * s ^ 2 + 2) / (1 + (i : ℝ)) = 2 * s ^ 2 / (1 + i) + 2 / (1 + i) := by ring
    have : 0 ≤ 2 * s ^ 2 / (1 + (i : ℝ)) := by positivity
    rw [e]; linarith [b1.2, b2.2]

/-- The complex potential. -/
noncomputable def potc (D : Dat) (y : ℝ) (i : ℕ) : ℂ := (Real.log (1 + D.ell i) : ℂ) - PsiC (sg D + Complex.I * y) (D.ell i)

lemma potc_near (D : Dat) (y : ℝ) (i : ℕ) : ‖potc D y i - pot D i‖ ≤ 6 * |y| / (1 + i) := by
  obtain ⟨a1, a2⟩ := half_le D i
  have hi := i.cast_nonneg (α := ℝ)
  have hu : 0 < ga D + i := by linarith
  have hv : 0 < gb D + i := by linarith
  have e : potc D y i - pot D i = -((dgi (ga D + i) (-y) + dgi (gb D + i) y) / 2) := by
    unfold potc pot PsiC
    rw [Psi_sg, show ((D.ell i : ℝ) : ℂ) + 1 - (sg D + Complex.I * y) = ((ga D + i : ℝ) : ℂ) + Complex.I * ((-y : ℝ) : ℂ) by unfold ga Dat.ell; push_cast; ring,
      show ((D.ell i : ℝ) : ℂ) + 1 + (sg D + Complex.I * y) = ((gb D + i : ℝ) : ℂ) + Complex.I * y by unfold gb Dat.ell; push_cast; ring, digamma_line hu, digamma_line hv]
    push_cast; ring
  rw [e, norm_neg, norm_div, Complex.norm_ofNat]
  have b1 := norm_dgi hu (-y)
  have b2 := norm_dgi hv y
  rw [abs_neg] at b1
  have hi1 : (0 : ℝ) < 1 + i := by positivity
  have c1 : ∀ x : ℝ, (1 + (i : ℝ)) / 2 ≤ x → 1 / x ^ 2 + 1 / x ≤ 6 / (1 + i) := fun x hx => by
    have hx0 : 0 < x := by linarith
    have d1 : 1 / x ≤ 2 / (1 + i) := by rw [div_le_div_iff₀ hx0 hi1]; linarith
    have d2 : 1 / x ^ 2 ≤ 4 / (1 + i) := by rw [div_le_div_iff₀ (by positivity) hi1]; nlinarith
    have : (6 : ℝ) / (1 + i) = 4 / (1 + i) + 2 / (1 + i) := by ring
    linarith
  have d1 := mul_le_mul_of_nonneg_left (c1 (ga D + i) (by linarith)) (abs_nonneg y)
  have d2 := mul_le_mul_of_nonneg_left (c1 (gb D + i) (by linarith)) (abs_nonneg y)
  have e2 : 6 * |y| / (1 + (i : ℝ)) = |y| * (6 / (1 + i)) := by ring
  rw [e2, div_le_iff₀ two_pos]
  exact (norm_add_le _ _).trans (by linarith)

/-- **The energy of a wave** is `L + m(p)`, up to `O(1 / n)`. -/
lemma tau_near (al be Δ C₀ : ℝ) {Y : ℝ} (hY0 : 0 ≤ Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D, Par al be Δ D → ∀ L, |L - Real.log D.n| ≤ C₀ / D.n → ∀ y, |y| ≤ Y →
    ‖tauC D (sg D + Complex.I * y) - (L + mm (ga D) (2 * y) : ℝ)‖ ≤ C / D.n := by
  let s := (al + be + 1) / 2
  refine ⟨(|al + s| + |al + Δ + 1 - s|) + 2 + 2 * |C₀| + 2 * Y, by positivity, fun D hD L hL y hy => ?_⟩
  have hn : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have hn0 : (0 : ℝ) < D.n := by linarith
  have hs : sg D = s := by unfold sg; rw [hD.al, hD.be]
  obtain ⟨g1, g2, g3⟩ := sg_lt D
  have hal := D.al_nonneg
  have hb := abs_le.1 D.hbe
  have hY : 0 ≤ Y := (abs_nonneg y).trans hy
  have eA : D.A + sg D = D.n + (al + s) := by unfold Dat.A; rw [hs, hD.al]; ring
  have eC : D.C + 1 - sg D = D.n + (al + Δ + 1 - s) := by rw [hs, ← hD.CA]; unfold Dat.A; rw [hD.al]; ring
  have key : ∀ t : ℝ, (D.n : ℝ) ≤ D.n + t → |dg (D.n + t) - Real.log D.n| ≤ (|t| + 1) / D.n ∧ ∀ y, |y| ≤ Y → ‖dgi (D.n + t) y‖ ≤ 2 * Y / D.n := fun t ht => by
    have ht0 : 0 ≤ t := by linarith
    have hp : 0 < D.n + t := by linarith
    obtain ⟨b1, b2⟩ := lg_bounds (show 1 / 2 ≤ D.n + t by linarith)
    have b3 : 1 / (D.n + t) ≤ 1 / D.n := one_div_le_one_div_of_le hn0 ht
    refine ⟨?_, fun y hy => ?_⟩
    · have b4 := Real.log_le_log hn0 ht
      have b5 := Real.log_le_sub_one_of_pos (show 0 < (D.n + t) / D.n by positivity)
      rw [Real.log_div hp.ne' hn0.ne', add_div, div_self hn0.ne'] at b5
      have b6 : 0 ≤ 1 / (2 * (D.n + t)) := by positivity
      rw [abs_of_nonneg ht0, abs_le, add_div]
      have : 0 ≤ t / D.n := by positivity
      constructor <;> linarith
    · refine (norm_dgi hp y).trans ?_
      have b7 : 1 / (D.n + t) ^ 2 ≤ 1 / D.n := one_div_le_one_div_of_le hn0 (by nlinarith)
      calc |y| * (1 / (D.n + t) ^ 2 + 1 / (D.n + t)) ≤ Y * (1 / D.n + 1 / D.n) := mul_le_mul hy (by linarith) (by positivity) hY
        _ = _ := by ring
  have kA := key (al + s) (by rw [← eA]; unfold Dat.A; linarith)
  have kC := key (al + Δ + 1 - s) (by rw [← eC]; have := D.hC; linarith)
  rw [← eA] at kA
  rw [← eC] at kC
  have pA : 0 < D.A + sg D := by have := A_pos D; linarith
  have pC : 0 < D.C + 1 - sg D := by have := D.hC; linarith
  have pg : 0 < ga D := by have := ga_pos D; linarith
  have e1 : Complex.digamma ((D.al : ℂ) + 1 - (sg D + Complex.I * y)) + Complex.digamma ((sg D + Complex.I * y) - D.be) = ((2 * mm (ga D) (2 * y) : ℝ) : ℂ) := by
    have h1 : (D.al : ℂ) + 1 - (sg D + Complex.I * y) = star ((ga D : ℂ) + Complex.I * y) := by
      rw [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; unfold ga; push_cast; ring
    have h2 : (sg D : ℂ) + Complex.I * y - D.be = (ga D : ℂ) + Complex.I * y := by
      have : ga D = sg D - D.be := by unfold ga sg; ring
      rw [this]; push_cast; ring
    rw [h1, h2, Complex.star_def, PhaseRule.PhaseAux.digamma_conj, add_comm, Complex.add_conj]
    unfold mm; rw [mul_div_cancel_left₀ y two_ne_zero]
  have e2 : tauC D (sg D + Complex.I * y) - (L + mm (ga D) (2 * y) : ℝ) = (((dg (D.A + sg D) - Real.log D.n) + (dg (D.C + 1 - sg D) - Real.log D.n)) / 2 - (L - Real.log D.n) : ℝ) +
      (dgi (D.A + sg D) y + dgi (D.C + 1 - sg D) (-y)) / 2 := by
    unfold tauC
    rw [show (D.A : ℂ) + (sg D + Complex.I * y) = ((D.A + sg D : ℝ) : ℂ) + Complex.I * y by push_cast; ring,
      show (D.C : ℂ) + 1 - (sg D + Complex.I * y) = ((D.C + 1 - sg D : ℝ) : ℂ) + Complex.I * ((-y : ℝ) : ℂ) by push_cast; ring, digamma_line pA, digamma_line pC]
    push_cast at e1 ⊢
    linear_combination e1 / 2
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_ofNat]
  have n1 := norm_add_le (dgi (D.A + sg D) y) (dgi (D.C + 1 - sg D) (-y))
  have n2 := kA.2 y hy
  have n3 := kC.2 (-y) (by rwa [abs_neg])
  have n4 := abs_le.1 kA.1
  have n5 := abs_le.1 kC.1
  have n6 := abs_le.1 hL
  have n7 : C₀ / D.n ≤ |C₀| / D.n := by gcongr; exact le_abs_self _
  have e3 : ((|al + s| + |al + Δ + 1 - s|) + 2 + 2 * |C₀| + 2 * Y) / D.n = (|al + s| + 1) / D.n + (|al + Δ + 1 - s| + 1) / D.n + 2 * (|C₀| / D.n) + 2 * Y / D.n := by ring
  have p1 : 0 ≤ (|al + s| + 1) / D.n := by positivity
  have p2 : 0 ≤ (|al + Δ + 1 - s| + 1) / D.n := by positivity
  have p3 : 0 ≤ |C₀| / D.n := by positivity
  rw [e3]
  have : |((dg (D.A + sg D) - Real.log D.n) + (dg (D.C + 1 - sg D) - Real.log D.n)) / 2 - (L - Real.log D.n)| ≤ (|al + s| + 1) / D.n + (|al + Δ + 1 - s| + 1) / D.n + 2 * (|C₀| / D.n) := by
    rw [abs_le]; constructor <;> linarith [n4.1, n4.2, n5.1, n5.2, n6.1, n6.2]
  linarith

end PairingMeasurements.Wave

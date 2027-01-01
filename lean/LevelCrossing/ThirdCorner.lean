/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the two corners for a pair of solutions with inverse multipliers and the same singular coefficient,
also for `ρ = 0`. The proof is the first half of `PhaseRule.LinearTest.linear_test`.
-/
import PhaseRule.LinearTest

namespace LevelCrossing.ThirdCorner

open Complex Filter Topology Set ComplexConjugate HalfStrip PhaseRule PhaseRule.LinearTest

theorem corners {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) {c : ℝ} {R : ℕ} (hR : R % 2 = dn % 2) {p : ℝ}
    (hp : 0 < p) {E : ℂ} {f g : ℂ → ℂ} (hf : IsSol m (dn / 2) lam (c ^ 2) E f) (hg : IsSol m (dn / 2) lam (c ^ 2) E g)
    (hf1 : HasMultiplier (exp (Real.pi * I * (R / 2 + p * I))) f) (hg1 : HasMultiplier (exp (-(Real.pi * I * (R / 2 + p * I)))) g)
    (hf2 : SingularAt m f 1) (hg2 : SingularAt m g 1) :
    ∃ (F G : ℂ → ℂ) (e : ℝ), Sol Om (fun w => coeff m (dn / 2) lam (c ^ 2) w + E) F ∧ Sol Om (fun w => coeff m (dn / 2) lam (c ^ 2) w + E) G ∧ EqOn F f Rp ∧ EqOn G g Rp ∧
      (¬Even dn → e = -1) ∧ (∀ w ∉ Om, F w = 0) ∧ (∀ w ∈ Lo, kk F G (-w) = kk F G w) ∧ (∀ w ∈ Rp, kk F G (w + 2 * Real.pi * I) = e * kk F G w) ∧
      (∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ δ → |kk F G w| ≤ C * ‖w‖ ^ (1 / 2 : ℝ)) ∧
      ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → ‖w‖ ≤ δ → (w.im ≤ 0 → |kk F G (w + Real.pi * I)| ≤ C * ‖w‖ ^ (1 / 2 : ℝ)) ∧
        (0 ≤ w.im → |kk F G (w - Real.pi * I)| ≤ C * ‖w‖ ^ (1 / 2 : ℝ)) := by
  obtain ⟨ω, s, e, t, r, hω, hωn, hωe, hμ, hs, hs1, he, ht, hr, hαβ, hκ, he1, he2⟩ := exists_param (m := m) hpar hR hp
  set μ := exp (Real.pi * I * (R / 2 + p * I)) with hμd
  set μ' := exp (-(Real.pi * I * (R / 2 + p * I))) with hμd'
  have hμμ : μ * μ' = 1 := by rw [hμd, hμd', ← exp_add, add_neg_cancel, exp_zero]
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have hμ' : μ' = e * ω / s := by
    rw [hμ] at hμμ
    rw [eq_div_iff hsC]
    refine mul_left_cancel₀ hω ?_
    linear_combination hμμ - hωe
  have hne : μ ≠ μ' := fun h => by
    rw [hμ, hμ', mul_comm (e : ℂ), mul_div_assoc] at h
    have h1 := mul_left_cancel₀ hω h
    rw [eq_div_iff hsC] at h1
    have h2 : s * s = e := by exact_mod_cast h1
    refine hs1 ?_
    have h3 : (e - 1) * (e + 1) = 0 := by linear_combination he
    rcases mul_eq_zero.1 h3 with h3 | h3
    · linear_combination h2 + h3
    · nlinarith [mul_self_nonneg s]
  have hμc : μ * conj μ' = e := by
    have h1 : ω * conj ω = 1 := by rw [mul_conj, hωn, ofReal_one]
    rw [hμ, hμ', map_div₀, map_mul, conj_ofReal, conj_ofReal]
    field_simp
    linear_combination (e : ℂ) * h1
  have heabs : |e| = 1 := by
    have : |e| ^ 2 = 1 := by rw [sq_abs, he]
    nlinarith [abs_nonneg e]
  -- the solutions on the larger domain
  have hq := differentiableOn_coeff (m := m) (n := dn / 2) (lam := lam) (ρ := c ^ 2) (E := E)
  obtain ⟨F, sF, eF, zF⟩ := exists_extension hq (show Sol Rp _ f from hf)
  obtain ⟨G, sG, eG, -⟩ := exists_extension hq (show Sol Rp _ g from hg)
  have hsh : ∀ w ∈ Rp, w + 2 * Real.pi * I ∈ Rp := fun w hw => by simpa [Rp] using hw
  have mF : ∀ w ∈ Rp, F (w + 2 * Real.pi * I) = μ * F w := fun w hw => by rw [eF (hsh w hw), eF hw]; exact hf1 w hw
  have mG : ∀ w ∈ Rp, G (w + 2 * Real.pi * I) = μ' * G w := fun w hw => by rw [eG (hsh w hw), eG hw]; exact hg1 w hw
  have hF2 := SingularAt.congr hf2 eF
  have hG2 := SingularAt.congr hg2 eG
  have P : Pair m (dn / 2) lam (c ^ 2) E μ μ' F G :=
    ⟨sF, sG, mF, mG, wr_ne_of_multipliers hq sF sG hne mF mG (exists_ne_of_singular hF2) (exists_ne_of_singular hG2)⟩
  -- the first corner
  obtain ⟨Y, h₁, δ, hY⟩ := exists_reg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (dn / 2) lam (c ^ 2) E
  have hsing := SingularAt.sub hF2 hG2
  rw [sub_self] at hsing
  have hFG : EqOn (fun w => F w - G w) (fun w => 1 * F w + -1 * G w) Om := fun w _ => by simp only; ring
  have sFG := (sF.comb sG isOpen_Om 1 (-1)).congr isOpen_Om hFG
  obtain ⟨a, ha⟩ := prop_of_singular hq hY sFG hsing
  set α := exp (Real.pi * I * (1 / 2 + ((m : ℝ) : ℂ))) with hα
  have hα1 : α = I * (-1) ^ m := by rw [hα, mul_add, exp_add, exp_half, ofReal_natCast, exp_pi_nat]
  have hα2 : α ^ 2 = -1 := by rw [hα1, mul_pow, I_sq, ← pow_mul, mul_comm m 2, pow_mul]; simp
  have hαn : normSq α = 1 := by rw [hα1]; simp
  obtain ⟨h, hT⟩ := P.turn_first hα2 ha hY.turn
  -- the second corner
  obtain ⟨F', sF', eF1, eF2⟩ := exists_sharp sF mF
  obtain ⟨G', sG', eG1, eG2⟩ := exists_sharp sG mG
  have hn0 : (0 : ℝ) ≤ dn / 2 := by positivity
  obtain ⟨Y', h₂, δ', hY'⟩ := exists_reg hn0 m (-lam) (c ^ 2) E
  have hY0 : ∃ w ∈ Om, Y' w ≠ 0 := by
    have hδ := hY'.pos
    have h1 : ((δ' / 2 : ℝ) : ℂ) ∈ Om := Or.inl (by simp only [Rp, mem_ofPred_eq, ofReal_re]; positivity)
    exact ⟨_, h1, hY'.ne h1 (by rw [norm_real, Real.norm_of_nonneg (by positivity)]; linarith)⟩
  obtain ⟨hh, a₁, a₂, ha1, ha2, ha3⟩ := P.second hT sF' eF1 eF2 sG' eG1 eG2 hY'.sol hY0 hY'.turn hω hμ hμμ hωe hαβ hs hs1 ht he
  have him : ∀ x y : ℂ, (μ * x * conj (μ' * y)).im = e * (x * conj y).im := fun x y => by
    rw [map_mul, show μ * x * (conj μ' * conj y) = μ * conj μ' * (x * conj y) by ring, hμc, im_ofReal_mul]
  refine ⟨F, G, e, sF, sG, eF, eG, he2, zF, fun w hw => by unfold kk; rw [(hT w hw).1, (hT w hw).2]; exact turn_im hαn hh,
    fun w hw => by unfold kk; rw [mF w hw, mG w hw]; exact him _ _, ?_, ?_⟩
  · obtain ⟨C, hC, hb⟩ := corner_bound (Nat.cast_nonneg m) hY sF sG (a := a) (a₁ := 1) (a₂ := -1) (by simp) (Or.inl one_ne_zero)
      fun w hw => (ha hw).symm.trans (hFG hw)
    exact ⟨C, δ / 2, hC, half_pos hY.pos, hb⟩
  · obtain ⟨C, hC, hb⟩ := corner_bound hn0 hY' sF' sG' (a := 1) ha1 ha2 fun w hw => by
      simp only [one_mul]; exact ha3 hw
    refine ⟨C, δ' / 2, hC, half_pos hY'.pos, fun w b1 b2 b3 => ?_⟩
    have h1 := hb w b1 b2 b3
    have hsm : |w.im| < Real.pi := by
      have := (abs_im_le_norm w).trans b3
      linarith [hY'.le, hY'.pos, Real.pi_gt_three]
    obtain ⟨c1, c2⟩ := abs_lt.1 hsm
    have hcase : 0 < w.re ∨ w.im ≠ 0 := by
      rcases b1.lt_or_eq with h2 | h2
      · exact Or.inl h2
      · exact Or.inr fun h3 => b2 (Complex.ext h2.symm h3)
    constructor
    · intro hi
      have hm : w ∈ Rp ∪ Lo := hcase.imp id fun h2 => ⟨c1, lt_of_le_of_ne hi h2⟩
      unfold kk at h1 ⊢
      rwa [eF1 w hm, eG1 w hm] at h1
    · intro hi
      have hm : w ∈ Rp ∪ Up := hcase.imp id fun h2 => ⟨lt_of_le_of_ne hi (Ne.symm h2), c2⟩
      unfold kk at h1 ⊢
      rwa [eF2 w hm, eG2 w hm, him, abs_mul, heabs, one_mul] at h1

end LevelCrossing.ThirdCorner

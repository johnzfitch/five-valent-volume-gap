/-
"Which Wave at Zero?" (`masses.tex`), Sections 1, 2 and 4: the phase. It is analytic on the whole line, and at zero energy it is `π/2` modulo `π` at a free
frequency and `0` modulo `π` at every other frequency.
-/
import ZeroWaves.WaveDefs
import ZeroWaves.WaveLift
import PhaseRule.PhaseParity

namespace ZeroWaves.Phase

open Complex Metric Set Filter Topology ZeroWaves.Lift PhaseRule.PhaseAux
open scoped ComplexConjugate

/-- `κ = r + iσ/(2r)`. -/
noncomputable def kap (R : ℕ) (ζ : ℂ) : ℂ := R / 2 + ζ / R * I

/-- The quotient of the two coefficients. -/
noncomputable def vq (E : End) (R : ℕ) (ζ : ℂ) : ℂ := E.amp (kap R ζ) / E.amp (-kap R ζ)

theorem phaseFactor_eq (E : End) (R : ℕ) (σ : ℝ) : E.phaseFactor R σ = -(vq E R σ / conj (vq E R σ)) := rfl

theorem kap_neg (R : ℕ) (ζ : ℂ) : kap R (-ζ) = R / 2 - ζ / R * I := by unfold kap; ring

theorem conj_kap (R : ℕ) (σ : ℝ) : conj (kap R σ) = kap R (-σ) := by
  rw [kap_neg, kap]; simp [map_ofNat, sub_eq_add_neg]

theorem two_cpow (z : ℂ) : (2 : ℂ) ^ z = exp (Real.log 2 * z) := by
  rw [cpow_def_of_ne_zero two_ne_zero, ofReal_log (by norm_num)]; norm_num

theorem conj_two_cpow (z : ℂ) : conj ((2 : ℂ) ^ z) = 2 ^ conj z := by
  rw [two_cpow, two_cpow, ← exp_conj, map_mul, conj_ofReal]

theorem conj_amp (E : End) (z : ℂ) : conj (E.amp z) = E.amp (conj z) := by
  cases E <;>
  simp only [End.amp, map_div₀, map_mul, ← Gamma_conj, conj_two_cpow, map_add, map_sub, map_neg, map_one, map_ofNat, map_natCast, map_intCast]

theorem conj_vq (E : End) (R : ℕ) (σ : ℝ) : conj (vq E R σ) = vq E R (-σ) := by
  rw [vq, map_div₀, conj_amp, conj_amp, map_neg, conj_kap, vq]

theorem im_kap {R : ℕ} (hR : 0 < R) {σ : ℝ} (hσ : σ ≠ 0) : (kap R σ).im ≠ 0 := by
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have h1 : kap R σ = ((R / 2 : ℝ) : ℂ) + ((σ / R : ℝ) : ℂ) * I := by rw [kap]; push_cast; ring
  rw [h1, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  exact div_ne_zero hσ hR'

theorem ga {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (h : (f z).im ≠ 0) : AnalyticAt ℂ (fun z => Gamma (f z)) z ∧ Gamma (f z) ≠ 0 :=
  ⟨AnalyticAt.comp (g := Gamma) (analyticAt_Gamma (ne_neg_of_im h)) hf, Gamma_ne_zero (ne_neg_of_im h)⟩

theorem two_cpow_an (z : ℂ) : AnalyticAt ℂ (fun z : ℂ => (2 : ℂ) ^ z) z ∧ (2 : ℂ) ^ z ≠ 0 := by
  refine ⟨?_, by simp [cpow_eq_zero_iff]⟩
  simp only [two_cpow]; fun_prop

theorem amp_an (E : End) {z : ℂ} (hz : z.im ≠ 0) : AnalyticAt ℂ E.amp z ∧ E.amp z ≠ 0 := by
  cases E with
  | left m dn =>
    obtain ⟨a1, b1⟩ := ga (f := fun z => 1 + z) (z := z) (by fun_prop) (by simpa using hz)
    obtain ⟨a2, b2⟩ := ga (f := fun z => (1 + z + m + dn / 2) / 2) (z := z) (by fun_prop) (by
      rw [show (1 + z + m + dn / 2) / 2 = (z + ((1 + m + dn / 2 : ℝ) : ℂ)) / ((2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_im, add_im, ofReal_im]
      simpa using hz)
    obtain ⟨a3, b3⟩ := ga (f := fun z => (1 + z + m - dn / 2) / 2) (z := z) (by fun_prop) (by
      rw [show (1 + z + m - dn / 2) / 2 = (z + ((1 + m - dn / 2 : ℝ) : ℂ)) / ((2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_im, add_im, ofReal_im]
      simpa using hz)
    have h0 : AnalyticAt ℂ (fun z : ℂ => (2 : ℂ) ^ (-z)) z := (two_cpow_an (-z)).1.comp (g := fun z : ℂ => (2 : ℂ) ^ z) (f := fun z => -z) (by fun_prop)
    exact ⟨(h0.mul a1).div (a2.mul a3) (mul_ne_zero b2 b3), div_ne_zero (mul_ne_zero (two_cpow_an _).2 b1) (mul_ne_zero b2 b3)⟩
  | right lam =>
    obtain ⟨a1, b1⟩ := ga (f := fun z => 1 + z) (z := z) (by fun_prop) (by simpa using hz)
    obtain ⟨a2, b2⟩ := ga (f := fun z => (1 + z + lam / 2) / 2) (z := z) (by fun_prop) (by
      rw [show (1 + z + lam / 2) / 2 = (z + ((1 + lam / 2 : ℝ) : ℂ)) / ((2 : ℝ) : ℂ) by push_cast; ring, div_ofReal_im, add_im, ofReal_im]
      simpa using hz)
    exact ⟨((two_cpow_an z).1.mul a1).div a2 b2, div_ne_zero (mul_ne_zero (two_cpow_an _).2 b1) b2⟩

theorem vq_an (E : End) {R : ℕ} (hR : 0 < R) {σ : ℝ} (hσ : σ ≠ 0) : AnalyticAt ℂ (vq E R) σ ∧ vq E R σ ≠ 0 := by
  have h := im_kap hR hσ
  have h' : (-kap R σ).im ≠ 0 := by rw [neg_im]; exact neg_ne_zero.2 h
  have k : AnalyticAt ℂ (kap R) σ := by unfold kap; fun_prop
  obtain ⟨a1, b1⟩ := amp_an E h
  obtain ⟨a2, b2⟩ := amp_an E h'
  exact ⟨(a1.comp k).div (a2.comp (f := fun ζ => -kap R ζ) k.neg) b2, div_ne_zero b1 b2⟩

/-- The order of the gamma factors at the frequency. -/
noncomputable def ordA : End → ℂ → ℤ
  | .left m dn, z => gammaOrder (1 + z) - (gammaOrder ((1 + z + m + dn / 2) / 2) + gammaOrder ((1 + z + m - dn / 2) / 2))
  | .right lam, z => gammaOrder (1 + z) - gammaOrder ((1 + z + lam / 2) / 2)

theorem order_an {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (h0 : f z ≠ 0) : meromorphicOrderAt f z = (0 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff h.meromorphicAt]
  exact ⟨f, h, h0, Eventually.of_forall fun z => by simp⟩

theorem order_amp (E : End) {f : ℂ → ℂ} {c d : ℂ} (hf : ∀ ζ, f ζ = c + d * ζ) (hd : d ≠ 0) :
    MeromorphicAt (fun ζ => E.amp (f ζ)) 0 ∧ meromorphicOrderAt (fun ζ => E.amp (f ζ)) 0 = ordA E c := by
  have fd : ∀ a b : ℂ, b ≠ 0 → AnalyticAt ℂ (fun ζ => (a + d * ζ) * b) 0 ∧ deriv (fun ζ => (a + d * ζ) * b) 0 ≠ 0 := fun a b hb => by
    have : HasDerivAt (fun ζ : ℂ => (a + d * ζ) * b) (d * b) 0 := by
      simpa using (((hasDerivAt_id (0 : ℂ)).const_mul d).const_add a).mul_const b
    exact ⟨by fun_prop, by rw [this.deriv]; exact mul_ne_zero hd hb⟩
  have fg : ∀ (g : ℂ → ℂ) (a b : ℂ), b ≠ 0 → (∀ ζ, g ζ = (a + d * ζ) * b) → MeromorphicAt (fun ζ => Gamma (g ζ)) 0 ∧
      meromorphicOrderAt (fun ζ => Gamma (g ζ)) 0 = gammaOrder (g 0) := fun g a b hb hg => by
    obtain rfl : g = fun ζ => (a + d * ζ) * b := funext hg
    exact order_Gamma_comp (fd a b hb).1 (fd a b hb).2
  have f0 : f 0 = c := by rw [hf]; ring
  have e2 : ∀ s : ℂ, MeromorphicAt (fun ζ => (2 : ℂ) ^ (s * f ζ)) 0 ∧ meromorphicOrderAt (fun ζ => (2 : ℂ) ^ (s * f ζ)) 0 = (0 : ℤ) := fun s => by
    have : AnalyticAt ℂ (fun ζ => (2 : ℂ) ^ (s * f ζ)) 0 := by simp only [two_cpow, hf]; fun_prop
    exact ⟨this.meromorphicAt, order_an this (two_cpow_an _).2⟩
  have h2 : (1 / 2 : ℂ) ≠ 0 := by norm_num
  obtain ⟨a1, b1⟩ := fg (fun ζ => 1 + f ζ) (1 + c) 1 one_ne_zero fun ζ => by simp only [hf]; ring
  cases E with
  | left m dn =>
    obtain ⟨a0, b0⟩ := e2 (-1)
    simp only [neg_one_mul] at a0 b0
    obtain ⟨a2, b2⟩ := fg (fun ζ => (1 + f ζ + m + dn / 2) / 2) (1 + c + m + dn / 2) (1 / 2) h2 fun ζ => by simp only [hf]; ring
    obtain ⟨a3, b3⟩ := fg (fun ζ => (1 + f ζ + m - dn / 2) / 2) (1 + c + m - dn / 2) (1 / 2) h2 fun ζ => by simp only [hf]; ring
    refine ⟨(a0.mul a1).div (a2.mul a3), ?_⟩
    simp only [End.amp]
    rw [fun_meromorphicOrderAt_div (a0.fun_mul a1) (a2.fun_mul a3), fun_meromorphicOrderAt_mul a0 a1, fun_meromorphicOrderAt_mul a2 a3, b0, b1, b2, b3, f0, ordA]
    norm_cast
    rw [zero_add]
  | right lam =>
    obtain ⟨a0, b0⟩ := e2 1
    simp only [one_mul] at a0 b0
    obtain ⟨a2, b2⟩ := fg (fun ζ => (1 + f ζ + lam / 2) / 2) (1 + c + lam / 2) (1 / 2) h2 fun ζ => by simp only [hf]; ring
    refine ⟨(a0.mul a1).div a2, ?_⟩
    simp only [End.amp]
    rw [fun_meromorphicOrderAt_div (a0.fun_mul a1) a2, fun_meromorphicOrderAt_mul a0 a1, b0, b1, b2, f0, ordA]
    norm_cast
    rw [zero_add]

/-- The parity of the order. -/
theorem parity {E : End} (hE : E.Adm) {R : ℕ} (hR : E.Freq R) : (ordA E (R / 2) - ordA E (-(R / 2))) % 2 = 0 ↔ E.Free R := by
  obtain ⟨hR0, hRe⟩ := hR
  have h1 : gammaOrder (1 + R / 2 : ℂ) = 0 := by
    rw [gammaOrder_quarter (a := 4 + 2 * R) (by push_cast; ring), hit, ite_eq_right (by omega), neg_zero]
  have h2 : gammaOrder (1 + -(R / 2) : ℂ) = -hit (4 - 2 * R) := gammaOrder_quarter (by push_cast; ring)
  have h3 : hit (4 - 2 * R) = if R % 2 = 0 then 1 else 0 := by unfold hit; congr 1; apply propext; omega
  cases E with
  | left m dn =>
    have hp : R % 2 = dn % 2 := by simp only [End.Integral, Nat.even_iff] at hRe; omega
    have key := left_parity (m := m) (dn := dn) (R := R) hE hR0 hp
    have k1 : gammaOrder ((1 + R / 2 + m + dn / 2) / 2 : ℂ) = -hit (2 + (2 * m + dn) + R) := gammaOrder_quarter (by push_cast; ring)
    have k2 : gammaOrder ((1 + R / 2 + m - dn / 2) / 2 : ℂ) = -hit (2 + (2 * m - dn) + R) := gammaOrder_quarter (by push_cast; ring)
    have k3 : gammaOrder ((1 + -(R / 2) + m + dn / 2) / 2 : ℂ) = -hit (2 + (2 * m + dn) - R) := gammaOrder_quarter (by push_cast; ring)
    have k4 : gammaOrder ((1 + -(R / 2) + m - dn / 2) / 2 : ℂ) = -hit (2 + (2 * m - dn) - R) := gammaOrder_quarter (by push_cast; ring)
    simp only [ordA, End.Free]
    rw [h1, h2, h3, k1, k2, k3, k4, ← not_iff_not, ← key]
    generalize hit (2 + (2 * m + dn) + R) = a at *
    generalize hit (2 + (2 * m + dn) - R) = b at *
    generalize hit (2 + (2 * m - dn) + R) = c at *
    generalize hit (2 + (2 * m - dn) - R) = d at *
    split_ifs <;> omega
  | right lam =>
    have hp : ((R : ℤ) - lam) % 2 = 0 := by simp only [End.Integral, Nat.even_iff, Int.even_iff] at hRe; omega
    have key := right_parity (lam := lam) (R := R) hR0 hp
    have k1 : gammaOrder ((1 + R / 2 + lam / 2) / 2 : ℂ) = -hit (2 + lam + R) := gammaOrder_quarter (by push_cast; ring)
    have k3 : gammaOrder ((1 + -(R / 2) + lam / 2) / 2 : ℂ) = -hit (2 + lam - R) := gammaOrder_quarter (by push_cast; ring)
    simp only [ordA, End.Free]
    rw [h1, h2, h3, k1, k3, ← not_iff_not, ← key]
    split_ifs <;> omega

/-- **The phase.** -/
theorem exists_phase {E : End} (hE : E.Adm) {R : ℕ} (hR : E.Freq R) : ∃ θ : ℝ → ℝ, IsHol θ ∧ (∀ σ ≠ 0, exp (2 * θ σ * I) = E.phaseFactor R σ) ∧
    (E.Free R → exp (2 * θ 0 * I) = -1) ∧ (¬E.Free R → exp (2 * θ 0 * I) = 1) := by
  have hR0 := hR.1
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
  obtain ⟨m1, o1⟩ := order_amp E (f := kap R) (c := R / 2) (d := I / R) (fun ζ => by rw [kap]; ring) (div_ne_zero I_ne_zero hRC)
  obtain ⟨m2, o2⟩ := order_amp E (f := fun ζ => -kap R ζ) (c := -(R / 2)) (d := -(I / R)) (fun ζ => by rw [kap]; ring) (neg_ne_zero.2 (div_ne_zero I_ne_zero hRC))
  set k : ℤ := ordA E (R / 2) - ordA E (-(R / 2)) with hk
  have mv : MeromorphicAt (vq E R) 0 := m1.div m2
  have ov : meromorphicOrderAt (vq E R) 0 = k := by
    unfold vq
    rw [fun_meromorphicOrderAt_div m1 m2, o1, o2, hk]; norm_cast
  obtain ⟨g, hg, hg0, hge⟩ := (meromorphicOrderAt_eq_int_iff mv).1 ov
  simp only [sub_zero, smul_eq_mul] at hge
  set w0 : ℂ → ℂ := fun ζ => -(vq E R ζ / vq E R (-ζ)) with hw0
  set w : ℂ → ℂ := Function.update w0 0 (-(-1) ^ k) with hw
  have wne : ∀ ζ ≠ 0, w ζ = w0 ζ := fun ζ hζ => Function.update_of_ne hζ _ _
  have neg_tend : Tendsto (fun ζ : ℂ => -ζ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ζ : ℂ => -ζ) (𝓝 0) (𝓝 (-0)) := tendsto_neg 0
      rw [neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ζ hζ using neg_ne_zero.2 hζ
  have hg' : AnalyticAt ℂ (fun ζ => g (-ζ)) 0 := by
    have h1 : AnalyticAt ℂ (fun ζ : ℂ => -ζ) 0 := by fun_prop
    exact AnalyticAt.comp (g := g) (f := fun ζ : ℂ => -ζ) (by simpa using hg) h1
  have an0 : AnalyticAt ℂ w 0 := by
    have h1 : AnalyticAt ℂ (fun ζ => -(-1 : ℂ) ^ k * (g ζ / g (-ζ))) 0 := analyticAt_const.mul (hg.div hg' (by simpa using hg0))
    refine h1.congr ?_
    have h2 : ∀ᶠ ζ in 𝓝[≠] (0 : ℂ), -(-1 : ℂ) ^ k * (g ζ / g (-ζ)) = w ζ := by
      filter_upwards [hge, neg_tend.eventually hge, self_mem_nhdsWithin] with ζ h3 h4 h5
      have h5 : ζ ≠ 0 := h5
      have h6 : (-1 : ℂ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
      have h7 : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_zpow]; norm_num
      rw [wne ζ h5, hw0]
      simp only
      rw [h3, h4, show -ζ = -1 * ζ by ring, mul_zpow, show -1 * ζ = -ζ by ring]
      by_cases h8 : g (-ζ) = 0
      · simp [h8]
      · have := zpow_ne_zero k h5
        field_simp
        linear_combination (-g ζ) * h7
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h2] with ζ hζ
    by_cases h3 : ζ = 0
    · subst h3
      rw [hw, Function.update_self, neg_zero, div_self hg0, mul_one]
    · exact hζ h3
  have hpf : ∀ σ : ℝ, σ ≠ 0 → w σ = E.phaseFactor R σ := fun σ hσ => by
    rw [wne _ (by exact_mod_cast hσ), hw0, phaseFactor_eq, conj_vq]
  have an : ∀ σ : ℝ, AnalyticAt ℂ w σ := fun σ => by
    by_cases hσ : σ = 0
    · rw [hσ]; exact_mod_cast an0
    · have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
      have h1 := vq_an E hR0 (σ := -σ) (neg_ne_zero.2 hσ)
      rw [ofReal_neg] at h1
      have h2 : AnalyticAt ℂ w0 σ := by
        refine ((vq_an E hR0 hσ).1.div ?_ h1.2).neg
        exact AnalyticAt.comp (g := vq E R) (f := fun ζ : ℂ => -ζ) h1.1 (by fun_prop)
      refine h2.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hσ'] with ζ hζ using (wne ζ hζ).symm
  have hnorm : ∀ σ : ℝ, ‖w σ‖ = 1 := fun σ => by
    by_cases hσ : σ = 0
    · rw [hσ, hw, ofReal_zero, Function.update_self, norm_neg, norm_zpow, norm_neg, norm_one, one_zpow]
    · have h1 := (vq_an E hR0 hσ).2
      rw [hpf σ hσ, phaseFactor_eq, norm_neg, norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2 h1)]
  obtain ⟨θ, h1, h2⟩ := exists_lift an hnorm
  have h3 : exp (2 * θ 0 * I) = -(-1) ^ k := by rw [h2, hw, ofReal_zero, Function.update_self]
  have h4 := parity hE hR
  rw [← hk] at h4
  refine ⟨θ, h1, fun σ hσ => (h2 σ).trans (hpf σ hσ), fun hf => ?_, fun hf => ?_⟩
  · rw [h3, (Int.even_iff.2 (h4.2 hf)).neg_one_zpow]
  · rw [h3, (Int.not_even_iff_odd.1 fun h => hf (h4.1 (Int.even_iff.1 h))).neg_one_zpow, neg_neg]

end ZeroWaves.Phase

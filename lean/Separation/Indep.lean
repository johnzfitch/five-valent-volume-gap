/-
"Completeness of Separation" (`complete.tex`) with the last part of Proposition 2.2 of `phase.tex`: the products `f* C f` for different ordinary parameters `E` are independent.
The derivative `∂_w` acts on the holomorphic factors only, so a relation can be multiplied by the parameters.
-/
import Separation.Converse

namespace Separation.Indep

open Complex Filter Topology Set ComplexConjugate MeasureTheory PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Herm Separation.Converse HalfStrip

/-- The derivative `∂_w` of a relation `∑ conj (g_i) h_i = 0`. -/
theorem step {ι : Type*} {s : Finset ι} {Ω : Set ℂ} (hΩ : IsOpen Ω) {g h : ι → ℂ → ℂ} (hg : ∀ i ∈ s, DifferentiableOn ℂ (g i) Ω)
    (hh : ∀ i ∈ s, DifferentiableOn ℂ (h i) Ω) (h0 : ∀ w ∈ Ω, ∑ i ∈ s, conj (g i w) * h i w = 0) : ∀ w ∈ Ω, ∑ i ∈ s, conj (g i w) * deriv (h i) w = 0 := by
  intro w hw
  have key : ∀ b : ℂ, ∑ i ∈ s, (conj (deriv (g i) w * b) * h i w + conj (g i w) * (deriv (h i) w * b)) = 0 := fun b => by
    have e : HasDerivAt (fun x : ℝ => w + x * b) b 0 := by simpa using ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const b).const_add w
    have e0 : w + ((0 : ℝ) : ℂ) * b = w := by simp
    have hd : ∀ {k : ℂ → ℂ}, DifferentiableOn ℂ k Ω → HasDerivAt (fun x : ℝ => k (w + x * b)) (deriv k w * b) 0 := fun hk => by
      have h1 := (hk.differentiableAt (hΩ.mem_nhds hw)).hasDerivAt
      rw [← e0] at h1
      have h2 := h1.comp (0 : ℝ) e
      rwa [e0] at h2
    have h1 : HasDerivAt (fun x : ℝ => ∑ i ∈ s, conj (g i (w + x * b)) * h i (w + x * b))
        (∑ i ∈ s, (conj (deriv (g i) w * b) * h i w + conj (g i w) * (deriv (h i) w * b))) 0 := by
      have := HasDerivAt.fun_sum (u := s) fun i hi => ((hd (hg i hi)).star).fun_mul (hd (hh i hi))
      simp only [e0] at this
      exact this
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    have hc : ContinuousAt (fun x : ℝ => w + x * b) 0 := e.continuousAt
    filter_upwards [hc.eventually_mem (hΩ.mem_nhds (by simpa using hw))] with x hx using h0 _ hx
  have k1 := key 1
  have k2 := key I
  simp only [map_mul, conj_I, mul_one] at k1 k2
  rw [Finset.sum_add_distrib] at k1 k2
  have e1 : ∑ i ∈ s, conj (deriv (g i) w) * -I * h i w = -I * ∑ i ∈ s, conj (deriv (g i) w) * h i w := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i ∈ s, conj (g i w) * (deriv (h i) w * I) = I * ∑ i ∈ s, conj (g i w) * deriv (h i) w := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2] at k2
  linear_combination (1 / 2) * k1 - (I / 2) * k2 + (1 / 2 * (∑ i ∈ s, conj (g i w) * deriv (h i) w) - 1 / 2 * ∑ i ∈ s, conj (deriv (g i) w) * h i w) * I_sq

/-- Relations between products for different parameters are trivial. -/
theorem independent {Ω : Set ℂ} (hΩ : IsOpen Ω) {q : ℂ → ℂ} (s : Finset ℂ) : ∀ g h : ℂ → Fin 2 → ℂ → ℂ, (∀ E ∈ s, ∀ a, DifferentiableOn ℂ (g E a) Ω) →
    (∀ E ∈ s, ∀ a, Sol Ω (fun w => q w + E) (h E a)) → (∀ w ∈ Ω, ∑ E ∈ s, ∑ a, conj (g E a w) * h E a w = 0) →
      ∀ E ∈ s, ∀ w ∈ Ω, ∑ a, conj (g E a w) * h E a w = 0 := by
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _ _ E hE; simp at hE
  | insert E₀ s hE₀ ih =>
    intro g h hg hh h0
    have h1 : ∀ w ∈ Ω, ∑ i ∈ insert E₀ s ×ˢ (Finset.univ : Finset (Fin 2)), conj (g i.1 i.2 w) * h i.1 i.2 w = 0 := fun w hw => by
      rw [Finset.sum_product]; exact h0 w hw
    have hg' : ∀ i ∈ insert E₀ s ×ˢ (Finset.univ : Finset (Fin 2)), DifferentiableOn ℂ (g i.1 i.2) Ω := fun i hi => hg _ (Finset.mem_product.1 hi).1 _
    have hh' : ∀ i ∈ insert E₀ s ×ˢ (Finset.univ : Finset (Fin 2)), Sol Ω (fun w => q w + i.1) (h i.1 i.2) := fun i hi => hh _ (Finset.mem_product.1 hi).1 _
    have h2 := step hΩ hg' (fun i hi => (hh' i hi).1) h1
    have h3 := step hΩ hg' (fun i hi => fun w hw => ((hh' i hi).hasDerivAt' hΩ hw).differentiableAt.differentiableWithinAt) h2
    have h4 : ∀ w ∈ Ω, ∑ E ∈ insert E₀ s, E * ∑ a, conj (g E a w) * h E a w = 0 := fun w hw => by
      have a1 := h3 w hw
      rw [Finset.sum_product] at a1
      have a2 : ∀ E ∈ insert E₀ s, ∑ a, conj (g E a w) * deriv (deriv (h E a)) w = q w * (∑ a, conj (g E a w) * h E a w) + E * ∑ a, conj (g E a w) * h E a w := fun E hE => by
        rw [← add_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [(hh E hE a).2 w hw]; ring
      rw [Finset.sum_congr rfl a2, Finset.sum_add_distrib, ← Finset.mul_sum, h0 w hw, mul_zero, zero_add] at a1
      exact a1
    have h5 := ih g (fun E a w => (E - E₀) * h E a w) (fun E hE => hg E (Finset.mem_insert_of_mem hE)) (fun E hE a => by
      simpa using (hh E (Finset.mem_insert_of_mem hE) a).comb (hh E (Finset.mem_insert_of_mem hE) a) hΩ (E - E₀) 0) fun w hw => by
        have a1 := h4 w hw
        have a2 := h0 w hw
        rw [Finset.sum_insert hE₀] at a1 a2
        have a3 : ∑ E ∈ s, ∑ a, conj (g E a w) * ((E - E₀) * h E a w) = (∑ E ∈ s, E * ∑ a, conj (g E a w) * h E a w) - E₀ * ∑ E ∈ s, ∑ a, conj (g E a w) * h E a w := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun E _ => by rw [← sub_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        rw [a3]
        linear_combination a1 - E₀ * a2
    have h6 : ∀ E ∈ s, ∀ w ∈ Ω, ∑ a, conj (g E a w) * h E a w = 0 := fun E hE w hw => by
      have a1 := h5 E hE w hw
      have a2 : ∑ a, conj (g E a w) * ((E - E₀) * h E a w) = (E - E₀) * ∑ a, conj (g E a w) * h E a w := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [a2] at a1
      exact (mul_eq_zero.1 a1).resolve_left (sub_ne_zero.2 fun h => hE₀ (h ▸ hE))
    intro E hE w hw
    rcases Finset.mem_insert.1 hE with rfl | hE
    · have a1 := h0 w hw
      rwa [Finset.sum_insert hE₀, Finset.sum_eq_zero fun E hE => h6 E hE w hw, add_zero] at a1
    · exact h6 E hE w hw

/-- The form as a sum of products. -/
theorem bf_sum (C : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : bf C v v = ∑ a, conj (∑ b, conj (C b a) * v b) * v a := by
  rw [bf_eq]; simp [Fin.sum_univ_two]; ring

/-- **Proposition 2.2**, last part. -/
theorem products_independent {m dn : ℕ} {lam : ℤ} {c : ℝ} (hc : 0 < c) (s : Finset ℂ) (q : ℂ → H × H)
    (hq : ∀ E ∈ s, IsProductPair m dn lam (c ^ 2) E (q E)) (h0 : ∑ E ∈ s, q E = 0) : ∀ E ∈ s, q E = 0 := by
  choose! f C T h1 h2 using hq
  set K : ℂ → ℂ → ℂ := fun E w => bf (C E) (fun a => f E a w) fun a => f E a w with hKd
  have hs : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
  have hso : IsOpen strip := isOpen_Ioi.prod isOpen_Ioo
  have im0 : ∀ E ∈ s, ∀ w, K E w = ((K E w).re : ℂ) := fun E hE w => Complex.ext (by simp) (by rw [ofReal_im]; exact bf_im (T E hE).herm _)
  -- the sums of the pairs vanish almost everywhere, hence everywhere
  have cont : ∀ E ∈ s, ContinuousOn (fun w => (K E w).re) Rp := fun E hE => by
    have : ∀ a, ContinuousOn (f E a) Rp := fun a => ((T E hE).sol a).1.continuousOn
    simp only [hKd, bf_eq]
    refine continuous_re.comp_continuousOn ?_
    exact ((continuous_conj.comp_continuousOn (this 0)).mul ((continuousOn_const.mul (this 0)).add (continuousOn_const.mul (this 1)))).add
      ((continuous_conj.comp_continuousOn (this 1)).mul ((continuousOn_const.mul (this 0)).add (continuousOn_const.mul (this 1))))
  have mU : ∀ p ∈ strip, up p ∈ Rp := fun p hp => by have : 0 < p.1 := hp.1; simpa [Rp, up] using this
  have mD : ∀ p ∈ strip, LinearTest.dn p ∈ Rp := fun p hp => by have : 0 < p.1 := hp.1; simpa [Rp, LinearTest.dn] using this
  have pr : ∀ E ∈ s, ∀ p, product (f E) (C E) p.1 (-p.2) = (K E (LinearTest.dn p)).re ∧ product (f E) (C E) p.1 p.2 = (K E (up p)).re := fun E hE p => by
    refine ⟨?_, rfl⟩
    simp only [hKd]; unfold product bf LinearTest.dn; push_cast; simp only [neg_mul, ← sub_eq_add_neg]
  have ae0 : ∀ᵐ p ∂volume.restrict strip, ∑ E ∈ s, (K E (up p)).re = 0 ∧ ∑ E ∈ s, (K E (LinearTest.dn p)).re = 0 := by
    have b1 : ∀ᵐ p ∂volume.restrict strip, ∀ E ∈ s, (q E).1 p = ((K E (LinearTest.dn p)).re - (K E (up p)).re) / 2 ∧
        (q E).2 p = ((K E (LinearTest.dn p)).re + (K E (up p)).re) / 2 := by
      refine (Finset.eventually_all s).2 fun E hE => ?_
      filter_upwards [h1 E hE, h2 E hE] with p a1 a2
      rw [a1, a2, (pr E hE p).1, (pr E hE p).2]; exact ⟨rfl, rfl⟩
    have b2 : (∑ E ∈ s, (q E).1 : H) = 0 := by have := congrArg Prod.fst h0; rwa [Prod.fst_sum] at this
    have b3 : (∑ E ∈ s, (q E).2 : H) = 0 := by have := congrArg Prod.snd h0; rwa [Prod.snd_sum] at this
    have b4 := Lp.coeFn_finsetSum s fun E => (q E).1
    have b5 := Lp.coeFn_finsetSum s fun E => (q E).2
    rw [b2] at b4
    rw [b3] at b5
    filter_upwards [b1, b4, b5, Lp.coeFn_zero ℝ 2 (volume.restrict strip)] with p a1 a2 a3 a4
    rw [a4] at a2 a3
    simp only [Finset.sum_apply, Pi.zero_apply] at a2 a3
    rw [Finset.sum_congr rfl fun E hE => (a1 E hE).1, ← Finset.sum_div, Finset.sum_sub_distrib] at a2
    rw [Finset.sum_congr rfl fun E hE => (a1 E hE).2, ← Finset.sum_div, Finset.sum_add_distrib] at a3
    constructor <;> linarith
  have cUp : ContinuousOn (fun p => ∑ E ∈ s, (K E (up p)).re) strip := continuousOn_finsetSum _ fun E hE => (cont E hE).comp cont_up.continuousOn mU
  have cDn : ContinuousOn (fun p => ∑ E ∈ s, (K E (LinearTest.dn p)).re) strip := continuousOn_finsetSum _ fun E hE => (cont E hE).comp cont_dn.continuousOn mD
  have zU := Measure.eqOn_open_of_ae_eq (ae0.mono fun p h => h.1) hso cUp (continuousOn_const (c := (0 : ℝ)))
  have zD := Measure.eqOn_open_of_ae_eq (ae0.mono fun p h => h.2) hso cDn (continuousOn_const (c := (0 : ℝ)))
  -- independence on both open strips
  have main : ∀ Ω : Set ℂ, IsOpen Ω → Ω ⊆ Rp → (∀ w ∈ Ω, ∑ E ∈ s, (K E w).re = 0) → ∀ E ∈ s, ∀ w ∈ Ω, (K E w).re = 0 := fun Ω hΩ hsub hz E hE w hw => by
    have b1 := independent hΩ (q := coeff m (dn / 2) lam (c ^ 2)) s (fun E a w => ∑ b, conj (C E b a) * f E b w) (f ·)
      (fun E hE a => DifferentiableOn.fun_sum fun b _ => (((T E hE).sol b).1.mono hsub).const_mul _)
      (fun E hE a => (show Sol Rp _ (f E a) from (T E hE).sol a).mono hsub) (fun w hw => by
        have : ∑ E ∈ s, K E w = 0 := by
          rw [Finset.sum_congr rfl fun E hE => im0 E hE w, ← ofReal_sum, hz w hw, ofReal_zero]
        rw [← this]
        exact Finset.sum_congr rfl fun E _ => (bf_sum _ _).symm) E hE w hw
    have b2 : K E w = 0 := (bf_sum _ _).trans b1
    rw [b2, zero_re]
  have o1 : IsOpen (Rp ∩ Up) := isOpen_Rp.inter isOpen_Up
  have o2 : IsOpen (Rp ∩ Lo) := isOpen_Rp.inter isOpen_Lo
  have m1 := main _ o1 inter_subset_left fun w hw => by
    have := zU (show ((w.re, w.im) : ℝ × ℝ) ∈ strip from ⟨hw.1, hw.2⟩)
    simpa [up] using this
  have m2 := main _ o2 inter_subset_left fun w hw => by
    have := zD (show ((w.re, -w.im) : ℝ × ℝ) ∈ strip from ⟨hw.1, by linarith [hw.2.2], by linarith [hw.2.1]⟩)
    simpa [LinearTest.dn] using this
  intro E hE
  have p1 : ∀ p ∈ strip, (K E (up p)).re = 0 := fun p hp => m1 E hE _ ⟨mU p hp, by simpa [Up, up] using hp.2⟩
  have p2 : ∀ p ∈ strip, (K E (LinearTest.dn p)).re = 0 := fun p hp => m2 E hE _ ⟨mD p hp, by simp only [Lo, LinearTest.dn, mem_ofPred_eq]; simpa using hp.2.symm⟩
  refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
  · filter_upwards [h1 E hE, Lp.coeFn_zero ℝ 2 (volume.restrict strip), ae_restrict_mem hs] with p a1 a2 hp
    rw [a1, (pr E hE p).1, (pr E hE p).2, p1 p hp, p2 p hp]; simp only [Prod.fst_zero]; rw [a2]; simp
  · filter_upwards [h2 E hE, Lp.coeFn_zero ℝ 2 (volume.restrict strip), ae_restrict_mem hs] with p a1 a2 hp
    rw [a1, (pr E hE p).1, (pr E hE p).2, p1 p hp, p2 p hp]; simp only [Prod.snd_zero]; rw [a2]; simp

end Separation.Indep

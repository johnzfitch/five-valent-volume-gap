/-
The independence of products for different ordinary parameters, for products of solutions with a Hermitian matrix that need not satisfy the test. The proof is the one of
`Indep.lean`, which uses only these two properties.
-/
import Separation.Indep

namespace Separation.Weak

open Complex Filter Topology Set ComplexConjugate MeasureTheory PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Herm Separation.Converse Separation.Indep HalfStrip

/-- A pair of parts of a product `f* C f` of solutions with the parameter `E`. -/
def WP (m dn : ℕ) (lam : ℤ) (ρ : ℝ) (E : ℂ) (q : H × H) : Prop :=
  ∃ (f : Fin 2 → ℂ → ℂ) (C : Matrix (Fin 2) (Fin 2) ℂ), (∀ a, IsSol m (dn / 2) lam ρ E (f a)) ∧ C.IsHermitian ∧
    q.1 =ᵐ[volume.restrict strip] (fun p => (product f C p.1 (-p.2) - product f C p.1 p.2) / 2) ∧
    q.2 =ᵐ[volume.restrict strip] fun p => (product f C p.1 (-p.2) + product f C p.1 p.2) / 2

/-- Products for different parameters are independent. -/
theorem products_independent {m dn : ℕ} {lam : ℤ} {c : ℝ} (s : Finset ℂ) (q : ℂ → H × H)
    (hq : ∀ E ∈ s, WP m dn lam (c ^ 2) E (q E)) (h0 : ∑ E ∈ s, q E = 0) : ∀ E ∈ s, q E = 0 := by
  choose! f C T T' h1 h2 using hq
  set K : ℂ → ℂ → ℂ := fun E w => bf (C E) (fun a => f E a w) fun a => f E a w with hKd
  have hs : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
  have hso : IsOpen strip := isOpen_Ioi.prod isOpen_Ioo
  have im0 : ∀ E ∈ s, ∀ w, K E w = ((K E w).re : ℂ) := fun E hE w => Complex.ext (by simp) (by rw [ofReal_im]; exact bf_im (T' E hE) _)
  -- the sums of the pairs vanish almost everywhere, hence everywhere
  have cont : ∀ E ∈ s, ContinuousOn (fun w => (K E w).re) Rp := fun E hE => by
    have : ∀ a, ContinuousOn (f E a) Rp := fun a => ((T E hE) a).1.continuousOn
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
      (fun E hE a => DifferentiableOn.fun_sum fun b _ => (((T E hE) b).1.mono hsub).const_mul _)
      (fun E hE a => (show Sol Rp _ (f E a) from (T E hE) a).mono hsub) (fun w hw => by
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

end Separation.Weak

/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 4: the lower bound for the min-max values. If the bound fails along a
sequence `c → 0`, there are test functions of norm `√L`, orthogonal to the modes of the records below the level, with too small an image. In
the limit on the long rectangle they contradict the completeness of the modes.
-/
import FreeEnd.LowerPick
import FreeEnd.LowerSpec

namespace FreeEnd.Lower

open MeasureTheory Set HalfStrip Filter Topology FreeEnd.Lower.Energy FreeEnd.Lower.Scale FreeEnd.Lower.Sum FreeEnd.Lower.Rect FreeEnd.Lower.Spec

variable {m dn : ℕ} {lam : ℤ}

theorem len_tendsto : Tendsto len (𝓝[>] 0) atTop := by
  have h : Tendsto (fun c : ℝ => -2 * Real.log c) (𝓝[>] 0) atTop :=
    Real.tendsto_log_nhdsGT_zero.const_mul_atBot_of_neg (by norm_num)
  refine h.congr fun c => ?_
  rw [len, one_div, Real.log_inv, Real.log_pow]; push_cast; ring

/-- The lower bound, by the limit on the long rectangle. -/
theorem form_lower (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝[>] 0, formLevel m dn lam i - ε ≤ len c * minMaxValue (stripGraph m (dn / 2) lam c (Even dn)) i := by
  classical
  by_contra hcon
  rw [not_eventually] at hcon
  -- the records below the level
  have hen := Count.encard_lt_formLevel m dn lam i
  have hfin : {q | IsRecord dn q ∧ recordValue m dn lam q < formLevel m dn lam i}.Finite :=
    finite_of_encard_le_coe hen
  have hcard : hfin.toFinset.card ≤ i := by
    rw [hfin.encard_eq_coe_toFinset_card] at hen; exact_mod_cast hen
  have hsm : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c ∧ c < Real.exp (-1) ∧ 16 ≤ len c := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Real.exp_pos (-1))), len_tendsto.eventually_ge_atTop 16]
      with c h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨c, hc0, hc⟩ := exists_seq_forall_of_frequently (hcon.and_eventually hsm)
  simp only [not_le] at hc
  have hL : Tendsto (fun k => len (c k)) atTop atTop := len_tendsto.comp hc0
  set x := formLevel m dn lam i - ε with hx
  have hx0 : 0 < x := lt_of_le_of_lt (mul_nonneg (by linarith [(hc 0).2.2.2]) (minMaxValue_nonneg _ _)) (hc 0).1
  choose F hF hm hS using fun k => Pick.pick hpar hfin.toFinset hcard (hc k).2.1 (hc k).2.2.1 (hc k).2.2.2 (hc k).1
  obtain ⟨ψ, hψ, u, hu, hl⟩ := exists_rect hF hL
  have hL' := hL.comp hψ.tendsto_atTop
  have h1 := mass_lim hpar (fun k => hF (ψ k)) hL' (fun k => hm (ψ k)) hl
  have h2 := level_le (m := m) (dn := dn) (lam := lam) hu (y := x) (l := formLevel m dn lam i) (by linarith)
    (fun Q hQ => spec hpar hmn (fun k => hF (ψ k)) hL' hl Q hQ) fun q hq hql => by
      refine tendsto_nhds_unique (coef_lim (fun k => hF (ψ k)) hL' hl q) ?_
      simp only [hS _ q (hfin.mem_toFinset.2 ⟨hq, hql⟩)]
      exact tendsto_const_nhds
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (formLevel m dn lam i))]

end FreeEnd.Lower

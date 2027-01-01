/-
The lower bound of `form_limit`, part 17: the limit on the long rectangle. The rescaled test functions have a continuous limit of norm at
least one, and the image bounds the values of the records in the limit.
-/
import FreeEnd.LowerScale

namespace FreeEnd.Lower.Rect

open MeasureTheory Set HalfStrip FreeEnd.RightMass FreeEnd.Upper FreeEnd.Lower.Calc FreeEnd.Lower.Pot FreeEnd.Lower.Energy FreeEnd.Lower.Local
  FreeEnd.Lower.Sum FreeEnd.Lower.Green FreeEnd.Lower.Bessel FreeEnd.Lower.Scale Filter Topology

variable {m dn : ℕ} {lam : ℤ} {X : ℝ}

/-- The unit rectangle. -/
def R1 : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 Real.pi

theorem uu_bound (m dn : ℕ) (lam : ℤ) (X : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ c F, Good m dn lam X c F → 16 ≤ len c → ∀ p ∈ R1, |uu c F p| ≤ M := by
  obtain ⟨Z, hZ0, hZ⟩ := energy m dn lam X
  have hpi := Real.pi_pos
  refine ⟨√Z * √Real.pi, by positivity, fun c F h hy p hp => ?_⟩
  obtain ⟨a1, a2, a3⟩ := sqrt_facts hy
  have h1 := uu_mem hy hp.1
  have hs0 : 0 ≤ √(len c) + (len c - √(len c) - √(len c)) * p.1 := by linarith [h1.1]
  have h3 := F_sub_sq h (hZ c F h) (s := √(len c) + (len c - √(len c) - √(len c)) * p.1) ⟨hs0, by linarith [h1.2]⟩ ⟨le_rfl, hpi.le⟩ hp.2
  rw [h.core.2.2.2.2.1 _ hs0, sub_zero, sub_zero, abs_of_nonneg hp.2.1] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp.2.2) (Real.sqrt_nonneg _))

variable {c : ℕ → ℝ} {F : ℕ → ℝ × ℝ → ℝ}

theorem sq_exp (c : ℝ) (hc : 0 < c) (s : ℝ) : c ^ 2 * Real.exp s = Real.exp (s - len c) := sq_mul_exp hc s

/-- A subsequence of the rescaled functions converges at each point of the rectangle. -/
theorem exists_rect (h : ∀ k, Good m dn lam X (c k) (F k)) (hL : Tendsto (fun k => len (c k)) atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ u : ℝ × ℝ → ℝ, Continuous u ∧ ∀ p ∈ R1, Tendsto (fun k => uu (c (ψ k)) (F (ψ k)) p) atTop (𝓝 (u p)) := by
  have hpi := Real.pi_pos
  have : Nonempty R1 := ⟨⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, hpi.le⟩⟩
  obtain ⟨M, hM0, hM⟩ := uu_bound m dn lam X
  obtain ⟨D, hD0, hD⟩ := Mass.increment m dn lam X
  obtain ⟨Z, hZ0, hZ⟩ := energy m dn lam X
  have hb : ∀ x : R1, ∃ M : ℝ, ∀ᶠ k in atTop, |uu (c k) (F k) x| ≤ M := fun x => by
    refine ⟨M, ?_⟩
    filter_upwards [hL.eventually_ge_atTop 16] with k hk using hM _ _ (h k) hk x x.2
  have he : ∀ x : R1, ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ᶠ k in atTop, ∀ y : R1, dist y x < δ → |uu (c k) (F k) y - uu (c k) (F k) x| ≤ ε :=
      fun x ε hε => by
    obtain ⟨⟨x, t⟩, hx, ht⟩ := x
    have hc1 : Tendsto (fun r : ℝ => √Z * √r + D * √r) (𝓝 0) (𝓝 0) := by
      have h1 : Continuous fun r : ℝ => √Z * √r + D * √r := by fun_prop
      have h2 := h1.tendsto 0
      simpa using h2
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (hc1.eventually_le_const (show (0 : ℝ) < ε / 2 by positivity))
    have h2 : Tendsto (fun k => D * (Real.exp (-√(len (c k))) + Real.exp (-√(len (c k))))) atTop (𝓝 0) := by
      have h3 := lim_exp.comp hL
      simpa using (h3.add h3).const_mul D
    refine ⟨δ / 2, by positivity, ?_⟩
    filter_upwards [hL.eventually_ge_atTop 16, h2.eventually_le_const (show (0 : ℝ) < ε / 2 by positivity)] with k hk hk2
    rintro ⟨⟨x', t'⟩, hx', ht'⟩ hy
    rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hy
    simp only at hy
    obtain ⟨a1, a2, a3⟩ := sqrt_facts hk
    -- one estimate for both orders
    have key : ∀ {x x' : ℝ}, x ∈ Icc (0 : ℝ) 1 → x' ∈ Icc (0 : ℝ) 1 → x ≤ x' → |uu (c k) (F k) (x', t) - uu (c k) (F k) (x, t)| ≤
        D * (√|x' - x| + (Real.exp (-√(len (c k))) + Real.exp (-√(len (c k))))) := fun {x x'} hx hx' hxx => by
      have m1 := uu_mem hk hx
      have m2 := uu_mem hk hx'
      have hd : 0 ≤ len (c k) - √(len (c k)) - √(len (c k)) := by linarith
      refine (hD _ _ (h k) _ _ (by linarith [m1.1]) (by nlinarith) (by linarith [m2.2]) t ht).trans (mul_le_mul_of_nonneg_left ?_ hD0)
      refine add_le_add (Real.sqrt_le_sqrt ?_) (add_le_add (Real.exp_le_exp.2 (by linarith [m1.1])) ?_)
      · rw [div_le_iff₀ (by linarith), abs_of_nonneg (sub_nonneg.2 hxx)]
        nlinarith [sub_nonneg.2 hxx]
      · rw [sq_exp _ (h k).pos]; exact Real.exp_le_exp.2 (by linarith [m2.2])
    have b1 : |uu (c k) (F k) (x', t) - uu (c k) (F k) (x, t)| ≤ D * (√|x' - x| + (Real.exp (-√(len (c k))) + Real.exp (-√(len (c k))))) := by
      rcases le_total x x' with h3 | h3
      · exact key hx hx' h3
      · rw [abs_sub_comm, abs_sub_comm x' x]; exact key hx' hx h3
    have m2 := uu_mem hk hx'
    have b2 : |uu (c k) (F k) (x', t') - uu (c k) (F k) (x', t)| ≤ √Z * √|t' - t| :=
      F_sub_sq (h k) (hZ _ _ (h k)) ⟨by linarith [m2.1], by linarith [m2.2]⟩ ht ht'
    have b3 := abs_add_le (uu (c k) (F k) (x', t') - uu (c k) (F k) (x', t)) (uu (c k) (F k) (x', t) - uu (c k) (F k) (x, t))
    rw [sub_add_sub_cancel] at b3
    have b4 := h1 (y := δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    have b5 : √Z * √|t' - t| ≤ √Z * √(δ / 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy.2.le) (Real.sqrt_nonneg _)
    have b6 : D * √|x' - x| ≤ D * √(δ / 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy.1.le) hD0
    rw [mul_add] at b1
    linarith
  obtain ⟨ψ, hψ, g, hg, hl⟩ := Extract.extract (X := R1) (f := fun k p => uu (c k) (F k) p) hb he
  refine ⟨ψ, hψ, fun p => g ⟨(projIcc 0 1 zero_le_one p.1, projIcc 0 Real.pi hpi.le p.2), (projIcc 0 1 zero_le_one p.1).2, (projIcc 0 Real.pi hpi.le p.2).2⟩, ?_, fun p hp => ?_⟩
  · refine hg.comp (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _)
    · exact continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    · exact continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
  · have h1 := hl ⟨p, hp⟩
    have e : (⟨(projIcc 0 1 zero_le_one p.1, projIcc 0 Real.pi hpi.le p.2), (projIcc 0 1 zero_le_one p.1).2, (projIcc 0 Real.pi hpi.le p.2).2⟩ : R1) = ⟨p, hp⟩ :=
      Subtype.ext (Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hp.1)) (congrArg Subtype.val (projIcc_of_mem hpi.le hp.2)))
    simp only [e]
    exact h1

variable {u : ℝ × ℝ → ℝ}

theorem coef_lim (h : ∀ k, Good m dn lam X (c k) (F k)) (hL : Tendsto (fun k => len (c k)) atTop atTop)
    (hl : ∀ p ∈ R1, Tendsto (fun k => uu (c k) (F k) p) atTop (𝓝 (u p))) (q : ℕ × ℕ) :
    Tendsto (fun k => coef m dn lam (uu (c k) (F k)) q) atTop (𝓝 (coef m dn lam u q)) := by
  obtain ⟨M, hM0, hM⟩ := uu_bound m dn lam X
  simp_rw [coef_eq]
  have c1 := continuous_md (leftFree m dn q.1) (kk m dn lam q)
  refine dbl (G := fun k p => uu (c k) (F k) p * Real.sin (q.1 / 2 * p.2) * md (leftFree m dn q.1) (kk m dn lam q) p.1)
    (G₀ := fun p => u p * Real.sin (q.1 / 2 * p.2) * md (leftFree m dn q.1) (kk m dn lam q) p.1) (fun k => ?_) (M := M) ?_ fun p hp => ?_
  · have := continuous_uu (c k) (h k).core.1.continuous
    fun_prop
  · filter_upwards [hL.eventually_ge_atTop 16] with k hk p hp
    rw [abs_mul, abs_mul]
    have b1 := hM _ _ (h k) hk p hp
    exact (mul_le_of_le_one_right (by positivity) (abs_md_le _ _ _)).trans ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans b1)
  · exact ((hl p hp).mul_const _).mul_const _

theorem mass_lim (hpar : (lam - dn) % 2 = 0) (h : ∀ k, Good m dn lam X (c k) (F k)) (hL : Tendsto (fun k => len (c k)) atTop atTop)
    (hm : ∀ k, ∫ p in strip, F k p ^ 2 = len (c k)) (hl : ∀ p ∈ R1, Tendsto (fun k => uu (c k) (F k) p) atTop (𝓝 (u p))) :
    1 ≤ ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..Real.pi, u (x, t) ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := uu_bound m dn lam X
  obtain ⟨C, hC0, c₀, hc₀, hC⟩ := Mass.mass_out (m := m) hpar X
  have h1 : Tendsto (fun k => ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..Real.pi, uu (c k) (F k) (x, t) ^ 2) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..Real.pi, u (x, t) ^ 2)) := by
    refine dbl (G := fun k p => uu (c k) (F k) p ^ 2) (G₀ := fun p => u p ^ 2) (fun k => (continuous_uu (c k) (h k).core.1.continuous).pow 2)
      (M := M ^ 2) ?_ fun p hp => (hl p hp).pow 2
    filter_upwards [hL.eventually_ge_atTop 16] with k hk p hp
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM _ _ (h k) hk p hp) 2
  have h2 := h1.add ((lim_mass C).comp hL)
  rw [add_zero] at h2
  refine ge_of_tendsto h2 ?_
  have h3 : ∀ᶠ k in atTop, Real.exp (-len (c k)) < c₀ ^ 2 :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp hL).eventually_lt_const (by positivity)
  filter_upwards [hL.eventually_ge_atTop 16, h3] with k hk hk3
  obtain ⟨a1, a2, a3⟩ := sqrt_facts hk
  rw [← sq_eq (h k).pos] at hk3
  have h4 := hC _ _ (h k) (lt_of_pow_lt_pow_left₀ 2 hc₀.le hk3) (√(len (c k))) (len (c k) - √(len (c k))) (by linarith) (by linarith) (by linarith)
  rw [hm k, ← uu_mass (c k) (h k).core.1.continuous hk] at h4
  have hd : 0 < len (c k) - 2 * √(len (c k)) := by linarith
  simp only [Function.comp]
  refine le_of_mul_le_mul_left ?_ hd
  rw [mul_add, mul_div_cancel₀ _ hd.ne']
  linarith

end FreeEnd.Lower.Rect

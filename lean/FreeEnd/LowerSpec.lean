/-
The lower bound of `form_limit`, part 18: in the limit on the long rectangle, the image bounds the values of the records.
-/
import FreeEnd.LowerRect

namespace FreeEnd.Lower.Spec

open FreeEnd.Lower.Rect MeasureTheory Set HalfStrip FreeEnd.RightMass FreeEnd.Upper FreeEnd.Lower.Calc FreeEnd.Lower.Pot FreeEnd.Lower.Energy FreeEnd.Lower.Local
  FreeEnd.Lower.Sum FreeEnd.Lower.Green FreeEnd.Lower.Bessel FreeEnd.Lower.Scale Filter Topology

variable {m dn : ℕ} {lam : ℤ} {X : ℝ} {c : ℕ → ℝ} {F : ℕ → ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ}

/-- The image tested with a record. -/
noncomputable def tst (m dn : ℕ) (lam : ℤ) (c : ℝ) (F : ℝ × ℝ → ℝ) (q : ℕ × ℕ) : ℝ :=
  ∫ p in Ioc (√(len c)) (len c - √(len c)) ×ˢ Ioo 0 Real.pi,
    stripL m (dn / 2) lam c F p * rpsi m dn lam (√(len c)) (len c - √(len c)) q p

/-- Both boundary terms vanish in the limit. -/
theorem tst_lim (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (h : ∀ k, Good m dn lam X (c k) (F k))
    (hL : Tendsto (fun k => len (c k)) atTop atTop) (hl : ∀ p ∈ R1, Tendsto (fun k => uu (c k) (F k) p) atTop (𝓝 (u p)))
    {q : ℕ × ℕ} (hq : IsRecord dn q) :
    Tendsto (fun k => tst m dn lam (c k) (F k) q) atTop (𝓝 (q.1 * ((Real.pi * kk m dn lam q) ^ 2 * coef m dn lam u q))) := by
  -- the left end
  have l1 : Tendsto (fun k => md' (leftFree m dn q.1) (kk m dn lam q) 0 * mom q.1 (fun t => F k (√(len (c k)), t))) atTop (𝓝 0) := by
    by_cases hf : leftFree m dn q.1
    · simp only [md'_zero hf, zero_mul]; exact tendsto_const_nhds
    · have h1 := Left.left_trace hmn hq.1 hq.2 hf h hL (b := fun k => √(len (c k))) (Real.tendsto_sqrt_atTop.comp hL)
        ((lim_left.comp hL).congr fun k => by simp only [Function.comp]; rw [sq_exp _ (h k).pos])
        (fun k => by
          have := (h k).len_pos
          nlinarith [Real.sq_sqrt (show 0 ≤ len (c k) by linarith), sq_nonneg (√(len (c k)) - 1)])
      simpa using h1.const_mul (md' (leftFree m dn q.1) (kk m dn lam q) 0)
  -- the right end
  have l2 : Tendsto (fun k => md' (leftFree m dn q.1) (kk m dn lam q) 1 * mom q.1 (fun t => F k (len (c k) - √(len (c k)), t))) atTop (𝓝 0) := by
    by_cases hf : rightFree lam q.1
    · simp only [md'_one hf, zero_mul]; exact tendsto_const_nhds
    · obtain ⟨C, hC0, hC⟩ := Trace.right_trace m hpar X hq.1 hq.2 hf
      have h1 : Tendsto (fun k => mom q.1 (fun t => F k (len (c k) - √(len (c k)), t))) atTop (𝓝 0) := by
        have h2 := (lim_right.comp hL).const_mul C
        rw [mul_zero] at h2
        refine squeeze_zero_norm' ?_ h2
        filter_upwards [hL.eventually_ge_atTop 16] with k hk
        obtain ⟨a1, a2, a3⟩ := sqrt_facts hk
        exact hC _ _ (h k) _ (by linarith) (by linarith)
      simpa using h1.const_mul (md' (leftFree m dn q.1) (kk m dn lam q) 1)
  obtain ⟨C, hC0, hC⟩ := green_mid m dn lam X hq.2 (leftFree m dn q.1) (kk m dn lam q)
  have l3 : Tendsto (fun k => tst m dn lam (c k) (F k) q - q.1 * (md' (leftFree m dn q.1) (kk m dn lam q) 1 *
      mom q.1 (fun t => F k (len (c k) - √(len (c k)), t)) - md' (leftFree m dn q.1) (kk m dn lam q) 0 * mom q.1 (fun t => F k (√(len (c k)), t)) +
        (Real.pi * kk m dn lam q) ^ 2 * coef m dn lam (uu (c k) (F k)) q)) atTop (𝓝 0) := by
    have h1 := lim_exp.comp hL
    have h0 := (h1.add h1).const_mul C
    rw [add_zero, mul_zero] at h0
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [hL.eventually_ge_atTop 16] with k hk
    obtain ⟨a1, a2, a3⟩ := sqrt_facts hk
    have h2 := hC _ _ (h k) (√(len (c k))) (len (c k) - √(len (c k))) (by linarith) (by linarith) (by linarith)
    rw [sq_exp _ (h k).pos, show len (c k) - √(len (c k)) - len (c k) = -√(len (c k)) by ring] at h2
    exact h2
  have l4 := l3.add (((l2.sub l1).add ((coef_lim h hL hl q).const_mul ((Real.pi * kk m dn lam q) ^ 2))).const_mul (q.1 : ℝ))
  rw [sub_zero, zero_add, zero_add] at l4
  exact l4.congr fun k => by ring

theorem tst_bessel (h : Good m dn lam X (c 0) (F 0)) (hy : 16 ≤ len (c 0)) (Q : Finset (ℕ × ℕ)) (hQ : ∀ q ∈ Q, IsRecord dn q)
    (hk : ∀ q ∈ Q, kk m dn lam q ≠ 0) : ∑ q ∈ Q, tst m dn lam (c 0) (F 0) q ^ 2 / ((Real.pi * kk m dn lam q) ^ 2 * (Real.pi / 4)) ≤ X ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨a1, a2, a3⟩ := sqrt_facts hy
  set b := √(len (c 0)) with hb
  set T := len (c 0) - b with hT
  have hbT : b < T := by linarith
  have hd : 0 < T - b := sub_pos.2 hbT
  have hsub : Ioc b T ×ˢ Ioo 0 Real.pi ⊆ strip := rt_sub (a := b) (b := T) (by linarith) le_rfl
  have := rt_fin b T Real.pi
  have g1 := stripL_memLp h.core m (dn / 2) lam (c 0)
  have g2 := g1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1 := bessel (μ := volume.restrict (rt b T Real.pi)) Q g2 (ψ := rpsi m dn lam b T)
    (fun q _ => MemLp.of_bound (continuous_psi _ _ _ _ _).aestronglyMeasurable |Real.pi * kk m dn lam q| (.of_forall fun p => abs_psi_le _ _ _ _ _ p))
    (fun q hq q' hq' hne => orth_rpsi (hQ q hq) (hQ q' hq') hne hbT)
    (N := fun q => (T - b) * ((Real.pi * kk m dn lam q) ^ 2 * (Real.pi / 4)))
    (fun q hq => by have := hk q hq; positivity) (fun q hq => norm_rpsi (hQ q hq) (hk q hq) hbT)
  have h2 : ∫ p in rt b T Real.pi, stripL m (dn / 2) lam (c 0) (F 0) p ^ 2 ≤ X ^ 2 / len (c 0) :=
    (setIntegral_mono_set g1.integrable_sq (.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE).trans h.img
  have h3 := h1.trans h2
  rw [le_div_iff₀ (by linarith)] at h3
  have e : ∑ q ∈ Q, tst m dn lam (c 0) (F 0) q ^ 2 / ((Real.pi * kk m dn lam q) ^ 2 * (Real.pi / 4)) =
      (T - b) * ∑ q ∈ Q, tst m dn lam (c 0) (F 0) q ^ 2 / ((T - b) * ((Real.pi * kk m dn lam q) ^ 2 * (Real.pi / 4))) := by
    have e0 : ∀ a N : ℝ, a / N = (T - b) * (a / ((T - b) * N)) := fun a N => by rw [← mul_div_assoc, mul_div_mul_left _ _ hd.ne']
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => e0 _ _
  rw [e]
  have h4 : 0 ≤ ∑ q ∈ Q, tst m dn lam (c 0) (F 0) q ^ 2 / ((T - b) * ((Real.pi * kk m dn lam q) ^ 2 * (Real.pi / 4))) :=
    Finset.sum_nonneg fun q _ => by positivity
  refine le_trans ?_ h3
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) h4

/-- **The image in the limit.** -/
theorem spec (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (h : ∀ k, Good m dn lam X (c k) (F k))
    (hL : Tendsto (fun k => len (c k)) atTop atTop) (hl : ∀ p ∈ R1, Tendsto (fun k => uu (c k) (F k) p) atTop (𝓝 (u p)))
    (Q : Finset (ℕ × ℕ)) (hQ : ∀ q ∈ Q, IsRecord dn q) :
    ∑ q ∈ Q, recordValue m dn lam q ^ 2 * (wt m dn lam q * coef m dn lam u q ^ 2) ≤ X ^ 2 := by
  classical
  have hpi := Real.pi_pos
  have h1 : ∑ q ∈ Q, recordValue m dn lam q ^ 2 * (wt m dn lam q * coef m dn lam u q ^ 2) =
      ∑ q ∈ Q.filter (fun q => kk m dn lam q ≠ 0), (q.1 * ((Real.pi * kk m dn lam q) ^ 2 * coef m dn lam u q)) ^ 2 /
        ((Real.pi * kk m dn lam q) ^ 2 * (Real.pi / 4)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e : recordValue m dn lam q = Real.pi * q.1 * kk m dn lam q := rfl
    rw [e]
    by_cases hk : kk m dn lam q = 0
    · simp [hk]
    · rw [ite_eq_left hk, wt, ite_eq_right hk]
      field_simp
      ring
  rw [h1]
  refine le_of_tendsto (tendsto_finsetSum _ fun q hq => ((tst_lim hpar hmn h hL hl (hQ q (Finset.mem_filter.1 hq).1)).pow 2).div_const _) ?_
  filter_upwards [hL.eventually_ge_atTop 16] with k hk
  exact tst_bessel (c := fun _ => c k) (F := fun _ => F k) (h k) hk _ (fun q hq => hQ q (Finset.mem_filter.1 hq).1) fun q hq => (Finset.mem_filter.1 hq).2

end FreeEnd.Lower.Spec

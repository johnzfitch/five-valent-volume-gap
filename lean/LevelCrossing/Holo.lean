/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 4: `g1` and `g2` are holomorphic along every holomorphic curve of parameters.
-/
import LevelCrossing.Encl

namespace LevelCrossing.Loc

open PhaseRule.Connection Complex Ser Filter Topology

/-- A power series with holomorphic coefficients. -/
theorem psum_holo {c : ℕ → ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S) (hd : ∀ n, DifferentiableOn ℂ (c n) S) {K q : ℝ} (hq : 0 ≤ q) (hb : ∀ n, ∀ s ∈ S, ‖c n s‖ ≤ K * q ^ n)
    {u : ℂ} (hu : q * ‖u‖ < 1) : DifferentiableOn ℂ (fun s => psum (fun n => c n s) u) S ∧ DifferentiableOn ℂ (fun s => psum (dco fun n => c n s) u) S := by
  have h0 : 0 ≤ q * ‖u‖ := by positivity
  constructor
  · refine differentiableOn_tsum_of_summable_norm (u := fun n => K * (q * ‖u‖) ^ n) ((summable_geometric_of_lt_one h0 hu).mul_left K)
      (fun n => (hd n).mul_const _) hS fun n s hs => ?_
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hb n s hs) (by positivity)
  · have hsum : Summable fun n : ℕ => K * q * ((n : ℝ) * (q * ‖u‖) ^ n + (q * ‖u‖) ^ n) := by
      refine Summable.mul_left _ (Summable.add ?_ (summable_geometric_of_lt_one h0 hu))
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := q * ‖u‖) (by rwa [Real.norm_of_nonneg h0])
    refine differentiableOn_tsum_of_summable_norm hsum (fun n => ((hd (n + 1)).const_mul _).mul_const _) hS fun n s hs => ?_
    simp only [dco]
    rw [norm_mul, norm_pow, norm_mul, show ‖(n + 1 : ℂ)‖ = n + 1 by exact_mod_cast Complex.norm_natCast (n + 1)]
    calc _ ≤ (n + 1) * (K * q ^ (n + 1)) * ‖u‖ ^ n := by have := hb (n + 1) s hs; gcongr
      _ = _ := by rw [mul_pow]; ring

section
variable {S : Set ℂ} (hS : IsOpen S) {a D H : ℂ → ℂ} (da : DifferentiableOn ℂ a S) (dD : DifferentiableOn ℂ D S) (dH : DifferentiableOn ℂ H S)
include da dD dH

theorem d_us (n : ℕ) : DifferentiableOn ℂ (fun s => us (a s) (D s) (H s) n) S := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    exact (((((da.sub_const _).mul ih.fst).add (dD.mul ih.snd.fst)).add (dH.mul ih.snd.snd)).div_const _).prodMk (ih.fst.prodMk ih.snd.fst)

theorem d_vs (n : ℕ) : DifferentiableOn ℂ (fun s => vs (a s) (D s) (H s) n) S := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    have h1 := (d_us da dD dH (n + 1)).fst
    have h0 := (d_us da dD dH n).fst
    exact ((((((da.sub_const _).mul ih.fst).add (dD.mul ih.snd.fst)).add (dH.mul ih.snd.snd)).add
      (da.mul ((h1.const_mul _).add (h0.const_mul _)))).div_const _).prodMk (ih.fst.prodMk ih.snd.fst)

theorem d_ws (e : ℂ) (n : ℕ) : DifferentiableOn ℂ (fun s => ws e (a s) (D s) (H s) n) S := by
  induction n with
  | zero => exact differentiableOn_const _
  | succ n ih =>
    exact ((((((da.const_sub _).add dD).sub dH).mul ih.fst).sub ((dD.sub (dH.const_mul _)).mul ih.snd.fst)).sub (dH.mul ih.snd.snd)
      |>.div_const _).prodMk (ih.fst.prodMk ih.snd.fst)

variable (ha : ∀ s ∈ S, ‖a s‖ ≤ 1) (hD : ∀ s ∈ S, ‖D s‖ ≤ 1) (hH : ∀ s ∈ S, ‖H s‖ ≤ 1)
include ha hD hH hS

theorem d_uc {u : ℂ} (hu : ‖u‖ = 1 / 2) : DifferentiableOn ℂ (fun s => psum (uc (a s) (D s) (H s)) u) S ∧ DifferentiableOn ℂ (fun s => psum (dco (uc (a s) (D s) (H s))) u) S :=
  psum_holo (c := fun n s => uc (a s) (D s) (H s) n) hS (fun n => (d_us da dD dH n).fst) (by norm_num) (fun n s hs => (uv_bound (ha s hs) (hD s hs) (hH s hs) n).1) (by rw [hu]; norm_num)
theorem d_vc {u : ℂ} (hu : ‖u‖ = 1 / 2) : DifferentiableOn ℂ (fun s => psum (vc (a s) (D s) (H s)) u) S ∧ DifferentiableOn ℂ (fun s => psum (dco (vc (a s) (D s) (H s))) u) S :=
  psum_holo (c := fun n s => vc (a s) (D s) (H s) n) hS (fun n => (d_vs da dD dH n).fst) (by norm_num) (fun n s hs => (uv_bound (ha s hs) (hD s hs) (hH s hs) n).2) (by rw [hu]; norm_num)
theorem d_wc {e : ℂ} (he : e = 0 ∨ e = 1) {u : ℂ} (hu : ‖u‖ = 1 / 2) :
    DifferentiableOn ℂ (fun s => psum (wc e (a s) (D s) (H s)) u) S ∧ DifferentiableOn ℂ (fun s => psum (dco (wc e (a s) (D s) (H s))) u) S :=
  psum_holo (c := fun n s => wc e (a s) (D s) (H s) n) hS (fun n => (d_ws da dD dH e n).fst) (by norm_num) (fun n s hs => wc_bound he (ha s hs) (hD s hs) (hH s hs) n) (by rw [hu]; norm_num)

/-- the four numerators at `z = -1` -/
theorem d_corner : DifferentiableOn ℂ (fun s => nA (a s) (D s) (H s)) S ∧ DifferentiableOn ℂ (fun s => nB (a s) (D s) (H s)) S ∧
    DifferentiableOn ℂ (fun s => nC (a s) (D s) (H s)) S ∧ DifferentiableOn ℂ (fun s => nF (a s) (D s) (H s)) S := by
  obtain ⟨u0, u1⟩ := d_uc hS da dD dH ha hD hH (u := -1 / 2) (by norm_num)
  obtain ⟨v0, v1⟩ := d_vc hS da dD dH ha hD hH (u := -1 / 2) (by norm_num)
  obtain ⟨e0, e1⟩ := d_wc hS da dD dH ha hD hH (Or.inl rfl) (u := 1 / 2) (by norm_num)
  obtain ⟨o0, o1⟩ := d_wc hS da dD dH ha hD hH (Or.inr rfl) (u := 1 / 2) (by norm_num)
  have x0 : DifferentiableOn ℂ (fun s => X0 (a s) (D s) (H s)) S := v0.const_add 2
  have x1 : DifferentiableOn ℂ (fun s => X1 (a s) (D s) (H s)) S := (v1.const_add 4).add ((da.const_mul 2).mul u0)
  have w1 : DifferentiableOn ℂ (fun s => wO1 (a s) (D s) (H s)) S := o0.add o1
  exact ⟨(u0.mul w1).sub (o0.mul u1), (e0.mul u1).sub (e1.mul u0), (x0.mul w1).sub (o0.mul x1), (e0.mul x1).sub (e1.mul x0)⟩

theorem d_init : DifferentiableOn ℂ (fun s => iU (a s) (D s) (H s)) S ∧ DifferentiableOn ℂ (fun s => iV (a s) (D s) (H s)) S := by
  obtain ⟨u0, u1⟩ := d_uc hS da dD dH ha hD hH (u := 1 / 2) (by norm_num)
  obtain ⟨v0, v1⟩ := d_vc hS da dD dH ha hD hH (u := 1 / 2) (by norm_num)
  exact ⟨u0.prodMk (u1.const_mul _), (v0.const_add _).prodMk (((v1.const_mul _).const_add _).sub (da.mul u0))⟩

end

theorem d_ts {S : Set ℂ} (t : ℂ) {q0 q1 q2 y0 y1 : ℂ → ℂ} (d0 : DifferentiableOn ℂ q0 S) (d1 : DifferentiableOn ℂ q1 S) (d2 : DifferentiableOn ℂ q2 S)
    (e0 : DifferentiableOn ℂ y0 S) (e1 : DifferentiableOn ℂ y1 S) (n : ℕ) : DifferentiableOn ℂ (fun s => ts t (q0 s) (q1 s) (q2 s) (y0 s) (y1 s) n) S := by
  induction n with
  | zero => exact e1.prodMk (e0.prodMk (differentiableOn_const _))
  | succ n ih =>
    exact ((((ih.fst.const_mul _).add ((d0.const_add _).mul ih.snd.fst)).add (d1.mul ih.snd.snd.fst)).add (d2.mul ih.snd.snd.snd) |>.neg.div_const _).prodMk
      (ih.fst.prodMk (ih.snd.fst.prodMk ih.snd.snd.fst))

/-- A Taylor step is holomorphic in the parameters. -/
theorem d_nxt {S : Set ℂ} (hS : IsOpen S) {a D H : ℂ → ℂ} (da : DifferentiableOn ℂ a S) (dD : DifferentiableOn ℂ D S) (dH : DifferentiableOn ℂ H S) {z : ℝ} (hz : 0 < z)
    {p : ℂ → ℂ × ℂ} (dp : DifferentiableOn ℂ p S) : DifferentiableOn ℂ (fun s => nxt (a s) (D s) (H s) z (p s)) S := by
  set q0 : ℂ → ℂ := fun s => (z / (1 + z) : ℝ) * (1 / 2 - a s - D s * z - H s * z ^ 2) with h0
  set q1 : ℂ → ℂ := fun s => -((z / (1 + z) : ℝ) * z * (D s + 2 * H s * z)) with h1
  set q2 : ℂ → ℂ := fun s => -((z / (1 + z) : ℝ) * z ^ 2 * H s) with h2
  have d0 : DifferentiableOn ℂ q0 S := (((da.const_sub _).sub (dD.mul_const _)).sub (dH.mul_const _)).const_mul _
  have d1 : DifferentiableOn ℂ q1 S := ((dD.add ((dH.const_mul _).mul_const _)).const_mul _).neg
  have d2 : DifferentiableOn ℂ q2 S := (dH.const_mul _).neg
  intro s₀ hs₀
  set f : ℂ → ℝ := fun s => ‖q0 s‖ + ‖q1 s‖ + ‖q2 s‖ + ‖(p s).1‖ + ‖(p s).2‖ with hf
  have cf : ContinuousOn f S := ((((d0.continuousOn.norm.add d1.continuousOn.norm).add d2.continuousOn.norm).add dp.fst.continuousOn.norm).add dp.snd.continuousOn.norm)
  set T := S ∩ f ⁻¹' Set.Iio (f s₀ + 1) with hT
  have hTo : IsOpen T := cf.isOpen_inter_preimage hS isOpen_Iio
  have hsT : s₀ ∈ T := ⟨hs₀, by simp⟩
  obtain ⟨K, hK⟩ := tc_bound (f s₀ + 1)
  have hTS : T ⊆ S := Set.inter_subset_left
  have key := psum_holo (c := fun n s => tq (a s) (D s) (H s) z (p s) n) (K := K) (q := 3) (u := 1 / 4) hTo
    (fun n => (d_ts _ (d0.mono hTS) (d1.mono hTS) (d2.mono hTS) (dp.fst.mono hTS) (dp.snd.mono hTS) n).snd.fst) (by norm_num) (fun n s hs => by
      have h3 : f s < f s₀ + 1 := hs.2
      simp only [hf] at h3
      have := norm_nonneg (q0 s); have := norm_nonneg (q1 s); have := norm_nonneg (q2 s); have := norm_nonneg (p s).1; have := norm_nonneg (p s).2
      exact hK _ (q0 s) (q1 s) (q2 s) _ _ (t_mem hz).1 (t_mem hz).2 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) n) (by norm_num)
  exact ((key.1.prodMk ((key.2.const_mul _).const_mul _) s₀ hsT).differentiableAt (hTo.mem_nhds hsT)).differentiableWithinAt

theorem d_ch {S : Set ℂ} (hS : IsOpen S) {a D H : ℂ → ℂ} (da : DifferentiableOn ℂ a S) (dD : DifferentiableOn ℂ D S) (dH : DifferentiableOn ℂ H S)
    {p : ℂ → ℂ × ℂ} (dp : DifferentiableOn ℂ p S) (n : ℕ) : DifferentiableOn ℂ (fun s => ch (a s) (D s) (H s) (p s) n) S := by
  induction n with
  | zero => exact dp
  | succ n ih => exact d_nxt hS da dD dH (zn_pos n) ih

/-- **Holomorphy.** -/
theorem holo {S : Set ℂ} (hS : IsOpen S) {E ρ : ℂ → ℂ} (dE : DifferentiableOn ℂ E S) (dρ : DifferentiableOn ℂ ρ S) (h : ∀ s ∈ S, Ok (E s) (ρ s)) :
    DifferentiableOn ℂ (fun s => g1 (E s) (ρ s)) S ∧ DifferentiableOn ℂ (fun s => g2 (E s) (ρ s)) S := by
  have da : DifferentiableOn ℂ (fun s => pA (E s) (ρ s)) S := dE.add ((((dρ.const_mul 6).add (dρ.pow 2)).sub_const 1).div_const 16)
  have dD : DifferentiableOn ℂ (fun s => pD (ρ s)) S := ((dρ.const_mul 3).div_const 4).add ((dρ.pow 2).div_const 4)
  have dH : DifferentiableOn ℂ (fun s => pH (ρ s)) S := (dρ.pow 2).div_const 4
  obtain ⟨cA, cB, cC, cF⟩ := d_corner hS da dD dH (fun s hs => (h s hs).ha) (fun s hs => (h s hs).hD) fun s hs => (h s hs).hH
  obtain ⟨dU, dV⟩ := d_init hS da dD dH (fun s hs => (h s hs).ha) (fun s hs => (h s hs).hD) fun s hs => (h s hs).hH
  have r0 := cC.div cA fun s hs => (h s hs).hA
  have r1 := cF.div cB fun s hs => (h s hs).hB
  refine ⟨(r1.sub r0).div da fun s hs => (h s hs).ha0, ?_⟩
  refine DifferentiableOn.div (DifferentiableOn.sub ?_ r0) da fun s hs => (h s hs).ha0
  -- the locally uniform limit
  have hn : ∀ n, DifferentiableOn ℂ (fun s => yV (pA (E s) (ρ s)) (pD (ρ s)) (pH (ρ s)) n / yU (pA (E s) (ρ s)) (pD (ρ s)) (pH (ρ s)) n) S := fun n =>
    (d_ch hS da dD dH dV n).fst.div (d_ch hS da dD dH dU n).fst fun s hs => ((h s hs).lim.2 n).1
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop) ?_ (Eventually.of_forall hn) hS
  set B : ℂ → ℝ := fun s => 6 * ‖w0 (pA (E s) (ρ s)) (pD (ρ s)) (pH (ρ s))‖ / ‖(iU (pA (E s) (ρ s)) (pD (ρ s)) (pH (ρ s))).1‖ ^ 2 with hB
  have cB : ContinuousOn B S := by
    refine ContinuousOn.div (ContinuousOn.mul continuousOn_const ((dU.fst.mul dV.snd).sub (dV.fst.mul dU.snd)).continuousOn.norm) (dU.fst.continuousOn.norm.pow 2) fun s hs => ?_
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (h s hs).hU)
  have hlim : ∀ C : ℝ, Tendsto (fun n : ℕ => C * Real.exp (-(2 * 0.15 * (xz (zn n) - xz (1 / 2))))) atTop (𝓝 0) := fun C => by
    have h1 : Tendsto (fun n : ℕ => 2 * 0.15 * (xz (zn n) - xz (1 / 2))) atTop atTop := (tendsto_atTop_add_const_right _ (-xz (1 / 2)) xz_top).const_mul_atTop (by norm_num)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε s₀ hs₀
  refine ⟨S ∩ B ⁻¹' Set.Iio (B s₀ + 1), mem_nhdsWithin_of_mem_nhds ((cB.isOpen_inter_preimage hS isOpen_Iio).mem_nhds ⟨hs₀, by simp⟩), ?_⟩
  filter_upwards [(hlim (B s₀ + 1)).eventually (gt_mem_nhds hε)] with n hn s hs
  rw [dist_comm, dist_eq_norm]
  refine (((h s hs.1).lim.2 n).2.2).trans_lt (lt_of_le_of_lt ?_ hn)
  exact mul_le_mul_of_nonneg_right (le_of_lt hs.2) (Real.exp_pos _).le

end LevelCrossing.Loc

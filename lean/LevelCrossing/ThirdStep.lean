/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: Bessel's inequality for the step of all coefficients from one line to another, and the lines on which
all relations hold.
-/
import LevelCrossing.ThirdEvo

namespace LevelCrossing.ThirdStep

open HalfStrip Set Filter Topology MeasureTheory ThirdPot ThirdBasis ThirdEvo

variable {L σ : ℝ} {F G : H}

/-- A sum of modes. -/
noncomputable def trig (l : Bool) (β : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range n, β j * ang l j t

theorem trig_cont (l : Bool) (β : ℕ → ℝ) (n : ℕ) : Continuous (trig l β n) :=
  continuous_finset_sum _ fun j _ => continuous_const.mul (ang_cont l j)

theorem trig_le (l : Bool) (β : ℕ → ℝ) (n : ℕ) (t : ℝ) : |trig l β n t| ≤ ∑ j ∈ Finset.range n, |β j| :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ang_le l j t))

theorem int_of_cont {f : ℝ → ℝ} (hf : Continuous f) : Integrable f nu :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

theorem int_mul {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (c : ℝ) : Integrable (fun t => c * (f t * g t)) nu :=
  int_of_cont (by fun_prop)

theorem trig_ang (l : Bool) (β : ℕ → ℝ) {n k : ℕ} (hk : k < n) : ∫ t, trig l β n t * ang l k t ∂nu = Real.pi / 2 * β k := by
  have e : ∀ t, trig l β n t * ang l k t = ∑ j ∈ Finset.range n, β j * (ang l j t * ang l k t) := fun t => by
    unfold trig; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finset_sum _ fun j _ => int_mul (ang_cont l j) (ang_cont l k) _]
  simp only [integral_const_mul, ang_orth]
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [if_neg hj, mul_zero]) (fun h => absurd (Finset.mem_range.2 hk) h), if_pos rfl]; ring

theorem trig_sq (l : Bool) (β : ℕ → ℝ) (n : ℕ) : ∫ t, trig l β n t ^ 2 ∂nu = Real.pi / 2 * ∑ j ∈ Finset.range n, β j ^ 2 := by
  have e : ∀ t, trig l β n t ^ 2 = ∑ j ∈ Finset.range n, β j * (trig l β n t * ang l j t) := fun t => by
    rw [_root_.sq]; nth_rewrite 2 [trig]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finset_sum _ fun j _ => int_mul (trig_cont l β n) (ang_cont l j) _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_const_mul, trig_ang l β (Finset.mem_range.1 hj)]; ring

/-- **Bessel's inequality for the step.** -/
theorem bessel_step {g : ℝ × ℝ → ℝ} {x y : ℝ} (hxy : x < y) (hg : MemLp g 2 (volume.restrict (Icc x y ×ˢ Ioo 0 Real.pi))) (l : Bool) (n : ℕ) :
    ∑ j ∈ Finset.range n, (∫ u in x..y, co l g j u) ^ 2 ≤ (y - x) * (Real.pi / 2) * ∫ p in Icc x y ×ˢ Ioo 0 Real.pi, g p ^ 2 := by
  haveI := finite_part x y
  set β : ℕ → ℝ := fun j => ∫ u in x..y, co l g j u with hβ
  set S := ∑ j ∈ Finset.range n, β j ^ 2 with hS
  have hpi := Real.pi_pos
  have hd : 0 < y - x := sub_pos.2 hxy
  have hP : MemLp (fun p : ℝ × ℝ => trig l β n p.2) 2 (volume.restrict (Icc x y ×ˢ Ioo 0 Real.pi)) :=
    MemLp.of_bound ((trig_cont l β n).comp continuous_snd).aestronglyMeasurable _ (.of_forall fun p => trig_le l β n p.2)
  have iP : IntegrableOn (fun p : ℝ × ℝ => trig l β n p.2 ^ 2) (Icc x y ×ˢ Ioo 0 Real.pi) := hP.integrable_sq
  have ig : IntegrableOn (fun p : ℝ × ℝ => g p ^ 2) (Icc x y ×ˢ Ioo 0 Real.pi) := hg.integrable_sq
  have igP : IntegrableOn (fun p : ℝ × ℝ => g p * trig l β n p.2) (Icc x y ×ˢ Ioo 0 Real.pi) := hg.integrable_mul hP
  have e1 : ∫ p in Icc x y ×ˢ Ioo 0 Real.pi, trig l β n p.2 ^ 2 = (y - x) * (Real.pi / 2) * S := by
    rw [ThirdRow.prod_int iP]
    simp only [trig_sq]
    rw [setIntegral_const]
    simp [hd.le]; ring
  have e2 : ∫ p in Icc x y ×ˢ Ioo 0 Real.pi, g p * trig l β n p.2 = S := by
    have e : ∀ p : ℝ × ℝ, g p * trig l β n p.2 = ∑ j ∈ Finset.range n, β j * (g p * ang l j p.2) := fun p => by
      unfold trig; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [integral_finset_sum _ fun j _ => (ang_mul_int hg l j).const_mul _, hS]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, ThirdRow.prod_int (ang_mul_int hg l j), _root_.sq]
    congr 1
    rw [hβ]
    simp only
    rw [intervalIntegral.integral_of_le hxy.le, ← integral_Icc_eq_integral_Ioc]
    rfl
  set q := (y - x) * (Real.pi / 2) with hq
  have hq0 : 0 < q := by positivity
  have h0 : 0 ≤ ∫ p in Icc x y ×ˢ Ioo 0 Real.pi, (g p - 1 / q * trig l β n p.2) ^ 2 := integral_nonneg fun p => sq_nonneg _
  have e3 : ∫ p in Icc x y ×ˢ Ioo 0 Real.pi, (g p - 1 / q * trig l β n p.2) ^ 2 =
      (∫ p in Icc x y ×ˢ Ioo 0 Real.pi, g p ^ 2) - 2 / q * S + (1 / q) ^ 2 * (q * S) := by
    rw [← e1, ← e2, ← integral_const_mul, ← integral_const_mul, ← integral_sub ig (igP.const_mul _),
      ← integral_add (ig.sub' (igP.const_mul _)) (iP.const_mul _)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only; ring
  rw [e3] at h0
  have e4 : (∫ p in Icc x y ×ˢ Ioo 0 Real.pi, g p ^ 2) - 2 / q * S + (1 / q) ^ 2 * (q * S) = (∫ p in Icc x y ×ˢ Ioo 0 Real.pi, g p ^ 2) - S / q := by
    field_simp; ring
  rw [e4, sub_nonneg, div_le_iff₀ hq0] at h0
  linarith

/-- The mass on a line. -/
noncomputable def mass (F G : ℝ × ℝ → ℝ) (s : ℝ) : ℝ := (∫ t, F (s, t) ^ 2 ∂nu) + ∫ t, G (s, t) ^ 2 ∂nu

theorem mass_nonneg (F G : ℝ × ℝ → ℝ) (s : ℝ) : 0 ≤ mass F G s :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

theorem sq_int (F : H) : IntegrableOn (fun p => F p ^ 2) (Ioi 0 ×ˢ Ioo 0 Real.pi) := (Lp.memLp F).integrable_sq

theorem mass_int (F G : H) : IntegrableOn (mass F G) (Ioi 0) := (ThirdRow.prod_left (sq_int F)).add (ThirdRow.prod_left (sq_int G))

theorem prod_sec {k : ℝ × ℝ → ℝ} {A B : Set ℝ} (h1 : IntegrableOn (fun p => k p ^ 2) (A ×ˢ B)) (h2 : AEStronglyMeasurable k (volume.restrict (A ×ˢ B))) :
    ∀ᵐ s ∂volume.restrict A, MemLp (fun t => k (s, t)) 2 (volume.restrict B) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h1
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
  filter_upwards [h1.prod_right_ae, h2.prodMk_left] with s a b
  exact (memLp_two_iff_integrable_sq b).2 a

/-- The sections are square integrable. -/
theorem section_memLp (F : H) : ∀ᵐ s, s ∈ Ioi (0 : ℝ) → MemLp (fun t => F (s, t)) 2 nu := by
  rw [← ae_restrict_iff' measurableSet_Ioi]
  exact prod_sec (sq_int F) (Lp.memLp F).aestronglyMeasurable

/-- The mass on a part of the strip. -/
theorem mass_part (F G : H) {x y : ℝ} (hx : 0 < x) :
    ∫ p in Icc x y ×ˢ Ioo 0 Real.pi, (F p ^ 2 + G p ^ 2) = ∫ s in Icc x y, mass F G s := by
  have h1 := (sq_int F).mono_set (part_sub (b := y) hx)
  have h2 := (sq_int G).mono_set (part_sub (b := y) hx)
  rw [integral_add h1 h2, ThirdRow.prod_int h1, ThirdRow.prod_int h2, ← integral_add (ThirdRow.prod_left h1) (ThirdRow.prod_left h2)]
  rfl

theorem src_mass (hL : 11.3525 ≤ L) {a b : ℝ} (ha : 0 < a) : ∃ K, 0 ≤ K ∧ ∀ F G : H, ∀ x y : ℝ, a ≤ x → y ≤ b →
    ∫ p in Icc x y ×ˢ Ioo 0 Real.pi, src L σ F G p ^ 2 ≤ K * ∫ s in Icc x y, mass F G s := by
  obtain ⟨M, hM, h⟩ := cut_bdd (b := b) hL ha
  refine ⟨σ ^ 2 + M ^ 2, by positivity, fun F G x y hx hy => ?_⟩
  have hx0 := ha.trans_le hx
  have hsub : (Icc x y ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ⊆ Icc a b ×ˢ Ioo 0 Real.pi := prod_mono (Icc_subset_Icc hx hy) subset_rfl
  rw [← mass_part F G hx0, ← integral_const_mul]
  refine setIntegral_mono_on (memLp_src hL σ F G hx0).integrable_sq
    ((((sq_int F).mono_set (part_sub hx0)).add ((sq_int G).mono_set (part_sub hx0))).const_mul _) (measurableSet_Icc.prod measurableSet_Ioo) fun p hp => ?_
  have h1 := h p (hsub hp)
  have h2 : cutV L p ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  unfold src
  nlinarith [sq_nonneg (σ * G p + cutV L p * F p), mul_le_mul_of_nonneg_right h2 (add_nonneg (sq_nonneg (F p)) (sq_nonneg (G p)))]

/-- The relations that hold on almost every line. -/
structure Good (L σ : ℝ) (F G : H) (z f : ℕ → ℝ) (s : ℝ) : Prop where
  pos : 0 < s
  mF : MemLp (fun t => F (s, t)) 2 nu
  mG : MemLp (fun t => G (s, t)) 2 nu
  ez : ∀ j, 2 * fr j * co true G j s = z j - ∫ u in (1 : ℝ)..s, co false (src L σ F G) j u
  ef : ∀ j, 2 * fr j * co false F j s = f j - ∫ u in (1 : ℝ)..s, -co true (src L σ G F) j u

theorem exists_good (hL : 11.3525 ≤ L) (h : CutPair L σ F G) : ∃ z f : ℕ → ℝ, ∀ᵐ s, s ∈ Ioi (0 : ℝ) → Good L σ F G z f s := by
  choose z hz using fun j => (evo hL h j).1
  choose f hf using fun j => (evo hL h j).2
  refine ⟨z, f, ?_⟩
  filter_upwards [section_memLp F, section_memLp G, ae_all_iff.2 hz, ae_all_iff.2 hf] with s a b c d hs
  exact ⟨hs, a hs, b hs, fun j => c j hs, fun j => d j hs⟩

/-- Parseval's equation for the mass. -/
theorem Good.sum {z f : ℕ → ℝ} {s : ℝ} (h : Good L σ F G z f s) :
    HasSum (fun j => co false F j s ^ 2 + co true G j s ^ 2) (Real.pi / 2 * mass F G s) := by
  have := (parseval false h.mF).add (parseval true h.mG)
  rw [← mul_add] at this
  exact this

/-- **The step of all coefficients.** -/
theorem step (hL : 11.3525 ≤ L) (F G : H) (z f : ℕ → ℝ) {a b : ℝ} (ha : 0 < a) : ∃ K, 0 ≤ K ∧ ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → Good L σ F G z f x →
    Good L σ F G z f y → ∀ n, ∑ j ∈ Finset.range n, ((fr j * (co false F j y - co false F j x)) ^ 2 + (fr j * (co true G j y - co true G j x)) ^ 2) ≤
      K * (y - x) * ∫ s in Icc x y, mass F G s := by
  obtain ⟨K, hK, hb⟩ := src_mass (σ := σ) (b := b) hL ha
  refine ⟨K, hK, fun x y hx hxy hy gx gy n => ?_⟩
  have hx0 := gx.pos
  have m1 := memLp_src (b := y) hL σ F G hx0
  have m2 := memLp_src (b := y) hL σ G F hx0
  have b1 := bessel_step hxy m1 false n
  have b2 := bessel_step hxy m2 true n
  have c1 := hb F G x y hx hy
  have c2 := hb G F x y hx hy
  have e0 : ∀ s, mass G F s = mass F G s := fun s => add_comm _ _
  simp only [e0] at c2
  set W := ∫ s in Icc x y, mass F G s
  have hW : 0 ≤ W := integral_nonneg fun s => mass_nonneg F G s
  have i1 : ∀ l (g : ℝ × ℝ → ℝ), (∀ a b : ℝ, 0 < a → MemLp g 2 (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi))) → ∀ j,
      (∫ u in (1 : ℝ)..y, co l g j u) - ∫ u in (1 : ℝ)..x, co l g j u = ∫ u in x..y, co l g j u := fun l g hg j =>
    intervalIntegral.integral_interval_sub_left (ThirdOne.int_on (loc hg l j) one_pos gy.pos) (ThirdOne.int_on (loc hg l j) one_pos gx.pos)
  have e1 : ∀ j, (fr j * (co true G j y - co true G j x)) ^ 2 = 1 / 4 * (∫ u in x..y, co false (src L σ F G) j u) ^ 2 := fun j => by
    rw [← i1 false _ (fun a b ha => memLp_src hL σ F G ha) j]
    have h1 := gx.ez j
    have h2 := gy.ez j
    have : fr j * (co true G j y - co true G j x) = -(1 / 2) * ((∫ u in (1 : ℝ)..y, co false (src L σ F G) j u) - ∫ u in (1 : ℝ)..x, co false (src L σ F G) j u) := by
      linarith
    rw [this]; ring
  have e2 : ∀ j, (fr j * (co false F j y - co false F j x)) ^ 2 = 1 / 4 * (∫ u in x..y, co true (src L σ G F) j u) ^ 2 := fun j => by
    rw [← i1 true _ (fun a b ha => memLp_src hL σ G F ha) j]
    have h1 := gx.ef j
    have h2 := gy.ef j
    rw [intervalIntegral.integral_neg] at h1 h2
    have : fr j * (co false F j y - co false F j x) = 1 / 2 * ((∫ u in (1 : ℝ)..y, co true (src L σ G F) j u) - ∫ u in (1 : ℝ)..x, co true (src L σ G F) j u) := by
      linarith
    rw [this]; ring
  simp only [e1, e2]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hq : 0 ≤ (y - x) * (Real.pi / 2) := mul_nonneg (sub_pos.2 hxy).le (by positivity)
  have d1 := mul_le_mul_of_nonneg_left c1 hq
  have d2 := mul_le_mul_of_nonneg_left c2 hq
  have d3 : (y - x) * (Real.pi / 2) * (K * W) ≤ (y - x) * 2 * (K * W) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [Real.pi_lt_four]) (sub_pos.2 hxy).le) (mul_nonneg hK hW)
  nlinarith

end LevelCrossing.ThirdStep

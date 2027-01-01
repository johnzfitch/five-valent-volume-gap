/-
The left end, part 3: the slices of `F_t` near a corner with two zero traces, and the reflection `t ↦ π - t`, which exchanges `m` and `n`.
-/
import FreeEnd.LeftEndCore

namespace FreeEnd.LeftEnd

open MeasureTheory Set HalfStrip HalfStrip.Corner
open scoped ENNReal ContDiff

/-- The bounds that the estimates near `s = 0` assume: `|F| ≤ M` and `‖H F‖ ≤ N` for `s ≤ 2`. -/
structure Bd (m n : ℝ) (closed : Prop) (F : ℝ × ℝ → ℝ) (M N : ℝ) : Prop where
  core : IsCore closed F
  hM : 0 ≤ M
  hN : 0 ≤ N
  sup : ∀ p ∈ Icc 0 2 ×ˢ Icc 0 Real.pi, |F p| ≤ M
  sq : ∫ p in Icc 0 2 ×ˢ Icc 0 Real.pi, stripL m n 0 0 F p ^ 2 ≤ N ^ 2

theorem Bd.intG {m n : ℝ} {closed : Prop} {F : ℝ × ℝ → ℝ} {M N : ℝ} (h : Bd m n closed F M N) :
    IntegrableOn (fun p => stripL m n 0 0 F p ^ 2) (Icc 0 2 ×ˢ Icc 0 Real.pi) :=
  integrableOn_strip ((stripL_cont h.core m n 0 0).pow 2) (subset_refl _)

theorem Bd.dprim {m n : ℝ} {closed : Prop} {F : ℝ × ℝ → ℝ} {M N : ℝ} (h : Bd m n closed F M N) {p : ℝ × ℝ} (h1 : 0 ≤ p.1) (h2 : p.2 ∈ Icc 0 Real.pi) :
    dprim (mx F) p = F p := dprim_mx h.core.1 h.core.2.2.2.1 h.core.2.2.2.2.1 h1 h2

theorem box_one_sub : box 1 1 ⊆ Icc 0 2 ×ˢ Icc 0 Real.pi :=
  prod_mono (fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩) fun x hx => ⟨hx.1.le, by linarith [hx.2, Real.pi_gt_three]⟩

/-- Both slices at a corner with two zero traces. -/
theorem first_corner (m : ℕ) (n : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (closed : Prop) (F : ℝ × ℝ → ℝ) (M N : ℝ), Bd m n closed F M N →
    (∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..1, ft F (s, t) ^ 2 ≤ C * (N + M) ^ 2) ∧
      ∫ s in (0 : ℝ)..1, (∫ b in (0 : ℝ)..1, mx F (s, b)) ^ 2 ≤ C * (N + M) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := corner_slice m
  obtain ⟨D, hD0, hD⟩ := potential_bound m n 0 0
  refine ⟨C * (1 + 2 * D) ^ 2, by positivity, fun closed F M N h => ?_⟩
  have hpi := Real.pi_gt_three
  have hc : Continuous (mx F) := (mx_smooth h.core.1).continuous
  have hd : ∀ p ∈ box 1 1, dprim (mx F) p = F p := fun p hp => h.dprim hp.1.1.le (box_one_sub hp).2
  have hs : ∀ p ∈ box 1 1, |dprim (mx F) p| ≤ M := fun p hp => by rw [hd p hp]; exact h.sup p (box_one_sub hp)
  have hi : IntegrableOn (mx F) (box 1 1) := (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  set g : ℝ × ℝ → ℝ := fun p => mx F p - (4 * (m : ℝ) ^ 2 - 1) * (cw p * dprim (mx F) p) with hg
  have gm : AEStronglyMeasurable g (volume.restrict (box 1 1)) :=
    hc.aestronglyMeasurable.sub ((measurable_cw.aestronglyMeasurable.mul (aestronglyMeasurable_dprim hi)).const_mul _)
  have hb : ∀ p ∈ box 1 1, g p ^ 2 ≤ stripL m n 0 0 F p ^ 2 + 2 * (D * M) ^ 2 := fun p hp => by
    have e : g p = stripL m n 0 0 F p / 2 - (potential m n 0 0 p / 2 + (4 * (m : ℝ) ^ 2 - 1) * cw p) * F p := by
      rw [hg]; simp only; rw [hd p hp, stripL_eq]; ring
    have h1 : |(potential m n 0 0 p / 2 + (4 * (m : ℝ) ^ 2 - 1) * cw p) * F p| ≤ D * M := by
      rw [abs_mul]; exact mul_le_mul (hD p hp) (h.sup p (box_one_sub hp)) (abs_nonneg _) hD0
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    rw [e]
    nlinarith [sq_nonneg (stripL m n 0 0 F p / 2 + (potential m n 0 0 p / 2 + (4 * (m : ℝ) ^ 2 - 1) * cw p) * F p), sq_nonneg (stripL m n 0 0 F p)]
  have i1 := h.intG.mono_set box_one_sub
  have i2 : IntegrableOn (fun _ : ℝ × ℝ => 2 * (D * M) ^ 2) (box 1 1) := integrableOn_const (volume_box_lt_top 1 1).ne
  have gi : IntegrableOn (fun p => g p ^ 2) (box 1 1) := (i1.add i2).mono' (gm.pow 2) ((ae_restrict_mem (measurableSet_box 1 1)).mono fun p hp => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hb p hp)
  have hv : volume.real (box 1 1) = 1 := by
    rw [measureReal_def, box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; simp
  have hN : 0 ≤ N + 2 * (D * M) := by have := h.hN; have := h.hM; positivity
  have hle : ∫ p in box 1 1, g p ^ 2 ≤ (N + 2 * (D * M)) ^ 2 := by
    calc _ ≤ ∫ p in box 1 1, (stripL m n 0 0 F p ^ 2 + 2 * (D * M) ^ 2) := setIntegral_mono_on gi (i1.add i2) (measurableSet_box 1 1) hb
      _ = (∫ p in box 1 1, stripL m n 0 0 F p ^ 2) + 2 * (D * M) ^ 2 := by rw [integral_add i1 i2, setIntegral_const, hv, one_smul]
      _ ≤ N ^ 2 + 2 * (D * M) ^ 2 :=
          add_le_add ((setIntegral_mono_set h.intG (.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall box_one_sub)).trans h.sq) le_rfl
      _ ≤ _ := by have := h.hN; have := h.hM; have : 0 ≤ D * M := by positivity
                  nlinarith
  have hfin : C * (N + 2 * (D * M) + M) ^ 2 ≤ C * (1 + 2 * D) ^ 2 * (N + M) ^ 2 := by
    rw [mul_assoc, ← mul_pow]
    have := h.hN; have := h.hM
    have h1 : 0 ≤ D * N := by positivity
    gcongr
    nlinarith
  refine ⟨fun s hs' => ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) ((hC (mx F) hc M _ h.hM hN hs gi hle s hs').trans hfin)
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    rw [ft_eq h.core.1 h.core.2.2.2.1 ⟨ht.1, by linarith [ht.2]⟩]
  · have hsw := mp_swap_box 1 1
    have e : ∀ p, mx F p.swap - (4 * (m : ℝ) ^ 2 - 1) * (cw p * dprim (fun q => mx F q.swap) p) = g p.swap := fun p => by
      have h1 := dprim_swap (mx F) p.swap
      rw [Prod.swap_swap] at h1
      rw [h1, hg]
      simp only [cw, Prod.fst_swap, Prod.snd_swap]
      ring
    have := hC (fun p => mx F p.swap) (hc.comp continuous_swap) M _ h.hM hN (fun p hp => by
        have h1 := dprim_swap (mx F) p.swap
        rw [Prod.swap_swap] at h1
        rw [h1]; exact hs p.swap ⟨hp.2, hp.1⟩)
      (by simp_rw [e]; exact integrableOn_swap (h := fun p => g p ^ 2) gi)
      (by simp_rw [e]; exact (hsw.integral_comp MeasurableEquiv.prodComm.measurableEmbedding fun p => g p ^ 2).trans_le hle) 1 ⟨zero_le_one, le_rfl⟩
    exact this.trans hfin

/-! ### The reflection -/

/-- The reflection `t ↦ π - t`. -/
noncomputable def flip (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := F (p.1, Real.pi - p.2)

theorem ft_flip (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ft (flip F) p = -ft F (p.1, Real.pi - p.2) := deriv_comp_const_sub (f := fun x => F (p.1, x)) _ _

theorem mx_flip (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : mx (flip F) p = -mx F (p.1, Real.pi - p.2) := by
  have e : mx (flip F) p = deriv (fun s => ft (flip F) (s, p.2)) p.1 := rfl
  rw [e]
  simp_rw [ft_flip]
  exact deriv.neg

theorem potential_flip (m n : ℝ) (p : ℝ × ℝ) : potential n m 0 0 p = -potential m n 0 0 (p.1, Real.pi - p.2) := by
  simp only [potential, Real.sin_pi_sub, Real.cos_pi_sub, sub_neg_eq_add, ← sub_eq_add_neg]; ring

theorem stripL_flip (m n : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : stripL n m 0 0 (flip F) p = -stripL m n 0 0 F (p.1, Real.pi - p.2) := by
  rw [stripL_eq, stripL_eq, mx_flip, potential_flip, flip]; ring

theorem Bd.flip {m n : ℝ} {closed : Prop} (hcl : closed) {F : ℝ × ℝ → ℝ} {M N : ℝ} (h : Bd m n closed F M N) : Bd n m closed (flip F) M N := by
  obtain ⟨⟨h1, ⟨s₀, h2⟩, ⟨r, hr, h3⟩, h4, h5, h6⟩, hM, hN, h7, h8⟩ := h
  have hmem : ∀ p : ℝ × ℝ, p ∈ closedStrip → (p.1, Real.pi - p.2) ∈ closedStrip := fun p hp => ⟨hp.1, sub_nonneg.2 hp.2.2, sub_le_self _ hp.2.1⟩
  have hdist : ∀ (p : ℝ × ℝ) (y : ℝ), dist (p.1, Real.pi - p.2) (0, Real.pi - y) = dist p (0, y) := fun p y => by
    simp only [Prod.dist_eq, Real.dist_eq]
    congr 1
    rw [← abs_neg]; ring_nf
  refine ⟨⟨?_, ⟨s₀, fun p hp hs => h2 _ (hmem p hp) hs⟩, ⟨r, hr, fun p hp hd => h3 _ (hmem p hp) ?_⟩, fun t ht => h4 _ (hmem (0, t) ⟨mem_Ici.2 le_rfl, ht⟩).2,
    fun s hs => ?_, fun _ s hs => ?_⟩, hM, hN, fun p hp => h7 _ ⟨hp.1, (hmem p ⟨hp.1.1, hp.2⟩).2⟩, ?_⟩
  · exact h1.comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, Real.pi - p.2))
  · rcases hd with hd | hd
    · right; have := hdist p 0; rw [sub_zero] at this; rwa [this]
    · left; have := hdist p Real.pi; rw [sub_self] at this; rwa [this]
  · simpa [LeftEnd.flip] using h6 hcl s hs
  · simpa [LeftEnd.flip] using h5 s hs
  · refine le_trans (le_of_eq ?_) h8
    simp_rw [stripL_flip, neg_sq]
    have e : MeasurePreserving (fun p : ℝ × ℝ => (p.1, Real.pi - p.2)) := (MeasurePreserving.id volume).prod (Measure.measurePreserving_sub_left volume Real.pi)
    have e1 : MeasurableEmbedding fun p : ℝ × ℝ => (p.1, Real.pi - p.2) :=
      MeasurableEmbedding.id.prodMap (MeasurableEquiv.subLeft Real.pi).measurableEmbedding
    have := e.setIntegral_preimage_emb e1 (fun p => stripL m n 0 0 F p ^ 2) (Icc 0 2 ×ˢ Icc 0 Real.pi)
    rw [← this]
    congr 2
    ext p
    simp only [mem_prod, mem_Icc, mem_preimage]
    constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, by linarith, by linarith⟩

/-- The slices at the second corner, closed walls. -/
theorem second_corner (m : ℝ) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (closed : Prop) (F : ℝ × ℝ → ℝ) (M N : ℝ), closed → Bd m n closed F M N →
    ∀ s ∈ Icc (0 : ℝ) 1, ∫ t in (Real.pi - 1)..Real.pi, ft F (s, t) ^ 2 ≤ C * (N + M) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := first_corner n m
  refine ⟨C, hC0, fun closed F M N hcl h s hs => le_trans (le_of_eq ?_) ((hC closed _ M N (h.flip hcl)).1 s hs)⟩
  simp_rw [ft_flip, neg_sq]
  rw [intervalIntegral.integral_comp_sub_left (fun t => ft F (s, t) ^ 2), sub_zero]

end FreeEnd.LeftEnd

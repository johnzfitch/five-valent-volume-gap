/-
"Square-root growth on the half-step family", Section 3: the samples of a trial function on the grid, the two norms
as integrals over the half-strip, and the pointwise limits of the two densities.
-/
import SquareRootGrowth.TrialLimits

namespace SquareRootGrowth.Trial

open Filter Topology UniformGap MeasureTheory

/-- The samples. -/
noncomputable def trialArr (F : ℝ × ℝ → ℝ) (K i l : ℕ) : ℝ := if l ≤ K then F (ms K i, mt K l) else 0

lemma trialArr_eq (F : ℝ × ℝ → ℝ) {K l : ℕ} (h : l ≤ K) (i : ℕ) : trialArr F K i l = F (ms K i, mt K l) :=
  ite_eq_left h

/-- The density of `4 ‖D⁻¹ v‖²`. -/
noncomputable def massD (F : ℝ × ℝ → ℝ) (K : ℕ) (p : ℝ × ℝ) : ℝ :=
  trialArr F K (ix K p.1 + 1) (iy K p.2 + 1) ^ 2 / (Dn K (ix K p.1 + 1) (iy K p.2 + 1) / (K : ℝ) ^ 2) *
    (Real.sinh p.1 * Real.sin p.2)
/-- The density of `4 ‖D Z v / a‖²`. -/
noncomputable def forceD (F : ℝ × ℝ → ℝ) (K a : ℕ) (p : ℝ × ℝ) : ℝ :=
  Dc K (ix K p.1) (iy K p.2) / (K : ℝ) ^ 2 *
    ((K : ℝ) ^ 2 / a * cellZ K a (trialArr F K) (ix K p.1) (iy K p.2)) ^ 2 * (Real.sinh p.1 * Real.sin p.2)

section
variable {F : ℝ × ℝ → ℝ} {s₀ : ℝ} (hsupp : ∀ s t, s₀ ≤ s → 0 ≤ t → t ≤ Real.pi → F (s, t) = 0)
  (hz1 : ∀ t, 0 ≤ t → t ≤ Real.pi → F (0, t) = 0) (hz2 : ∀ s, 0 ≤ s → F (s, 0) = 0)

include hsupp in
lemma trialArr_far {K i : ℕ} (hK : 1 ≤ K) (h : K * Real.cosh s₀ ≤ i) (l : ℕ) : trialArr F K i l = 0 := by
  unfold trialArr
  split_ifs with hl
  · refine hsupp _ _ ?_ (mt_mem K l).1 (mt_mem K l).2
    have h1 : (0 : ℝ) < K := by exact_mod_cast hK
    have h2 : Real.cosh s₀ ≤ i / K := by rw [le_div_iff₀ h1]; linarith
    have h3 : Real.cosh s₀ ≤ Real.cosh (ms K i) := by
      rw [cosh_ms, mul_div_assoc]
      have : (0 : ℝ) ≤ i / K := by positivity
      linarith
    rw [Real.cosh_le_cosh, abs_of_nonneg (ms_nonneg K i)] at h3
    exact (le_abs_self _).trans h3
  · rfl

include hz1 in
lemma trialArr_zero_left (K l : ℕ) : trialArr F K 0 l = 0 := by
  unfold trialArr; rw [ms_zero, hz1 _ (mt_mem K l).1 (mt_mem K l).2, ite_self]

include hz2 in
lemma trialArr_zero_right (K i : ℕ) : trialArr F K i 0 = 0 := by
  unfold trialArr; rw [mt_zero, hz2 _ (ms_nonneg K i), ite_self]

/-- A cut for the radial index. -/
noncomputable def trialCut (s₀ : ℝ) (K : ℕ) : ℕ := ⌈K * Real.cosh s₀⌉₊

lemma trialCut_le {K i : ℕ} (h : trialCut s₀ K ≤ i) : K * Real.cosh s₀ ≤ i := Nat.ceil_le.1 h

include hsupp hz1 hz2 in
lemma trialArr_onNodes {K a : ℕ} (hK : 1 ≤ K) (ha : trialCut s₀ K + K + 2 ≤ a) :
    OnNodes K a (trialArr F K) := by
  intro i l h
  rw [mem_nodes] at h
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact trialArr_zero_left hz1 K l
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact trialArr_zero_right hz2 K i
  by_cases hlK : l ≤ K
  · refine trialArr_far hsupp hK (trialCut_le ?_) l
    by_contra hc
    omega
  · exact ite_eq_right hlK

include hsupp in
lemma mass_integral {K a : ℕ} (hK : 1 ≤ K) (ha : trialCut s₀ K + K + 2 ≤ a) :
    4 * massN K a (trialArr F K) = ∫ p in strip, massD F K p := by
  classical
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : massN K a (trialArr F K) = ∑ i ∈ Finset.range (trialCut s₀ K), ∑ l ∈ Finset.range K,
      trialArr F K (i + 1) (l + 1) ^ 2 / Dn K (i + 1) (l + 1) := by
    rw [← Finset.sum_product']
    unfold massN
    symm
    refine Finset.sum_of_injOn (fun p => (p.1 + 1, p.2 + 1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, l⟩ _ ⟨i', l'⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢; omega
    · rintro ⟨i, l⟩ hp
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp
      refine Finset.mem_coe.2 (mem_nodes.2 ?_)
      omega
    · rintro ⟨i, l⟩ hp hn
      have hp' := mem_nodes.1 hp
      rw [trialArr_far hsupp hK (trialCut_le ?_)]
      · simp
      by_contra hc
      refine hn ⟨(i - 1, l - 1), ?_, ?_⟩
      · simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]; omega
      · simp only [Prod.mk.injEq]; omega
    · intro p _; rfl
  rw [h1, sum_eq_integral hK _ _ fun i l hi _ => ?_, ← integral_const_mul]
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [massD]
    field_simp
  · rw [trialArr_far hsupp hK ((trialCut_le hi).trans (by push_cast; linarith))]; simp

include hsupp in
lemma cellZ_far {K a i : ℕ} (hK : 1 ≤ K) (h : trialCut s₀ K ≤ i) (l : ℕ) : cellZ K a (trialArr F K) i l = 0 := by
  have h1 := trialCut_le h
  have h2 : K * Real.cosh s₀ ≤ (i + 1 : ℕ) := h1.trans (by push_cast; linarith)
  unfold cellZ
  rw [trialArr_far hsupp hK h1, trialArr_far hsupp hK h1, trialArr_far hsupp hK h2, trialArr_far hsupp hK h2]
  ring

include hsupp in
lemma force_integral {K a : ℕ} (hK : 1 ≤ K) (ha : trialCut s₀ K + K + 2 ≤ a) :
    4 * forceN K a (trialArr F K) / (a : ℝ) ^ 2 = ∫ p in strip, forceD F K a p := by
  classical
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have h1 : forceN K a (trialArr F K) = ∑ i ∈ Finset.range (trialCut s₀ K), ∑ l ∈ Finset.range K,
      Dc K i l * cellZ K a (trialArr F K) i l ^ 2 := by
    rw [← Finset.sum_product']
    unfold forceN
    symm
    refine Finset.sum_subset ?_ ?_
    · rintro ⟨i, l⟩ hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      rw [mem_cells]; omega
    · rintro ⟨i, l⟩ hp hn
      have hp' := mem_cells.1 hp
      simp only [Finset.mem_product, Finset.mem_range, not_and] at hn
      rw [cellZ_far hsupp hK (by by_contra hc; exact hn (by omega) hp'.1)]; simp
  rw [h1, sum_eq_integral hK _ _ fun i l hi _ => ?_, ← integral_const_mul, ← integral_div]
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [forceD]
    field_simp
  · rw [cellZ_far hsupp hK hi]; simp

end

/-! ### The pointwise limits -/

/-- The four links around their common part. -/
lemma cellZ_split (F : ℝ × ℝ → ℝ) {K a i l : ℕ} (ha : 1 ≤ a) (hl : l < K) :
    (K : ℝ) ^ 2 / a * cellZ K a (trialArr F K) i l =
      (K : ℝ) ^ 2 / 2 * (F (ms K (i + 1), mt K (l + 1)) - F (ms K (i + 1), mt K l) - F (ms K i, mt K (l + 1)) +
        F (ms K i, mt K l)) +
      ((K : ℝ) ^ 2 / a * (lx a (i + l + 1) - a / 2) * F (ms K (i + 1), mt K (l + 1)) +
        (K : ℝ) ^ 2 / a * (lx a (i + l) - a / 2) * F (ms K i, mt K l) -
        (K : ℝ) ^ 2 / a * (ly a (kk K i l) - a / 2) * F (ms K i, mt K (l + 1)) -
        (K : ℝ) ^ 2 / a * (ly a (kk K i l + 1) - a / 2) * F (ms K (i + 1), mt K l)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  unfold cellZ
  rw [trialArr_eq F hl, trialArr_eq F hl.le, trialArr_eq F hl, trialArr_eq F hl.le]
  field_simp; ring

section
variable {β : Type*} {L : Filter β} {k a : β → ℕ} {c : ℝ} {F : ℝ × ℝ → ℝ}

lemma corner_tendsto (hF : ContDiff ℝ 2 F) {x y : β → ℝ} {s t : ℝ} (hx : Tendsto x L (𝓝 s)) (hy : Tendsto y L (𝓝 t)) :
    Tendsto (fun p => F (x p, y p)) L (𝓝 (F (s, t))) :=
  (hF.continuous.tendsto (s, t)).comp (hx.prodMk_nhds hy)

lemma massD_limit (hF : ContDiff ℝ 2 F) (hk : Tendsto k L atTop) {q : ℝ × ℝ} (hq : q ∈ strip) :
    Tendsto (fun p => massD F (k p) q) L (𝓝 (F q ^ 2)) := by
  obtain ⟨s, t⟩ := q
  obtain ⟨hs, h0, hpi⟩ : 0 < s ∧ 0 < t ∧ t < Real.pi := hq
  have hsh := Real.sinh_pos_iff.2 hs
  have hsn := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have h1 := corner_tendsto hF (ms_tendsto hk hs).2 (mt_tendsto hk h0 hpi).2
  have h2 := ((h1.pow 2).div (Dn_limit hk hs h0 hpi) (mul_pos hsh hsn).ne').mul_const (Real.sinh s * Real.sin t)
  rw [div_mul_cancel₀ _ (mul_pos hsh hsn).ne'] at h2
  refine h2.congr' ?_
  filter_upwards [ev_one hk] with p hp
  simp only [massD, Pi.div_apply]
  rw [trialArr_eq F (iy_lt hp h0 hpi)]

lemma cellZ_limit (hF : ContDiff ℝ 2 F) (hc : 0 < c) (hk : Tendsto k L atTop) (ha : Tendsto a L atTop)
    (hka : Tendsto (fun p => (k p : ℝ) ^ 2 / a p) L (𝓝 (c ^ 2))) {s t : ℝ} (hs : 0 < s) (h0 : 0 < t)
    (hpi : t < Real.pi) :
    Tendsto (fun p => (k p : ℝ) ^ 2 / a p * cellZ (k p) (a p) (trialArr F (k p)) (ix (k p) s) (iy (k p) t)) L
      (𝓝 (stripOp c F (s, t) / (Real.sinh s * Real.sin t))) := by
  have hsh := Real.sinh_pos_iff.2 hs
  have hsn := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hco : 0 < Real.cosh s - Real.cos t := by
    linarith [Real.one_lt_cosh.2 hs.ne', Real.cos_le_one t]
  obtain ⟨s1, s2⟩ := ms_tendsto hk hs
  obtain ⟨t1, t2⟩ := mt_tendsto hk h0 hpi
  have hi := ix_ratio hk hs
  have hl := iy_ratio hk h0 hpi
  have hinv := inv_zero hk 1
  -- the mixed difference
  have hmv : ∀ p, 1 ≤ k p → ∃ z : ℝ × ℝ, z.1 ∈ Set.Ioo (ms (k p) (ix (k p) s)) (ms (k p) (ix (k p) s + 1)) ∧
      z.2 ∈ Set.Ioo (mt (k p) (iy (k p) t)) (mt (k p) (iy (k p) t + 1)) ∧
      F (ms (k p) (ix (k p) s + 1), mt (k p) (iy (k p) t + 1)) - F (ms (k p) (ix (k p) s + 1), mt (k p) (iy (k p) t))
        - F (ms (k p) (ix (k p) s), mt (k p) (iy (k p) t + 1)) + F (ms (k p) (ix (k p) s), mt (k p) (iy (k p) t)) =
      trialST F z.1 z.2 * ((ms (k p) (ix (k p) s + 1) - ms (k p) (ix (k p) s)) *
        (mt (k p) (iy (k p) t + 1) - mt (k p) (iy (k p) t))) := fun p hp => by
    obtain ⟨ξ, hξ, η, hη, e⟩ := mixed_mvt hF (ms_lt hp (ix (k p) s)) (mt_lt hp (iy_lt hp h0 hpi))
    exact ⟨(ξ, η), hξ, hη, e⟩
  choose! z hz1 hz2 hz3 using hmv
  have z1 : Tendsto (fun p => (z p).1) L (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' s1 s2 ?_ ?_ <;> filter_upwards [ev_one hk] with p hp
    · exact (hz1 p hp).1.le
    · exact (hz1 p hp).2.le
  have z2 : Tendsto (fun p => (z p).2) L (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2 ?_ ?_ <;> filter_upwards [ev_one hk] with p hp
    · exact (hz2 p hp).1.le
    · exact (hz2 p hp).2.le
  have hG : Tendsto (fun p => trialST F (z p).1 (z p).2) L (𝓝 (trialST F s t)) :=
    ((trialST_continuous hF).tendsto (s, t)).comp (z1.prodMk_nhds z2)
  have m1 := ((hG.mul (ms_slope hk hs)).mul (mt_slope hk h0 hpi)).div_const 2
  -- the links
  have hν : 0 < (Real.cosh s - Real.cos t) / 2 := by linarith
  have n0 : Tendsto (fun p => ((ix (k p) s + iy (k p) t : ℕ) : ℝ) / k p) L (𝓝 ((Real.cosh s - Real.cos t) / 2)) := by
    refine ((hi.add hl).congr fun p => ?_).trans (le_of_eq (by ring_nf))
    push_cast; ring
  have n1 : Tendsto (fun p => ((ix (k p) s + iy (k p) t + 1 : ℕ) : ℝ) / k p) L
      (𝓝 ((Real.cosh s - Real.cos t) / 2)) := by
    refine ((n0.add hinv).congr fun p => ?_).trans (le_of_eq (by ring_nf))
    push_cast; ring
  have n2 : Tendsto (fun p => kk (k p) (ix (k p) s) (iy (k p) t) / k p) L
      (𝓝 ((Real.cosh s + Real.cos t) / 2)) := by
    refine ((((hi.sub hl).const_add 1).sub (hinv.div_const 2)).congr' ?_).trans (le_of_eq (by ring_nf))
    filter_upwards [ev_one hk] with p hp
    have : (0 : ℝ) < k p := by exact_mod_cast hp
    unfold kk; field_simp; ring
  have n3 : Tendsto (fun p => (kk (k p) (ix (k p) s) (iy (k p) t) + 1) / k p) L
      (𝓝 ((Real.cosh s + Real.cos t) / 2)) := by
    refine ((n2.add hinv).congr fun p => ?_).trans (le_of_eq (by ring_nf))
    ring
  have x1 := (lx_limit hc hk ha hka hν n1).mul (corner_tendsto hF s2 t2)
  have x0 := (lx_limit hc hk ha hka hν n0).mul (corner_tendsto hF s1 t1)
  have y0 := (ly_limit hk ha hka n2).mul (corner_tendsto hF s1 t2)
  have y1 := (ly_limit hk ha hka n3).mul (corner_tendsto hF s2 t1)
  have h := m1.add (((x1.add x0).sub y0).sub y1)
  have e : stripOp c F (s, t) / (Real.sinh s * Real.sin t) =
      trialST F s t * (2 / Real.sinh s) * (2 / Real.sin t) / 2 +
        ((-(c ^ 4 * ((Real.cosh s - Real.cos t) / 2) ^ 2 / 4) + 1 / (16 * ((Real.cosh s - Real.cos t) / 2) ^ 2)) *
            F (s, t) + (-(c ^ 4 * ((Real.cosh s - Real.cos t) / 2) ^ 2 / 4) +
              1 / (16 * ((Real.cosh s - Real.cos t) / 2) ^ 2)) * F (s, t) -
          (-(c ^ 2 / 4) - c ^ 4 * ((Real.cosh s + Real.cos t) / 2) ^ 2 / 4) * F (s, t) -
          (-(c ^ 2 / 4) - c ^ 4 * ((Real.cosh s + Real.cos t) / 2) ^ 2 / 4) * F (s, t)) := by
    rw [stripOp_eq]
    have := hco.ne'
    field_simp; ring
  rw [e]
  refine h.congr' ?_
  filter_upwards [ev_one hk, ha.eventually_ge_atTop 1] with p hp hap
  rw [cellZ_split F hap (iy_lt hp h0 hpi), hz3 p hp]
  ring

lemma forceD_limit (hF : ContDiff ℝ 2 F) (hc : 0 < c) (hk : Tendsto k L atTop) (ha : Tendsto a L atTop)
    (hka : Tendsto (fun p => (k p : ℝ) ^ 2 / a p) L (𝓝 (c ^ 2))) {q : ℝ × ℝ} (hq : q ∈ strip) :
    Tendsto (fun p => forceD F (k p) (a p) q) L (𝓝 (stripOp c F q ^ 2)) := by
  obtain ⟨s, t⟩ := q
  obtain ⟨hs, h0, hpi⟩ : 0 < s ∧ 0 < t ∧ t < Real.pi := hq
  have hsh := Real.sinh_pos_iff.2 hs
  have hsn := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have h := ((Dc_limit hk hs h0 hpi).mul ((cellZ_limit hF hc hk ha hka hs h0 hpi).pow 2)).mul_const
    (Real.sinh s * Real.sin t)
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp

end

end SquareRootGrowth.Trial

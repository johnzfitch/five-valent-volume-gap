/-
"Square-root growth on the half-step family", Section 3: the two densities are bounded on the whole band.
-/
import SquareRootGrowth.TrialBound

namespace SquareRootGrowth.Trial

open UniformGap

/-- One horizontal link, over real numbers. -/
lemma xlink_bound {K a n d f M u w Γ X : ℝ} (hK : 0 < K) (ha : 0 < a) (hn : 0 < n) (hM : 0 ≤ M)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hd : |d| ≤ n ^ 2 / a + a / n ^ 2) (hf : |f| ≤ M * u) (hΓ : K ^ 2 / a ≤ Γ)
    (hnX : n ≤ X * K) (huw : u * w ≤ X ^ 2 * Real.pi ^ 2) (hs : K ^ 2 * (u * w) ≤ 16 * Real.pi ^ 2 * n ^ 2) :
    |K ^ 2 / a * d * f| * w ≤ M * (Γ ^ 2 * X ^ 4 * Real.pi ^ 2 + 16 * Real.pi ^ 2) := by
  have hq : 0 ≤ K ^ 2 / a := by positivity
  have hΓ0 : 0 ≤ Γ := hq.trans hΓ
  have h1 : K ^ 2 / a * (n ^ 2 / a) ≤ Γ ^ 2 * X ^ 2 := by
    calc _ ≤ K ^ 2 / a * ((X * K) ^ 2 / a) := by gcongr
      _ = (K ^ 2 / a) ^ 2 * X ^ 2 := by field_simp
      _ ≤ _ := by gcongr
  have h2 : K ^ 2 / a * (a / n ^ 2) * (u * w) ≤ 16 * Real.pi ^ 2 := by
    rw [show K ^ 2 / a * (a / n ^ 2) * (u * w) = K ^ 2 * (u * w) / n ^ 2 by field_simp, div_le_iff₀ (by positivity)]
    exact hs
  rw [abs_mul, abs_mul, abs_of_nonneg hq]
  calc _ ≤ K ^ 2 / a * (n ^ 2 / a + a / n ^ 2) * (M * u) * w := by gcongr
    _ = M * (K ^ 2 / a * (n ^ 2 / a) * (u * w) + K ^ 2 / a * (a / n ^ 2) * (u * w)) := by ring
    _ ≤ M * (Γ ^ 2 * X ^ 2 * (X ^ 2 * Real.pi ^ 2) + 16 * Real.pi ^ 2) := by gcongr
    _ = _ := by ring

/-- One vertical link, over real numbers. -/
lemma ylink_bound {K a n d f M u w Γ X : ℝ} (hK : 0 < K) (ha : 0 < a) (hn : 0 ≤ n) (hM : 0 ≤ M)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hd : |d| ≤ 1 / 2 + n ^ 2 / (2 * a)) (hf : |f| ≤ M * u) (hΓ : K ^ 2 / a ≤ Γ)
    (hnX : n ≤ X * K) (huw : u * w ≤ X ^ 2 * Real.pi ^ 2) :
    |K ^ 2 / a * d * f| * w ≤ M * ((Γ + Γ ^ 2 * X ^ 2) * (X ^ 2 * Real.pi ^ 2)) := by
  have hq : 0 ≤ K ^ 2 / a := by positivity
  have hΓ0 : 0 ≤ Γ := hq.trans hΓ
  have h1 : K ^ 2 / a * (1 / 2 + n ^ 2 / (2 * a)) ≤ Γ + Γ ^ 2 * X ^ 2 := by
    calc _ ≤ K ^ 2 / a * (1 / 2 + (X * K) ^ 2 / (2 * a)) := by gcongr
      _ = (K ^ 2 / a + (K ^ 2 / a) ^ 2 * X ^ 2) / 2 := by field_simp
      _ ≤ (Γ + Γ ^ 2 * X ^ 2) / 2 := by gcongr
      _ ≤ _ := by have : 0 ≤ Γ + Γ ^ 2 * X ^ 2 := by positivity
                  linarith
  rw [abs_mul, abs_mul, abs_of_nonneg hq]
  calc _ ≤ K ^ 2 / a * (1 / 2 + n ^ 2 / (2 * a)) * (M * u) * w := by gcongr
    _ = M * (K ^ 2 / a * (1 / 2 + n ^ 2 / (2 * a)) * (u * w)) := by ring
    _ ≤ _ := by gcongr

/-- The constant of the band. -/
noncomputable def CC (M Γ X : ℝ) : ℝ :=
  2 * Real.pi ^ 2 * M + (2 * (M * (Γ ^ 2 * X ^ 4 * Real.pi ^ 2 + 16 * Real.pi ^ 2)) +
    2 * (M * ((Γ + Γ ^ 2 * X ^ 2) * (X ^ 2 * Real.pi ^ 2))))

/-- `K² Z v / a` against `1 / (b m)`. -/
lemma cellZ_bound {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (hz0 : ∀ t, 0 ≤ t → t ≤ Real.pi → F (0, t) = 0)
    (hz1 : ∀ s, 0 ≤ s → F (s, 0) = 0) {K a i l : ℕ} {s₀ X M Γ : ℝ} (hK : 1 ≤ K) (hl : l < K) (hi : ms K i < s₀)
    (hX : X = Real.cosh s₀ + 2) (hM : ∀ s t, 0 ≤ s → s ≤ X → 0 ≤ t → t ≤ Real.pi → |trialST F s t| ≤ M)
    (hΓ : (K : ℝ) ^ 2 / a ≤ Γ) (hcap : X * K + 1 ≤ a) :
    |(K : ℝ) ^ 2 / a * cellZ K a (trialArr F K) i l| * (ms K (i + 1) * mm K l) ≤ CC M Γ X := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hX3 := X3 hX
  have ha1 : (1 : ℝ) ≤ a := by nlinarith
  have ha' : (0 : ℝ) < a := by linarith
  have ha : 1 ≤ a := by exact_mod_cast ha1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 le_rfl (by linarith) le_rfl Real.pi_pos.le)
  have hb := b_le hK hi hX
  have hbp := b_pos hK (i := i)
  have hab := ms_lt hK i
  have ha0 := ms_nonneg K i
  have hpq := mt_lt hK hl
  obtain ⟨p1, p2⟩ := mt_mem K l
  obtain ⟨p3, p4⟩ := mt_mem K (l + 1)
  have hm := mm_pos hK hl
  have hmle := mm_le (K := K) (l := l)
  have hI := i_le hK hi hX
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hKX : K * X / 2 + K ≤ X * K := by nlinarith
  set w := ms K (i + 1) * mm K l with hw
  have hw0 : 0 ≤ w := by positivity
  have hwX : w ≤ X * Real.pi := mul_le_mul hb (hmle.trans p4) hm.le (by linarith)
  have huw : ∀ {x y : ℝ}, 0 ≤ x → x ≤ X → 0 ≤ y → y ≤ Real.pi → x * y * w ≤ X ^ 2 * Real.pi ^ 2 := by
    intro x y hx hx' hy hy'
    calc x * y * w ≤ X * Real.pi * (X * Real.pi) := by gcongr
      _ = _ := by ring
  have hFle : ∀ {x y : ℝ}, 0 ≤ x → x ≤ X → 0 ≤ y → y ≤ Real.pi → |F (x, y)| ≤ M * (x * y) := fun h1 h2 h3 h4 =>
    corner_le hF hz0 hz1 hM h1 h2 h3 h4
  have hnat : i + l + 1 ≤ a := by
    have : ((i + l + 1 : ℕ) : ℝ) ≤ a := by push_cast; linarith
    exact_mod_cast this
  -- the common part
  have m1 : |(K : ℝ) ^ 2 / 2 * (F (ms K (i + 1), mt K (l + 1)) - F (ms K (i + 1), mt K l) -
      F (ms K i, mt K (l + 1)) + F (ms K i, mt K l))| * w ≤ 2 * Real.pi ^ 2 * M := by
    obtain ⟨ξ, hξ, η, hη, e⟩ := mixed_mvt hF hab hpq
    have hd1 := sub_pos.2 hab
    have hd2 := sub_pos.2 hpq
    rw [e, abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (K : ℝ) ^ 2 / 2 by positivity),
      abs_of_pos (mul_pos hd1 hd2)]
    have s1 := ms_step hK i
    have s2 := mt_step hK hl
    calc _ ≤ (K : ℝ) ^ 2 / 2 * (M * ((ms K (i + 1) - ms K i) * (mt K (l + 1) - mt K l))) * w := by
          gcongr
          exact hM ξ η (ha0.trans hξ.1.le) (hξ.2.le.trans hb) (p1.trans hη.1.le) (hη.2.le.trans p4)
      _ = M / 2 * ((K * (ms K (i + 1) - ms K i) * ms K (i + 1)) * (K * (mt K (l + 1) - mt K l) * mm K l)) := by
          rw [hw]; ring
      _ ≤ M / 2 * (4 * Real.pi ^ 2) := by
          gcongr
          exact s2
      _ = _ := by ring
  have x1 := xlink_bound (n := ((i + l + 1 : ℕ) : ℝ)) (f := F (ms K (i + 1), mt K (l + 1))) hK' ha'
    (by positivity) hM0 (mul_nonneg hbp.le p3) hw0 (lx_dev (by omega) hnat) (hFle hbp.le hb p3 p4) hΓ
    (by push_cast; linarith) (huw hbp.le hb p3 p4) (corner_far hK hl)
  have x0 : |(K : ℝ) ^ 2 / a * (lx a (i + l) - a / 2) * F (ms K i, mt K l)| * w ≤
      M * (Γ ^ 2 * X ^ 4 * Real.pi ^ 2 + 16 * Real.pi ^ 2) := by
    by_cases h : 1 ≤ i ∧ 1 ≤ l
    · exact xlink_bound (n := ((i + l : ℕ) : ℝ)) hK' ha' (by exact_mod_cast (show 0 < i + l by omega)) hM0
        (mul_nonneg ha0 p1) hw0 (lx_dev (by omega) (by omega)) (hFle ha0 (hab.le.trans hb) p1 p2) hΓ
        (by push_cast; linarith) (huw ha0 (hab.le.trans hb) p1 p2) (corner_near hK hl h.1 h.2)
    · have hz : F (ms K i, mt K l) = 0 := by
        rcases Nat.eq_zero_or_pos i with rfl | h1
        · rw [ms_zero]; exact hz0 _ p1 p2
        · rcases Nat.eq_zero_or_pos l with rfl | h2
          · rw [mt_zero]; exact hz1 _ ha0
          · exact absurd ⟨h1, h2⟩ h
      rw [hz, mul_zero, abs_zero, zero_mul]
      positivity
  have hk0 : 0 ≤ kk K i l := by unfold kk; linarith
  have hkX : kk K i l + 1 ≤ X * K := by unfold kk; linarith
  have y0 := ylink_bound (f := F (ms K i, mt K (l + 1))) hK' ha' hk0 hM0
    (mul_nonneg ha0 p3) hw0 (ly_dev ha (pow_le_pow_left₀ hk0 (by linarith) 2)) (hFle ha0 (hab.le.trans hb) p3 p4) hΓ
    (by linarith) (huw ha0 (hab.le.trans hb) p3 p4)
  have y1 := ylink_bound (n := kk K i l + 1) (f := F (ms K (i + 1), mt K l)) hK' ha' (by linarith) hM0
    (mul_nonneg hbp.le p1) hw0 (ly_dev ha (pow_le_pow_left₀ (by linarith) (by linarith) 2)) (hFle hbp.le hb p1 p2) hΓ
    hkX (huw hbp.le hb p1 p2)
  rw [cellZ_split F ha hl]
  set A := (K : ℝ) ^ 2 / 2 * (F (ms K (i + 1), mt K (l + 1)) - F (ms K (i + 1), mt K l) -
      F (ms K i, mt K (l + 1)) + F (ms K i, mt K l))
  set B₁ := (K : ℝ) ^ 2 / a * (lx a (i + l + 1) - a / 2) * F (ms K (i + 1), mt K (l + 1))
  set B₂ := (K : ℝ) ^ 2 / a * (lx a (i + l) - a / 2) * F (ms K i, mt K l)
  set B₃ := (K : ℝ) ^ 2 / a * (ly a (kk K i l) - a / 2) * F (ms K i, mt K (l + 1))
  set B₄ := (K : ℝ) ^ 2 / a * (ly a (kk K i l + 1) - a / 2) * F (ms K (i + 1), mt K l)
  have htri : |A + (B₁ + B₂ - B₃ - B₄)| ≤ |A| + (|B₁| + |B₂| + |B₃| + |B₄|) := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  calc _ ≤ (|A| + (|B₁| + |B₂| + |B₃| + |B₄|)) * w := by gcongr
    _ = |A| * w + (|B₁| * w + |B₂| * w + (|B₃| * w + |B₄| * w)) := by ring
    _ ≤ _ := by unfold CC; linarith

/-! ### The densities -/

section
variable {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) {s₀ : ℝ} (hsupp : ∀ s t, s₀ ≤ s → 0 ≤ t → t ≤ Real.pi → F (s, t) = 0)
  (hz0 : ∀ t, 0 ≤ t → t ≤ Real.pi → F (0, t) = 0) (hz1 : ∀ s, 0 ≤ s → F (s, 0) = 0)
  {X M Γ : ℝ} (hX : X = Real.cosh s₀ + 2)
  (hM : ∀ s t, 0 ≤ s → s ≤ X → 0 ≤ t → t ≤ Real.pi → |trialST F s t| ≤ M) {K a : ℕ} (hK : 1 ≤ K)
  {q : ℝ × ℝ} (hq : q ∈ strip)
include hF hsupp hz0 hz1 hX hM hK hq

lemma massD_bound : ‖massD F K q‖ ≤ if q.1 ≤ X then 3 * (M * (X * Real.pi)) ^ 2 else 0 := by
  obtain ⟨s, t⟩ := q
  obtain ⟨hs, h0, hpi⟩ : 0 < s ∧ 0 < t ∧ t < Real.pi := hq
  have hl := iy_lt hK h0 hpi
  obtain ⟨i1, i2⟩ := ix_mem hK hs
  obtain ⟨l1, l2⟩ := iy_mem hK h0 hpi
  have hX3 := X3 hX
  dsimp only
  by_cases hi : ms K (ix K s) < s₀
  · have hb := b_le hK hi hX
    rw [ite_eq_left (i2.le.trans hb)]
    unfold massD
    dsimp only
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    have hD : 0 < Dn K (ix K s + 1) (iy K t + 1) / (K : ℝ) ^ 2 := div_pos (Dn_pos _ _ _) (by positivity)
    have h1 := dens_le_Dn hK hl hs i2.le h0 hpi l1 l2.le
    have h2 : 0 ≤ Real.sinh s * Real.sin t :=
      mul_nonneg (Real.sinh_nonneg_iff.2 hs.le) (Real.sin_pos_of_pos_of_lt_pi h0 hpi).le
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 le_rfl (by linarith) le_rfl Real.pi_pos.le)
    obtain ⟨p3, p4⟩ := mt_mem K (iy K t + 1)
    have h3 : |trialArr F K (ix K s + 1) (iy K t + 1)| ≤ M * (X * Real.pi) := by
      rw [trialArr_eq F hl]
      refine (corner_le hF hz0 hz1 hM (ms_nonneg _ _) hb p3 p4).trans ?_
      gcongr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hD, ← sq_abs]
    calc _ ≤ (M * (X * Real.pi)) ^ 2 * (3 * (Dn K (ix K s + 1) (iy K t + 1) / (K : ℝ) ^ 2)) := by gcongr
      _ = _ := by ring
  · have h1 : massD F K (s, t) = 0 := by
      unfold massD
      dsimp only
      rw [trialArr_eq F hl, hsupp _ _ ((not_lt.1 hi).trans (ms_lt hK _).le) (mt_mem K _).1 (mt_mem K _).2]
      simp
    rw [h1, norm_zero]
    split_ifs <;> positivity

lemma forceD_bound (hΓ : (K : ℝ) ^ 2 / a ≤ Γ) (hcap : X * K + 1 ≤ a) :
    ‖forceD F K a q‖ ≤ if q.1 ≤ X then (X * Real.pi * CC M Γ X) ^ 2 else 0 := by
  obtain ⟨s, t⟩ := q
  obtain ⟨hs, h0, hpi⟩ : 0 < s ∧ 0 < t ∧ t < Real.pi := hq
  have hl := iy_lt hK h0 hpi
  obtain ⟨i1, i2⟩ := ix_mem hK hs
  obtain ⟨l1, l2⟩ := iy_mem hK h0 hpi
  dsimp only
  by_cases hi : ms K (ix K s) < s₀
  · rw [ite_eq_left (i2.le.trans (b_le hK hi hX))]
    unfold forceD
    dsimp only
    have h1 := Dc_up hK hl hi hX
    have h2 := dens_up hK hl hi hX hs i2.le h0 hpi l1 l2.le
    have h3 := cellZ_bound hF hz0 hz1 hK hl hi hX hM hΓ hcap
    have h4 : 0 ≤ Real.sinh s * Real.sin t :=
      mul_nonneg (Real.sinh_nonneg_iff.2 hs.le) (Real.sin_pos_of_pos_of_lt_pi h0 hpi).le
    have h5 : 0 ≤ Dc K (ix K s) (iy K t) / (K : ℝ) ^ 2 := div_nonneg (Dc_pos _ _ _).le (by positivity)
    have hw : 0 ≤ ms K (ix K s + 1) * mm K (iy K t) := mul_nonneg (ms_nonneg _ _) (mm_pos hK hl).le
    have hB := bm_nonneg hK hl hX (i := ix K s)
    set w := ms K (ix K s + 1) * mm K (iy K t)
    set Z := (K : ℝ) ^ 2 / a * cellZ K a (trialArr F K) (ix K s) (iy K t)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← sq_abs Z]
    calc _ ≤ X * Real.pi * w * |Z| ^ 2 * (X * Real.pi * w) := by gcongr
      _ = (X * Real.pi) ^ 2 * (|Z| * w) ^ 2 := by ring
      _ ≤ (X * Real.pi) ^ 2 * CC M Γ X ^ 2 := by gcongr
      _ = _ := by ring
  · have hz : ∀ i' l', ms K (ix K s) ≤ ms K i' → l' ≤ K → trialArr F K i' l' = 0 := fun i' l' h1 h2 => by
      rw [trialArr_eq F h2]
      exact hsupp _ _ ((not_lt.1 hi).trans h1) (mt_mem K _).1 (mt_mem K _).2
    have h1 : forceD F K a (s, t) = 0 := by
      unfold forceD cellZ
      dsimp only
      rw [hz _ _ (ms_lt hK _).le hl, hz _ _ le_rfl hl.le, hz _ _ le_rfl hl, hz _ _ (ms_lt hK _).le hl.le]
      simp
    rw [h1, norm_zero]
    split_ifs <;> positivity

end

end SquareRootGrowth.Trial

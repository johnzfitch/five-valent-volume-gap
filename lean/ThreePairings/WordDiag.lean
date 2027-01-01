/-
"The Three Pairings on One State", Section 4: the half lines `Z₂₄ ≤ s` act on `g(X₂₃) ψ` as `1_{|2X - 1| ≤ s}` (`base_four`). The exterior
intervals need the overlap bound alone, the interior one is `interior`.
-/
import ThreePairings.WordPair
import ThreePairings.WordInner

namespace ThreePairings.Word

open Matrix VolumeGap ConservedQuantity Set Filter Topology

variable {S : ℕ} {d : Fin 4 → ℕ} {V : (b : ℕ) → Set (Sp (spins S d b))}

/-- The function `1_{|2t - 1| ≤ s}`. -/
noncomputable def band (s t : ℝ) : ℂ := le s |2 * t - 1|

lemma band_in {s t : ℝ} (h1 : (1 - s) / 2 ≤ t) (h2 : t ≤ (1 + s) / 2) : band s t = 1 :=
  le_of_le (abs_le.2 ⟨by linarith, by linarith⟩)

lemma band_out {s t : ℝ} (h : t < (1 - s) / 2 ∨ (1 + s) / 2 < t) : band s t = 0 := by
  refine le_of_lt (lt_abs.2 ?_)
  rcases h with h | h
  · right; linarith
  · left; linarith

lemma norm_band_le (s t : ℝ) : ‖band s t‖ ≤ 1 := norm_le_le _ _

/-- The case `0 < s < 1`. -/
theorem diag_mid (h : UniformOn S d V) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (x : ℝ) :
    Small V fun b ψ => ‖G S d b 4 (le s) (G S d b 0 (le x) ψ) - G S d b 0 (fun t => band s t * le x t) ψ‖ := by
  intro ε hε
  set η := ε / 9 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨ρ, hρ0, hρs, hρη⟩ : ∃ ρ > 0, ρ < s / 2 ∧ 2 * ρ < η ^ 2 := ⟨min (s / 4) (η ^ 2 / 4), by positivity,
    lt_of_le_of_lt (min_le_left _ _) (by linarith), by linarith [min_le_right (s / 4) (η ^ 2 / 4), pow_pos hη0 2]⟩
  set a := (1 - s) / 2 with ha
  set e := (1 + s) / 2 with he
  have hae : a + e = 1 := by rw [ha, he]; ring
  -- the interior function
  set g3 : ℝ → ℂ := le (e - ρ) - le (a + ρ) with hg3
  have hg3s : (fun t => g3 t * le x t) ∈ Step := step_mul_le (Step.sub_mem (le_mem _) (le_mem _)) x
  have hR := (base_one h (e - ρ)).good (bdd_F 1 zero_le_one fun t _ => norm_le_le (e - ρ) t) (D := 1) (fun t _ => norm_le_le _ _) (good_step hg3s)
  filter_upwards [fine_ev S d, short h (k := 0) (by simp) (u := a - ρ) (v := a + ρ) (by linarith) hη0 (by linarith),
    short h (k := 0) (by simp) (u := e - ρ) (v := e + ρ) (by linarith) hη0 (by linarith),
    over_diag (S := S) (d := d) (k := 0) (by simp) (u := a - ρ) hs0.le (by linarith) hη0,
    over_diag (S := S) (d := d) (k := 1) (by simp) (u := a - ρ) hs0.le (by linarith) hη0,
    base_one h (a - ρ) x η hη0, hR η hη0, interior (S := S) (d := d) hs0 hρ0 (by linarith) hη0] with b hb m1 m2 o1 o2 r1 r2 hin ψ hψ
  obtain ⟨hψi, hψ1⟩ := h.inv b ψ hψ
  set φ := G S d b 0 (le x) ψ with hφ
  have hφ1 : ‖φ‖ ≤ 1 := by
    have := hb.le_const (k := 0) zero_le_one (fun t _ => norm_le_le x t) ψ
    rwa [hψ1, one_mul] at this
  set u1 := G S d b 0 (le (a - ρ)) φ with hu1
  set u2 := G S d b 0 (le (a + ρ) - le (a - ρ)) φ with hu2
  set u3 := G S d b 0 g3 φ with hu3
  set u5 := G S d b 0 (fun t => le (a - ρ) (1 - t)) φ with hu5
  set u4 := G S d b 0 (gt (e - ρ) - fun t => le (a - ρ) (1 - t)) φ with hu4
  have hsum : φ = u1 + u2 + u3 + u4 + u5 := by
    rw [hu1, hu2, hu3, hu4, hu5, ← G_add, ← G_add, ← G_add, ← G_add]
    conv_lhs => rw [← G_one b 0 φ]
    refine hb.congr (fun t _ => ?_) φ
    simp only [hg3, gt, Pi.add_apply, Pi.sub_apply]; ring
  -- the four short or exterior parts
  have short_le : ∀ {g : ℝ → ℂ} {p q : ℝ}, p ≤ q → (∀ t, ‖g t‖ ≤ 1) → (∀ t, g t ≠ 0 → p < t ∧ t ≤ q) →
      ‖G S d b 0 g φ‖ ≤ ‖G S d b 0 (le q - le p) ψ‖ := fun {g p q} hpq h1 h2 => by
    rw [hφ, G_mul]
    refine hb.le (fun t _ => ?_) ψ
    by_cases h3 : g t = 0
    · rw [h3, zero_mul, norm_zero]; exact norm_nonneg _
    · obtain ⟨h4, h5⟩ := h2 t h3
      rw [Pi.sub_apply, le_of_le h5, le_of_lt h4, sub_zero, norm_one, norm_mul]
      exact (mul_le_mul (h1 t) (norm_le_le _ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
  have n2 : ‖u2‖ ≤ η := by
    refine (short_le (p := a - ρ) (q := a + ρ) (by linarith) (fun t => ?_) fun t ht => ?_).trans (m1 ψ hψ)
    · rcases le_or_gt t (a - ρ) with h1 | h1
      · rw [Pi.sub_apply, le_of_le h1, le_of_le (show t ≤ a + ρ by linarith)]; simp
      · rw [Pi.sub_apply, le_of_lt h1, sub_zero]; exact norm_le_le _ _
    · rw [Pi.sub_apply] at ht
      constructor
      · by_contra h1; rw [not_lt] at h1
        exact ht (by rw [le_of_le h1, le_of_le (show t ≤ a + ρ by linarith), sub_self])
      · by_contra h1; rw [not_le] at h1
        exact ht (by rw [le_of_lt h1, le_of_lt (show a - ρ < t by linarith), sub_self])
  have v4 : ∀ t, (gt (e - ρ) - fun t => le (a - ρ) (1 - t)) t = if e - ρ < t ∧ t < e + ρ then 1 else 0 := fun t => by
    rw [Pi.sub_apply]
    rcases le_or_gt t (e - ρ) with h1 | h1
    · rw [gt_of_le h1, le_of_lt (by linarith), ite_eq_right (fun h2 => absurd h2.1 (not_lt.2 h1)), sub_zero]
    rcases lt_or_ge t (e + ρ) with h2 | h2
    · rw [gt_of_lt h1, le_of_lt (by linarith), ite_eq_left ⟨h1, h2⟩, sub_zero]
    · rw [gt_of_lt h1, le_of_le (by linarith), ite_eq_right (fun h3 => absurd h3.2 (not_lt.2 h2)), sub_self]
  have n4 : ‖u4‖ ≤ η := by
    refine (short_le (p := e - ρ) (q := e + ρ) (by linarith) (fun t => ?_) fun t ht => ?_).trans (m2 ψ hψ)
    · rw [v4]; split_ifs <;> simp
    · rw [v4] at ht
      split_ifs at ht with h1
      · exact ⟨h1.1, h1.2.le⟩
      · exact absurd rfl ht
  have n1 : ‖G S d b 4 (le s) u1‖ ≤ η := (o1 φ).trans (by nlinarith)
  have contr : ∀ v, ‖G S d b 4 (le s) v‖ ≤ ‖v‖ := fun v => by
    have := hb.le_const (k := 4) zero_le_one (fun t _ => norm_le_le s t) v
    rwa [one_mul] at this
  have n5 : ‖G S d b 4 (le s) u5‖ ≤ 2 * η := by
    have h1 := r1 ψ hψ
    change ‖G S d b 1 (le (a - ρ)) φ - G S d b 0 (fun t => le (a - ρ) (1 - t) * le x t) ψ‖ ≤ η at h1
    have h2 : G S d b 0 (fun t => le (a - ρ) (1 - t) * le x t) ψ = u5 := by rw [hu5, hφ, G_mul]
    rw [h2] at h1
    have h3 : G S d b 4 (le s) u5 = G S d b 4 (le s) (G S d b 1 (le (a - ρ)) φ) - G S d b 4 (le s) (G S d b 1 (le (a - ρ)) φ - u5) := by
      rw [map_sub]; abel
    rw [h3]
    have h4 : ‖G S d b 4 (le s) (G S d b 1 (le (a - ρ)) φ)‖ ≤ η := (o2 φ).trans (by nlinarith)
    exact (norm_sub_le _ _).trans (by linarith [contr (G S d b 1 (le (a - ρ)) φ - u5)])
  -- the interior part
  have n3 : ‖u3 - G S d b 4 (le s) u3‖ ≤ 2 * η := by
    have g3n : ∀ t, ‖g3 t‖ ≤ 1 := fun t => by
      rw [hg3, Pi.sub_apply]
      rcases le_or_gt t (a + ρ) with h1 | h1
      · rw [le_of_le h1, le_of_le (show t ≤ e - ρ by linarith)]; simp
      · rw [le_of_lt h1, sub_zero]; exact norm_le_le _ _
    have h1 : u3 ∈ invariantSpace (spins S d b) := G_mem b 0 _ (G_mem b 0 _ hψi)
    have h2 : ‖u3‖ ≤ 1 := by
      have := hb.le_const (k := 0) zero_le_one (fun t _ => g3n t) φ
      linarith
    have h3 : G S d b 0 (le (e - ρ)) u3 = u3 := by
      rw [hu3, G_mul]
      refine hb.congr (fun t _ => ?_) φ
      rcases le_or_gt t (e - ρ) with h4 | h4
      · rw [le_of_le h4, one_mul]
      · rw [le_of_lt h4, zero_mul, hg3, Pi.sub_apply, le_of_lt h4, le_of_lt (show a + ρ < t by linarith), sub_self]
    have h5 := hin u3 h1 h2 h3
    have h6 : G S d b 0 (fun t => g3 t * le x t) ψ = u3 := by rw [hu3, hφ, G_mul]
    have h7 : G S d b 0 (fun t => le (e - ρ) (law 1 t) * (g3 t * le x t)) ψ = u3 := by
      rw [← h6]
      refine hb.congr (fun t _ => ?_) ψ
      change le (e - ρ) (1 - t) * _ = _
      rcases le_or_gt t (a + ρ) with h4 | h4
      · rw [hg3, Pi.sub_apply, le_of_le h4, le_of_le (show t ≤ e - ρ by linarith)]; simp
      · rw [le_of_le (show 1 - t ≤ e - ρ by linarith), one_mul]
    have h8 := r2 ψ hψ
    rw [h6, h7] at h8
    change ‖G S d b 1 (le (e - ρ)) u3 - u3‖ ≤ η at h8
    rw [norm_sub_rev] at h8
    have h9 : u3 - G S d b 4 (le s) u3 = G S d b 4 (gt s) u3 := by unfold gt; rw [G_sub, G_one]
    rw [h9]
    linarith
  -- the right side
  have hJ : G S d b 0 (fun t => band s t * le x t) ψ = G S d b 0 (band s) u2 + u3 + G S d b 0 (band s) u4 := by
    have h1 : G S d b 0 (fun t => band s t * le x t) ψ = G S d b 0 (band s) φ := by rw [hφ, G_mul]
    have h2 : G S d b 0 (band s) u2 = G S d b 0 (fun t => band s t * (le (a + ρ) - le (a - ρ)) t) φ := G_mul b 0 _ _ φ
    have h4 : G S d b 0 (band s) u4 = G S d b 0 (fun t => band s t * (gt (e - ρ) - fun t => le (a - ρ) (1 - t)) t) φ := G_mul b 0 _ _ φ
    rw [h1, h2, h4, hu3, ← G_add, ← G_add]
    refine hb.congr (fun t _ => ?_) φ
    simp only [Pi.add_apply]
    rw [v4, hg3, Pi.sub_apply, Pi.sub_apply]
    rcases le_or_gt t (a - ρ) with h2 | h2
    · rw [band_out (Or.inl (by linarith)), le_of_le (show t ≤ e - ρ by linarith), le_of_le (show t ≤ a + ρ by linarith)]; simp
    rcases le_or_gt t (a + ρ) with h3 | h3
    · rw [le_of_le h3, le_of_lt h2, le_of_le (show t ≤ e - ρ by linarith), ite_eq_right (fun h4 => by linarith [h4.1])]; simp
    rcases le_or_gt t (e - ρ) with h4 | h4
    · rw [le_of_lt h3, le_of_lt h2, le_of_le h4, ite_eq_right (fun h5 => by linarith [h5.1]), band_in (by linarith) (by linarith)]; simp
    rw [le_of_lt h3, le_of_lt h2, le_of_lt h4]
    rcases lt_or_ge t (e + ρ) with h5 | h5
    · rw [ite_eq_left ⟨h4, h5⟩]; simp
    · rw [band_out (Or.inr (by linarith)), ite_eq_right (fun h6 => by linarith [h6.2])]; simp
  have bd : ∀ v, ‖G S d b 0 (band s) v‖ ≤ ‖v‖ := fun v => by
    have := hb.le_const (k := 0) zero_le_one (fun t _ => norm_band_le s t) v
    rwa [one_mul] at this
  change ‖G S d b 4 (le s) φ - _‖ ≤ ε
  have hL : G S d b 4 (le s) φ = G S d b 4 (le s) u1 + G S d b 4 (le s) u2 + G S d b 4 (le s) u3 + G S d b 4 (le s) u4 + G S d b 4 (le s) u5 := by
    conv_lhs => rw [hsum]
    simp only [map_add]
  rw [hJ, hL]
  have c2 := contr u2
  have c4 := contr u4
  have d2 := bd u2
  have d4 := bd u4
  generalize G S d b 4 (le s) u1 = w1 at *
  generalize G S d b 4 (le s) u2 = w2 at *
  generalize G S d b 4 (le s) u3 = w3 at *
  generalize G S d b 4 (le s) u4 = w4 at *
  generalize G S d b 4 (le s) u5 = w5 at *
  generalize G S d b 0 (band s) u2 = z2 at *
  generalize G S d b 0 (band s) u4 = z4 at *
  have : w1 + w2 + w3 + w4 + w5 - (z2 + u3 + z4) = (w1 + w5) + (w2 - z2) + (w4 - z4) - (u3 - w3) := by abel
  rw [this]
  have t1 := norm_sub_le ((w1 + w5) + (w2 - z2) + (w4 - z4)) (u3 - w3)
  have t2 := norm_add_le ((w1 + w5) + (w2 - z2)) (w4 - z4)
  have t3 := norm_add_le (w1 + w5) (w2 - z2)
  have t4 := norm_add_le w1 w5
  have t5 := norm_sub_le w2 z2
  have t6 := norm_sub_le w4 z4
  linarith

/-- The mass of the two ends of `[0, 1]`. -/
lemma tails (h : UniformOn S d V) {r η : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hη : 0 < η) (hr : r < η ^ 2) :
    ∀ᶠ b in atTop, ∀ ψ ∈ V b, ‖G S d b 0 (le r) ψ‖ ≤ η ∧ ‖G S d b 0 (gt (1 - r)) ψ‖ ≤ η := by
  have hε : 0 < η ^ 2 - r := by linarith
  filter_upwards [fine_ev S d, mass h (k := 0) (by simp) r hε, mass h (k := 0) (by simp) (1 - r) hε] with b hb h1 h2 ψ hψ
  have h3 := (abs_le.1 (h1 ψ hψ)).2
  have h4 := (abs_le.1 (h2 ψ hψ)).1
  have hc : clip r = r := by rw [clip, min_eq_left hr1.le, max_eq_right hr0.le]
  rw [clip_one_sub, hc] at h4
  rw [hc] at h3
  refine ⟨le_of_sq_le_sq (by linarith) hη.le, le_of_sq_le_sq ?_ hη.le⟩
  have h5 : G S d b 0 (gt (1 - r)) ψ = G S d b 0 (le 2 - le (1 - r)) ψ := hb.congr (fun t ht => by
    rw [gt, Pi.sub_apply, Pi.sub_apply, le_of_le ht.2]; rfl) ψ
  have h6 := hb.le_const (k := 0) zero_le_one (fun t _ => norm_le_le 2 t) ψ
  rw [(h.inv b ψ hψ).2, one_mul] at h6
  rw [h5, G_sq_sub b 0 (by linarith)]
  linarith [pow_le_one₀ (n := 2) (norm_nonneg _) h6]

/-- The theorem for the pair 24. -/
theorem base_four (h : UniformOn S d V) : Base V 4 := by
  intro s x
  change Small V fun b ψ => ‖G S d b 4 (le s) (G S d b 0 (le x) ψ) - G S d b 0 (fun t => band s t * le x t) ψ‖
  rcases lt_or_ge s 0 with hs | hs
  · refine small_zero.mono ?_
    filter_upwards [fine_ev S d] with b hb ψ _
    rw [hb.zero (k := 4) (f := le s) (fun t ht => le_of_lt (lt_of_lt_of_le hs ht.1)), hb.zero (k := 0) (f := fun t => band s t * le x t) (fun t _ => by
      rw [band, le_of_lt (lt_of_lt_of_le hs (abs_nonneg _)), zero_mul]), sub_zero, norm_zero]
  rcases eq_or_lt_of_le hs with rfl | hs0
  · -- the point `t = 1/2`, by monotony in `s`
    intro ε hε
    set η := ε / 3 with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r > 0, r < 1 ∧ 2 * r < η ^ 2 := ⟨min (1 / 2) (η ^ 2 / 4), by positivity,
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), by linarith [min_le_right (1 / 2) (η ^ 2 / 4), pow_pos hη0 2]⟩
    filter_upwards [fine_ev S d, diag_mid h hr0 hr1 x η hη0, short h (k := 0) (by simp) (u := (1 - r) / 2 - r) (v := (1 + r) / 2) (by linarith) hη0
      (by linarith)] with b hb h1 h2 ψ hψ
    have h3 := h1 ψ hψ
    have h4 : ‖G S d b 0 (fun t => band r t * le x t) ψ‖ ≤ η := by
      refine le_trans (hb.le (fun t _ => ?_) ψ) (h2 ψ hψ)
      by_cases h5 : t < (1 - r) / 2 ∨ (1 + r) / 2 < t
      · rw [band_out h5, zero_mul, norm_zero]; exact norm_nonneg _
      · push Not at h5
        rw [Pi.sub_apply, le_of_le h5.2, le_of_lt (show (1 - r) / 2 - r < t by linarith), sub_zero, norm_one, norm_mul]
        exact (mul_le_mul (norm_band_le _ _) (norm_le_le _ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
    have mono : ∀ t, ‖le 0 t‖ ≤ ‖le r t‖ := fun t => by
      rcases le_or_gt t 0 with h5 | h5
      · rw [le_of_le h5, le_of_le (show t ≤ r by linarith)]
      · rw [le_of_lt h5, norm_zero]; exact norm_nonneg _
    have h5 := hb.le (k := 4) (fun t _ => mono t) (G S d b 0 (le x) ψ)
    have h6 : ‖G S d b 0 (fun t => band 0 t * le x t) ψ‖ ≤ ‖G S d b 0 (fun t => band r t * le x t) ψ‖ := hb.le (fun t _ => by
      rw [norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_right (mono _) (norm_nonneg _)) ψ
    have h7 := norm_le_norm_add_norm_sub' (G S d b 4 (le r) (G S d b 0 (le x) ψ)) (G S d b 0 (fun t => band r t * le x t) ψ)
    refine (norm_sub_le _ _).trans ?_
    linarith
  rcases lt_or_ge s 1 with hs1 | hs1
  · exact diag_mid h hs0 hs1 x
  · -- the whole interval, by monotony in `s`
    intro ε hε
    set η := ε / 5 with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r > 0, r < 1 / 2 ∧ r < η ^ 2 := ⟨min (1 / 4) (η ^ 2 / 2), by positivity,
      lt_of_le_of_lt (min_le_left _ _) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by linarith [pow_pos hη0 2])⟩
    filter_upwards [fine_ev S d, diag_mid h (s := 1 - 2 * r) (by linarith) (by linarith) x η hη0, tails h hr0 (by linarith) hη0 hr2] with b hb h1 h2 ψ hψ
    set φ := G S d b 0 (le x) ψ with hφ
    have h3 := h1 ψ hψ
    -- the complement of the band
    have h4 : ‖G S d b 0 (1 - band (1 - 2 * r)) φ‖ ≤ 2 * η := by
      have h5 : ‖G S d b 0 (1 - band (1 - 2 * r)) φ‖ ≤ ‖G S d b 0 (le r + gt (1 - r)) ψ‖ := by
        rw [hφ, G_mul]
        refine hb.le (fun t _ => ?_) ψ
        rw [Pi.sub_apply, Pi.add_apply]
        by_cases h6 : t ≤ r
        · rw [le_of_le h6, gt_of_le (show t ≤ 1 - r by linarith), add_zero, norm_one, norm_mul]
          refine (mul_le_mul (b := 1) ?_ (norm_le_le _ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
          unfold band
          rcases le_or_gt |2 * t - 1| (1 - 2 * r) with h7 | h7
          · rw [le_of_le h7]; simp
          · rw [le_of_lt h7]; simp
        rw [not_le] at h6
        by_cases h7 : 1 - r < t
        · rw [le_of_lt h6, gt_of_lt h7, zero_add, norm_one, norm_mul]
          refine (mul_le_mul (b := 1) ?_ (norm_le_le _ _) (norm_nonneg _) zero_le_one).trans (by norm_num)
          unfold band
          rcases le_or_gt |2 * t - 1| (1 - 2 * r) with h7 | h7
          · rw [le_of_le h7]; simp
          · rw [le_of_lt h7]; simp
        · rw [not_lt] at h7
          rw [band_in (by linarith) (by linarith), Pi.one_apply, sub_self, zero_mul, norm_zero]; exact norm_nonneg _
      rw [G_add] at h5
      exact h5.trans ((norm_add_le _ _).trans (by linarith [(h2 ψ hψ).1, (h2 ψ hψ).2]))
    have mono : ∀ t, ‖gt s t‖ ≤ ‖gt (1 - 2 * r) t‖ := fun t => by
      rcases le_or_gt t s with h5 | h5
      · rw [gt_of_le h5, norm_zero]; exact norm_nonneg _
      · rw [gt_of_lt h5, gt_of_lt (show 1 - 2 * r < t by linarith)]
    have h5 := hb.le (k := 4) (fun t _ => mono t) φ
    have h6 : ‖G S d b 0 (1 - band s) φ‖ ≤ ‖G S d b 0 (1 - band (1 - 2 * r)) φ‖ := hb.le (fun t _ => mono |2 * t - 1|) φ
    have e1 : ∀ s', G S d b 0 (fun t => band s' t * le x t) ψ = φ - G S d b 0 (1 - band s') φ := fun s' => by
      rw [G_sub, G_one, sub_sub_cancel, hφ, G_mul]
    have e2 : ∀ s', G S d b 4 (le s') φ = φ - G S d b 4 (gt s') φ := fun s' => by unfold gt; rw [G_sub, G_one, sub_sub_cancel]
    rw [e1, e2] at h3 ⊢
    rw [sub_sub_sub_cancel_left] at h3 ⊢
    have h7 := norm_le_norm_add_norm_sub (G S d b 0 (1 - band (1 - 2 * r)) φ) (G S d b 4 (gt (1 - 2 * r)) φ)
    refine (norm_sub_le _ _).trans ?_
    linarith

end ThreePairings.Word

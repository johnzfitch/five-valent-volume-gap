/-
"Four Outer Spins at Fixed Differences", Section 2: the density of the image of the samples as the mean of the mixed derivative over the cell
plus the errors of the four links, and its bound.
-/
import HalfStrip.SamplingBound

namespace HalfStrip.Sampling

open MeasureTheory Set Filter Topology SquareRootGrowth SquareRootGrowth.Trial VolumeGap UniformGap

variable {F : ℝ × ℝ → ℝ} {closed : Prop} {δ X B M D Γ : ℝ} {c : Spins}

/-- The errors of the four links. -/
noncomputable def errs (F : ℝ × ℝ → ℝ) (c : Spins) (i l : ℕ) : ℝ :=
  (√(linkSq c.a c.m ((i : ℝ) + l + 1)) - c.a / 2) * cv F c.S (i + 1) (l + 1) +
    (√(linkSq c.a c.m ((i : ℝ) + l)) - c.a / 2) * cv F c.S i l
    - (√(linkSq c.b c.n ((c.S : ℝ) / 2 + i - l)) - c.a / 2) * cv F c.S i (l + 1)
    - (√(linkSq c.b c.n ((c.S : ℝ) / 2 + i - l + 1)) - c.a / 2) * cv F c.S (i + 1) l

/-- The mixed difference. -/
noncomputable def mixD (F : ℝ × ℝ → ℝ) (S i l : ℕ) : ℝ :=
  cv F S (i + 1) (l + 1) - cv F S (i + 1) l - cv F S i (l + 1) + cv F S i l

lemma zc_split (i l : ℕ) : zc F c i l = c.a / 2 * mixD F c.S i l + errs F c i l := by
  unfold zc errs mixD; ring

lemma a_pos (c : Spins) : 0 < c.a := by unfold Spins.a; positivity

/-- The density of the image. -/
lemma outV_eq (hF : Test F closed δ X B M) (hR : Reg c D δ X Γ) (hcl : c.S % 2 = 0 → closed) {i l : ℕ}
    (h : sit c.S 0 i l ∈ c.sites) : outV F c i l =
      √(c.Dsq (sit c.S 0 i l) * ar c.S i l) * (mixD F c.S i l / ar c.S i l + 2 * errs F c i l / (c.a * ar c.S i l)) := by
  have hl : l < mm c.S := by have := out_col h; unfold mm; omega
  have hA := ar_pos i hl
  have ha := a_pos c
  unfold outV
  rw [ite_eq_left h, finiteOp_xi h fun i' l' _ _ _ h4 h0 => (corner_nonzero hF hR hcl (h4.trans hl) h0).1, zc_split,
    Real.sqrt_mul (Dsq_pos h).le]
  have h1 := Real.sqrt_pos.2 hA
  have h2 := Real.mul_self_sqrt hA.le
  generalize √(ar c.S i l) = r at *
  rw [← h2]
  field_simp

/-- The four errors are bounded. -/
lemma errs_bd (hF : Test F closed δ X B M) (hR : Reg c D δ X Γ) (hcl : c.S % 2 = 0 → closed) {i l : ℕ}
    (hl : l < mm c.S) : |errs F c i l| ≤ 4 * (linkE D δ X Γ * B) := by
  have hX := hF.X1
  have hK := hR.K1
  have hca := hR.capa; have hcb := hR.capb
  have hm0 : 0 ≤ c.m := by unfold Spins.m; positivity
  have hn0 : 0 ≤ c.n := by unfold Spins.n; positivity
  have h0 : ∀ x y : ℝ, |x| ≤ linkE D δ X Γ → |y| ≤ B → |x * y| ≤ linkE D δ X Γ * B := fun x y hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have hE : 0 ≤ linkE D δ X Γ := by
    have hΓ : 0 < Γ := pos_of_mul_pos_left ((by positivity : 0 < kk c.S ^ 2).trans_le hR.up) (a_pos c).le
    have := hR.D0; unfold linkE; positivity
  have hB : 0 ≤ B := (abs_nonneg _).trans (cv_bd hF c.S 0 0)
  have zero : ∀ x y : ℝ, y = 0 → |x * y| ≤ linkE D δ X Γ * B := fun x y hy => by
    rw [hy, mul_zero, abs_zero]; exact mul_nonneg hE hB
  have lx : ∀ t, δ * kk c.S / 2 - 1 ≤ t → t ≤ (X + 2) * kk c.S → |√(linkSq c.a c.m t) - c.a / 2| ≤ linkE D δ X Γ :=
    fun t h1 h2 => link_bd hK hF.δ0 hR.D0 hm0 hR.m_le (by rw [sub_self, abs_zero]; exact hR.D0) hR.low (by linarith)
      (by linarith) hX hR.up hR.lo h1 h2
  have ly : ∀ t, δ * kk c.S / 2 - 1 ≤ t → t ≤ (X + 2) * kk c.S → |√(linkSq c.b c.n t) - c.a / 2| ≤ linkE D δ X Γ :=
    fun t h1 h2 => link_bd hK hF.δ0 hR.D0 hn0 hR.n_le hR.ab hR.low (by linarith)
      (by linarith) hX hR.up hR.lo h1 h2
  have k1 : |(√(linkSq c.a c.m ((i : ℝ) + l + 1)) - c.a / 2) * cv F c.S (i + 1) (l + 1)| ≤ linkE D δ X Γ * B := by
    by_cases h : cv F c.S (i + 1) (l + 1) = 0
    · exact zero _ _ h
    · obtain ⟨-, ⟨p1, p2⟩, -⟩ := corner_nonzero hF hR hcl hl h
      push_cast at p1 p2
      exact h0 _ _ (lx _ (by linarith) (by linarith)) (cv_bd hF _ _ _)
  have k2 : |(√(linkSq c.a c.m ((i : ℝ) + l)) - c.a / 2) * cv F c.S i l| ≤ linkE D δ X Γ * B := by
    by_cases h : cv F c.S i l = 0
    · exact zero _ _ h
    · obtain ⟨-, ⟨p1, p2⟩, -⟩ := corner_nonzero hF hR hcl hl.le h
      exact h0 _ _ (lx _ (by linarith) (by linarith)) (cv_bd hF _ _ _)
  have k3 : |(√(linkSq c.b c.n ((c.S : ℝ) / 2 + i - l)) - c.a / 2) * cv F c.S i (l + 1)| ≤ linkE D δ X Γ * B := by
    by_cases h : cv F c.S i (l + 1) = 0
    · exact zero _ _ h
    · obtain ⟨-, -, p1, p2⟩ := corner_nonzero hF hR hcl hl h
      push_cast at p1 p2
      exact h0 _ _ (ly _ (by linarith) (by linarith)) (cv_bd hF _ _ _)
  have k4 : |(√(linkSq c.b c.n ((c.S : ℝ) / 2 + i - l + 1)) - c.a / 2) * cv F c.S (i + 1) l| ≤ linkE D δ X Γ * B := by
    by_cases h : cv F c.S (i + 1) l = 0
    · exact zero _ _ h
    · obtain ⟨-, -, p1, p2⟩ := corner_nonzero hF hR hcl hl.le h
      push_cast at p1 p2
      exact h0 _ _ (ly _ (by linarith) (by linarith)) (cv_bd hF _ _ _)
  unfold errs
  have q1 := abs_le.1 k1; have q2 := abs_le.1 k2; have q3 := abs_le.1 k3; have q4 := abs_le.1 k4
  rw [abs_le]; constructor <;> linarith

/-- The mixed difference is the mixed derivative at a point of the cell times the area. -/
lemma mixD_mvt (hF : ContDiff ℝ 2 F) {S i l : ℕ} (hl : l < mm S) : ∃ z : ℝ × ℝ,
    z.1 ∈ Ioo (rs (kk S) i) (rs (kk S) (i + 1)) ∧ z.2 ∈ Ioo (Trial.mt (mm S) l) (Trial.mt (mm S) (l + 1)) ∧
      mixD F S i l = trialST F z.1 z.2 * ar S i l := by
  obtain ⟨ξ, hξ, η, hη, e⟩ := mixed_mvt hF (rs_lt (kk_pos S) i) (mt_lt (mm_pos S) hl)
  exact ⟨(ξ, η), hξ, hη, e⟩

/-- The bound for the density of the images. -/
noncomputable def outE (D δ X B M Γ : ℝ) : ℝ :=
  √(4 * (X + 1) * Real.pi ^ 2) * (M + 2 * (4 * (linkE D δ X Γ * B)) * (2 * (X + 1) * Γ))

lemma outV_bd (hF : Test F closed δ X B M) (hR : Reg c D δ X Γ) (hcl : c.S % 2 = 0 → closed) {i l : ℕ}
    (hX : Real.cosh (rs (kk c.S) i) ≤ X) : |outV F c i l| ≤ outE D δ X B M Γ := by
  have hX1 := hF.X1
  have hK := hR.K1
  have hK0 := kk_pos c.S
  have ha := a_pos c
  have hΓ : 0 < Γ := pos_of_mul_pos_left ((by positivity : 0 < kk c.S ^ 2).trans_le hR.up) ha.le
  have hE : 0 ≤ 4 * (linkE D δ X Γ * B) := (abs_nonneg _).trans (errs_bd hF hR hcl (i := 0) (mm_pos c.S))
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF.bd2 0 0 le_rfl (by rw [Real.cosh_zero]; linarith) le_rfl Real.pi_pos.le)
  have hout : 0 ≤ outE D δ X B M Γ := by unfold outE; positivity
  by_cases h : sit c.S 0 i l ∈ c.sites
  swap
  · unfold outV; rw [ite_eq_right h, abs_zero]; exact hout
  have hl : l < mm c.S := by have := out_col h; unfold mm; omega
  have hA := ar_pos i hl
  have hX' := hX
  rw [cosh_rs hK0] at hX'
  have hi : 2 * (i : ℝ) ≤ (X - 1) * kk c.S := by
    have : 2 * (i : ℝ) / kk c.S ≤ X - 1 := by linarith
    rwa [div_le_iff₀ hK0] at this
  have hi1 : (i : ℝ) + 1 ≤ X * kk c.S := by nlinarith
  rw [outV_eq hF hR hcl h, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  unfold outE
  refine mul_le_mul (Real.sqrt_le_sqrt (out_le (out_col h) (by linarith) (by linarith))) ?_ (abs_nonneg _) (Real.sqrt_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · obtain ⟨z, h1, h2, e⟩ := mixD_mvt hF.smooth (i := i) hl
    rw [e, mul_div_cancel_right₀ _ hA.ne']
    refine hF.bd2 _ _ ((rs_nonneg hK0 i).trans h1.1.le) ?_ ((mt_mem _ l).1.trans h2.1.le) (h2.2.le.trans (mt_mem _ (l + 1)).2)
    have h3 := cosh_rs_step hK0 i
    have h4 : Real.cosh z.1 ≤ Real.cosh (rs (kk c.S) (i + 1)) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg ((rs_nonneg hK0 i).trans h1.1.le), abs_of_nonneg (rs_nonneg hK0 _)]; exact h1.2.le
    have h5 : 2 / kk c.S ≤ 2 := div_le_self two_pos.le hK
    linarith
  · have h1 := ar_ge (i := i) hl
    have hm := (kk_le c.S).2
    have hl' : (l : ℝ) + 1 ≤ mm c.S := by exact_mod_cast hl
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have h2 : 1 ≤ 2 * (X + 1) * kk c.S ^ 2 * ar c.S i l := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [one_pow]
      refine h1.trans ?_
      have h3 : ((l : ℝ) + 1) * (mm c.S - l) ≤ (2 * kk c.S) * (2 * kk c.S) := by
        refine mul_le_mul ?_ ?_ ?_ ?_ <;> linarith
      have h4 : ((i : ℝ) + 1) * (kk c.S + i + 1) ≤ ((X + 1) * kk c.S) * ((X + 1) * kk c.S) := by
        refine mul_le_mul ?_ ?_ ?_ ?_ <;> nlinarith
      calc _ ≤ ar c.S i l ^ 2 * (((X + 1) * kk c.S) * ((X + 1) * kk c.S) * ((2 * kk c.S) * (2 * kk c.S))) := by
            have : 0 ≤ ((l : ℝ) + 1) * (mm c.S - l) := mul_nonneg (by linarith) (by linarith)
            gcongr
        _ = _ := by ring
    have h5 : 1 / (c.a * ar c.S i l) ≤ 2 * (X + 1) * Γ := by
      rw [div_le_iff₀ (by positivity)]
      calc (1 : ℝ) ≤ 2 * (X + 1) * kk c.S ^ 2 * ar c.S i l := h2
        _ ≤ 2 * (X + 1) * (Γ * c.a) * ar c.S i l := by gcongr; exact hR.up
        _ = _ := by ring
    rw [div_eq_mul_one_div, abs_mul, abs_mul, abs_two, abs_of_pos (by positivity : 0 < 1 / (c.a * ar c.S i l))]
    have := errs_bd hF hR hcl (i := i) hl
    gcongr

/-- Beyond the support the image vanishes. -/
lemma outV_far (hF : Test F closed δ X B M) (hR : Reg c D δ X Γ) (hcl : c.S % 2 = 0 → closed) {i l : ℕ}
    (hX : X < Real.cosh (rs (kk c.S) i)) : outV F c i l = 0 := by
  by_cases h : sit c.S 0 i l ∈ c.sites
  · rw [outV_eq hF hR hcl h]
    unfold mixD errs
    rw [cv_far hF l hX le_rfl, cv_far hF (l + 1) hX le_rfl, cv_far hF l hX (Nat.le_succ i),
      cv_far hF (l + 1) hX (Nat.le_succ i)]
    simp
  · unfold outV; rw [ite_eq_right h]

/-- Beyond the support the samples vanish. -/
lemma srcV_far (hF : Test F closed δ X B M) {i l : ℕ} (hX : X < Real.cosh (rs (kk c.S) i)) : srcV F c i l = 0 := by
  by_cases h : sit c.S 1 i l ∈ c.sites
  · rw [srcV_eq h, cv_far hF (l + 1) hX (Nat.le_succ i)]; simp
  · unfold srcV; rw [ite_eq_right h]

end HalfStrip.Sampling

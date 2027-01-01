/-
"Four Outer Spins at Fixed Differences", Section 2: where a test function is not zero, the sources are in the grid and the links are `a/2` up
to a bounded error. So the densities of the samples and of their images are bounded.
-/
import HalfStrip.SamplingWeight
import SquareRootGrowth.DiamLevels

namespace HalfStrip.Sampling

open MeasureTheory Set Filter Topology SquareRootGrowth SquareRootGrowth.Trial VolumeGap UniformGap

/-- What is used of a test function: it lives on `cosh s ≤ X`, away from the two corners and off the walls with a trace; it and its mixed
derivative are bounded. -/
structure Test (F : ℝ × ℝ → ℝ) (closed : Prop) (δ X B M : ℝ) : Prop where
  smooth : ContDiff ℝ 2 F
  far : ∀ s t, 0 ≤ s → 0 ≤ t → t ≤ Real.pi → F (s, t) ≠ 0 → Real.cosh s ≤ X ∧ δ ≤ Real.cosh s - Real.cos t ∧
    δ ≤ Real.cosh s + Real.cos t ∧ s ≠ 0 ∧ t ≠ 0 ∧ (closed → t ≠ Real.pi)
  bd : ∀ s t, 0 ≤ s → 0 ≤ t → t ≤ Real.pi → |F (s, t)| ≤ B
  bd2 : ∀ s t, 0 ≤ s → Real.cosh s ≤ X + 2 → 0 ≤ t → t ≤ Real.pi → |trialST F s t| ≤ M
  δ0 : 0 < δ
  X1 : 1 ≤ X

/-- The spins are far enough in the sequence. -/
structure Reg (c : Spins) (D δ X Γ : ℝ) : Prop where
  par23 : (c.a₂ + c.a₃) % 2 = 0
  par : (c.S + c.a₂ + c.a₃ + c.a₄ + c.a₅) % 2 = 0
  D0 : 0 ≤ D
  m_le : c.m ≤ D
  n_le : c.n ≤ D
  ab : |c.a - c.b| ≤ D
  low : D + 3 ≤ δ * kk c.S / 2
  K1 : 1 ≤ kk c.S
  capa : (X + 2) * kk c.S + D + 4 ≤ c.a
  capb : (X + 2) * kk c.S + D + 4 ≤ c.b
  up : kk c.S ^ 2 ≤ Γ * c.a
  lo : c.a ≤ Γ * kk c.S ^ 2

variable {F : ℝ × ℝ → ℝ} {closed : Prop} {δ X B M D Γ : ℝ} {c : Spins}

/-- The indices and the labels at a corner where the function is not zero. -/
lemma corner_nonzero (hF : Test F closed δ X B M) (hR : Reg c D δ X Γ) (hcl : c.S % 2 = 0 → closed) {i l : ℕ}
    (hl : l ≤ mm c.S) (h : cv F c.S i l ≠ 0) : csrc c.S i l ∈ c.sites ∧
      (δ * kk c.S / 2 ≤ (i : ℝ) + l ∧ (i : ℝ) + l ≤ (X + 1) * kk c.S) ∧
      (δ * kk c.S / 2 - 1 ≤ (c.S : ℝ) / 2 + i - l ∧ (c.S : ℝ) / 2 + i - l ≤ (X + 1) * kk c.S) := by
  have hK := kk_pos c.S
  obtain ⟨m1, m2⟩ := kk_le c.S
  have hM : (0 : ℝ) < mm c.S := hK.trans_le m1
  have hl' : (l : ℝ) ≤ mm c.S := by exact_mod_cast hl
  have hS := kk_two c.S
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF.far _ _ (rs_nonneg hK i) (mt_mem _ l).1 (mt_mem _ l).2 h
  rw [cosh_rs hK] at h1 h2 h3
  rw [cos_mt (mm_pos _) hl] at h2 h3
  have hi0 : i ≠ 0 := fun h0 => h4 (by rw [h0, rs_zero])
  have hl0 : l ≠ 0 := fun h0 => h5 (by rw [h0, mt_zero])
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi0
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hl0
  have hcol : 2 * l ≤ c.S + 1 := by
    by_contra hc
    have he : l = mm c.S ∧ c.S % 2 = 0 := by unfold mm at hl ⊢; omega
    refine h6 (hcl he.2) ?_
    unfold Trial.mt; rw [he.1, mul_div_assoc, div_self hM.ne']; norm_num
  have hcol' : 2 * (l : ℝ) ≤ c.S + 1 := by exact_mod_cast hcol
  -- the estimates in the indices
  have a1 : 2 * (i : ℝ) ≤ (X - 1) * kk c.S := by
    have : 2 * (i : ℝ) / kk c.S ≤ X - 1 := by linarith
    rwa [div_le_iff₀ hK] at this
  have b1 : 2 * (l : ℝ) / mm c.S ≤ 2 * l / kk c.S := by gcongr
  have a2 : δ * kk c.S ≤ 2 * i + 2 * l := by
    have : δ ≤ (2 * i + 2 * l) / kk c.S := by rw [add_div]; linarith
    rwa [le_div_iff₀ hK] at this
  have b2 : 2 * ((mm c.S : ℝ) - l) / mm c.S ≤ 2 * (mm c.S - l) / kk c.S := by
    have : 0 ≤ 2 * ((mm c.S : ℝ) - l) := by linarith
    gcongr
  have b3 : 2 * ((mm c.S : ℝ) - l) / mm c.S = 2 - 2 * l / mm c.S := by field_simp
  have a3 : δ * kk c.S ≤ 2 * i + 2 * (mm c.S - l) := by
    have : δ ≤ (2 * i + 2 * (mm c.S - l)) / kk c.S := by rw [add_div]; linarith
    rwa [le_div_iff₀ hK] at this
  have hlow := hR.low
  have hX := hF.X1
  have e1 : δ * kk c.S / 2 ≤ (i : ℝ) + l := by linarith
  have e2 : (i : ℝ) + l ≤ (X + 1) * kk c.S := by nlinarith
  have e3 : δ * kk c.S / 2 - 1 ≤ (c.S : ℝ) / 2 + i - l := by linarith
  have e4 : (c.S : ℝ) / 2 + i - l ≤ (X + 1) * kk c.S := by nlinarith
  refine ⟨mem_gridSite.2 ?_, ⟨e1, e2⟩, ⟨e3, e4⟩⟩
  have hD := hR.D0
  have g1 := hR.m_le; have g2 := hR.n_le; have g3 := hR.capa; have g4 := hR.capb
  unfold Spins.m at g1; unfold Spins.n at g2; unfold Spins.a at g3; unfold Spins.b at g4
  have g1' := abs_le.1 (show |(c.a₂ : ℝ) - c.a₃| ≤ 2 * D by linarith)
  have g2' := abs_le.1 (show |(c.a₄ : ℝ) - c.a₅| ≤ 2 * D by linarith)
  have p1 := hR.par23; have p2 := hR.par
  have q1 : (c.a₂ : ℤ) - c.a₃ ≤ 2 * i + 2 * l - 2 := by
    exact_mod_cast (show (c.a₂ : ℝ) - c.a₃ ≤ 2 * i + 2 * l - 2 by linarith)
  have q2 : (c.a₃ : ℤ) - c.a₂ ≤ 2 * i + 2 * l - 2 := by
    exact_mod_cast (show (c.a₃ : ℝ) - c.a₂ ≤ 2 * i + 2 * l - 2 by linarith)
  have q3 : (2 : ℤ) * i + 2 * l - 2 ≤ c.a₂ + c.a₃ := by
    exact_mod_cast (show (2 : ℝ) * i + 2 * l - 2 ≤ c.a₂ + c.a₃ by nlinarith)
  have q4 : (c.a₄ : ℤ) - c.a₅ ≤ c.S + 2 * i - 2 * l := by
    exact_mod_cast (show (c.a₄ : ℝ) - c.a₅ ≤ c.S + 2 * i - 2 * l by linarith)
  have q5 : (c.a₅ : ℤ) - c.a₄ ≤ c.S + 2 * i - 2 * l := by
    exact_mod_cast (show (c.a₅ : ℝ) - c.a₄ ≤ c.S + 2 * i - 2 * l by linarith)
  have q6 : (c.S : ℤ) + 2 * i - 2 * l ≤ c.a₄ + c.a₅ := by
    exact_mod_cast (show (c.S : ℝ) + 2 * i - 2 * l ≤ c.a₄ + c.a₅ by nlinarith)
  simp only [csrc]
  refine ⟨⟨q1, q2, q3, ?_⟩, ⟨q4, q5, q6, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The bound for the error of a link. -/
noncomputable def linkE (D δ X Γ : ℝ) : ℝ := 2 * Γ * (X + 2) ^ 2 + 32 * Γ * (D ^ 2 + 1) / δ ^ 2 + D / 2

/-- A link at a label of order `K` is `a/2` up to a bounded error. -/
lemma link_bd {a b n t K : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ) (hD : 0 ≤ D) (hn : 0 ≤ n) (hnD : n ≤ D) (hab : |a - b| ≤ D)
    (hlow : D + 3 ≤ δ * K / 2) (hcapa : (X + 2) * K + D ≤ a) (hcap : (X + 2) * K + D ≤ b) (hX : 1 ≤ X) (hup : K ^ 2 ≤ Γ * a)
    (hlo : a ≤ Γ * K ^ 2) (h1 : δ * K / 2 - 1 ≤ t) (h2 : t ≤ (X + 2) * K) :
    |√(linkSq b n t) - a / 2| ≤ linkE D δ X Γ := by
  have hXK : 0 < (X + 2) * K := by positivity
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  have hab' := abs_le.1 hab
  have hΓ : 0 < Γ := pos_of_mul_pos_left ((by positivity : 0 < K ^ 2).trans_le hup) ha.le
  have ht : δ * K / 4 ≤ t := by linarith
  have h := Diam.lk_dev (E := D ^ 2) hn (pow_le_pow_left₀ hn hnD 2) (b := b) (t := t) (by linarith) (by linarith) (by linarith)
  have e1 : t ^ 2 / b ≤ 2 * Γ * (X + 2) ^ 2 := by
    rw [div_le_iff₀ hb]
    calc t ^ 2 ≤ ((X + 2) * K) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      _ = (X + 2) ^ 2 * K ^ 2 := by ring
      _ ≤ (X + 2) ^ 2 * (Γ * (2 * b)) := by gcongr; exact hup.trans (by gcongr; linarith)
      _ = _ := by ring
  have e2 : (D ^ 2 + 1) * b / t ^ 2 ≤ 32 * Γ * (D ^ 2 + 1) / δ ^ 2 := by
    have h3 : (δ * K / 4) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht 2
    rw [div_le_div_iff₀ (by nlinarith [show 0 < δ * K / 4 by positivity]) (by positivity)]
    calc (D ^ 2 + 1) * b * δ ^ 2 ≤ (D ^ 2 + 1) * (2 * (Γ * K ^ 2)) * δ ^ 2 := by gcongr; linarith
      _ = 32 * Γ * (D ^ 2 + 1) * (δ * K / 4) ^ 2 := by ring
      _ ≤ _ := by gcongr
  unfold linkE
  have h' := abs_le.1 h
  rw [abs_le]; constructor <;> linarith

/-- The density of the samples. -/
noncomputable def srcV (F : ℝ × ℝ → ℝ) (c : Spins) (i l : ℕ) : ℝ :=
  if sit c.S 1 i l ∈ c.sites then xi F c (sit c.S 1 i l) / √(ar c.S i l) else 0
/-- The density of the images. -/
noncomputable def outV (F : ℝ × ℝ → ℝ) (c : Spins) (i l : ℕ) : ℝ :=
  if sit c.S 0 i l ∈ c.sites then finiteOp c.S c.a₂ c.a₃ c.a₄ c.a₅ (xi F c) (sit c.S 0 i l) / √(ar c.S i l) else 0

lemma srcV_eq {i l : ℕ} (h : sit c.S 1 i l ∈ c.sites) :
    srcV F c i l = 2 * cv F c.S (i + 1) (l + 1) / √(c.Dsq (sit c.S 1 i l) * ar c.S i l) := by
  unfold srcV xi
  rw [ite_eq_left h, (sit_index le_rfl).1, (sit_index le_rfl).2.1, Real.sqrt_mul (Dsq_pos h).le, div_div]

lemma cv_bd (hF : Test F closed δ X B M) (S i l : ℕ) : |cv F S i l| ≤ B :=
  hF.bd _ _ (rs_nonneg (kk_pos S) i) (mt_mem _ l).1 (mt_mem _ l).2

/-- Beyond the support all corners vanish. -/
lemma cv_far (hF : Test F closed δ X B M) {S i i' : ℕ} (l : ℕ) (h : X < Real.cosh (rs (kk S) i)) (hi : i ≤ i') : cv F S i' l = 0 := by
  by_contra h0
  have h1 := (hF.far _ _ (rs_nonneg (kk_pos S) i') (mt_mem _ l).1 (mt_mem _ l).2 h0).1
  have hK := kk_pos S
  rw [cosh_rs hK] at h h1
  have : 2 * (i : ℝ) / kk S ≤ 2 * i' / kk S := by gcongr
  linarith

/-- The bound for the density of the samples. -/
lemma srcV_bd (hF : Test F closed δ X B M) {i l : ℕ} : |srcV F c i l| ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (cv_bd hF c.S 0 0)
  by_cases h : sit c.S 1 i l ∈ c.sites
  · have h1 : 1 ≤ √(c.Dsq (sit c.S 1 i l) * ar c.S i l) := Real.one_le_sqrt.2 (src_ge (src_col h))
    rw [srcV_eq h, abs_div, abs_of_pos (by linarith : 0 < √(c.Dsq (sit c.S 1 i l) * ar c.S i l)), abs_mul, abs_two]
    have := cv_bd hF c.S (i + 1) (l + 1)
    exact (div_le_self (by positivity) h1).trans (by linarith)
  · unfold srcV; rw [ite_eq_right h, abs_zero]; positivity

end HalfStrip.Sampling

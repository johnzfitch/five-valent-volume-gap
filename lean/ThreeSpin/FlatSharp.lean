/-
Helper for Proposition 3.2 of "The Three-Spin Limit of the Five-Valent Volume Operator": the exceptional
case `B = C = 1`, `A = 1/2`, `|M| = 1/2`, where the squares of the nonzero eigenvalues of `2U_z` are
`10 ± 6√2`.
-/
import ThreeSpin.FlatSmall

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap

/-- The numbers that enter: the links of the five sites. The sign `M = ± 1` only reflects the picture. -/
lemma sharp_links {M : ℤ} (hM : M = 1 ∨ M = -1) :
    ∃ B : ℝ, B = √2 ∧ rayX 2 2 (2, 0) ^ 2 = 8 / 3 ∧ rayX 2 2 (4, 0) ^ 2 = 16 / 3 ∧
      rayX 2 2 (4, 0) * (√3 * B) = 4 * B ∧ rayX 2 2 (4, 2) = 2 ∧ rayX 2 2 (4, -2) = 2 ∧
      rayY 1 M (2, 2) = (if M = 1 then 0 else B) ∧ rayY 1 M (2, 0) = (if M = 1 then B else 0) ∧
      rayY 1 M (4, 2) = (if M = 1 then 0 else √3 * B) ∧ rayY 1 M (4, 0) = (if M = 1 then √3 * B else 0) ∧
      (√3 * B) ^ 2 = 6 ∧ B ^ 2 = 2 := by
  obtain ⟨l1, l2, l3, l4⟩ := links_two
  obtain ⟨l5, l6⟩ := links_rayY (a := 1) (M := M)
  have s3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have s2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have l2' : rayX 2 2 (4, 0) ^ 2 = 16 / 3 := by
    have : (rayX 2 2 (4, 0) * √3) ^ 2 = 16 := by rw [l2]; norm_num
    rw [mul_pow, s3] at this; linarith
  have y2 : rayY 1 M (2, 2) = if M = 1 then 0 else √2 := by
    rcases hM with rfl | rfl <;> unfold rayY <;> norm_num
  have y0 : rayY 1 M (2, 0) = if M = 1 then √2 else 0 := by
    rcases hM with rfl | rfl <;> unfold rayY <;> norm_num
  refine ⟨√2, rfl, l1, l2', by rw [← mul_assoc, l2], l3, l4, y2, y0, ?_, ?_, by
    rw [mul_pow, s3, s2]; norm_num, s2⟩
  · rw [l5, y2]; split_ifs <;> simp
  · rw [l6, y0]; split_ifs <;> simp

/-- The eigenvalues in the exceptional case. -/
theorem sharp_sq {M : ℤ} (hM : |M| = 1) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix 2 2 1 M)) μ) (h0 : μ ≠ 0) : (10 - μ ^ 2) ^ 2 = 72 := by
  have hM' : M = 1 ∨ M = -1 := by rcases abs_cases M with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  obtain ⟨x, hx0, hx, hxx⟩ := exists_class_vector (col := rayCol) rayMatrix_eq_zero_of_col hμ h0
  -- the vector is carried by two sites
  have hs : ∀ p, rayExt x p ≠ 0 → p = (2, 0) ∨ p = (4, -2 * M) := fun p h => by
    have h1 := (mem_filter.1 (rayExt_source hx h)).1
    rw [mem_raySite] at h1
    rcases support_two hx h with rfl | rfl | rfl
    · exact Or.inl rfl
    all_goals
      right
      dsimp only at h1
      push_cast at h1
      rcases hM' with rfl | rfl <;> first | rfl | (exfalso; omega)
  have hne0 : rayExt x (2, 0) ≠ 0 ∨ rayExt x (4, -2 * M) ≠ 0 := by
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hx0
    rw [Pi.zero_apply, ← rayExt_of_mem x p.2] at hp
    rcases hs p.1 hp with h | h <;> rw [h] at hp <;> tauto
  have z : ∀ p, p ≠ (2, 0) → p ≠ (4, -2 * M) → rayExt x p = 0 := fun p h1 h2 => by
    by_contra h; have := hs p h; tauto
  have key : ∀ p, linkOp (rayX 2 2) (rayY 1 M) (linkOp (rayX 2 2) (rayY 1 M) (rayExt x)) p =
      μ ^ 2 * rayExt x p := fun p => by
    rw [← rayExt_mulVec (by norm_num), ← rayExt_mulVec (by norm_num), hxx]
    by_cases h : p ∈ raySite 2 2 1 M
    · rw [rayExt_of_mem _ h, rayExt_of_mem _ h]; rfl
    · rw [rayExt_of_notMem _ h, rayExt_of_notMem _ h, mul_zero]
  have k1 := key (2, 0)
  have k2 := key (4, -2 * M)
  obtain ⟨B, -, l1, l2, l3, l4, l5, y1, y2, y3, y4, s1, s2⟩ := sharp_links hM'
  have x6 : ∀ g : ℤ, rayX 2 2 (6, g) = 0 := fun g => by unfold rayX pairLinkSq; norm_num
  have fin : ∀ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) → 10 * u + 6 * B * v = μ ^ 2 * u →
      6 * B * u + 10 * v = μ ^ 2 * v → (10 - μ ^ 2) ^ 2 = 72 := by
    intro u v h e1 e2
    have hu : ((10 - μ ^ 2) ^ 2 - 72) * u = 0 := by
      linear_combination (10 - μ ^ 2) * e1 - 6 * B * e2 + 36 * u * s2
    have hv : ((10 - μ ^ 2) ^ 2 - 72) * v = 0 := by
      linear_combination (10 - μ ^ 2) * e2 - 6 * B * e1 + 36 * v * s2
    rcases h with h | h
    · linarith [(mul_eq_zero.1 hu).resolve_right h]
    · linarith [(mul_eq_zero.1 hv).resolve_right h]
  rcases hM' with rfl | rfl
  · have y5 : rayY 1 1 (4, -2) = 0 := by unfold rayY; norm_num
    norm_num at y1 y2 y3 y4 k1 k2 hne0
    simp only [linkOp] at k1 k2
    norm_num [x6, y1, y2, y3, y4, y5, l4, l5] at k1 k2
    simp only [z (0, 2) (by decide) (by decide), z (0, -2) (by decide) (by decide),
      z (-2, 0) (by decide) (by decide),
      z (2, -4) (by decide) (by decide)] at k1 k2
    refine fin _ _ hne0 ?_ ?_
    · linear_combination k1 - rayExt x (2, 0) * (l1 + l2 + s2) - rayExt x (4, -2) * l3
    · linear_combination k2 - rayExt x (4, -2) * s1 - rayExt x (2, 0) * l3
  · have y5 : rayY 1 (-1) (4, 4) = 0 := by unfold rayY; norm_num
    norm_num at y1 y2 y3 y4 k1 k2 hne0
    simp only [linkOp] at k1 k2
    norm_num [x6, y1, y2, y3, y4, y5, l4, l5] at k1 k2
    simp only [z (0, 2) (by decide) (by decide), z (0, -2) (by decide) (by decide),
      z (-2, 0) (by decide) (by decide),
      z (2, 4) (by decide) (by decide)] at k1 k2
    refine fin _ _ hne0 ?_ ?_
    · linear_combination k1 - rayExt x (2, 0) * (l1 + l2 + s2) - rayExt x (4, 2) * l3
    · linear_combination k2 - rayExt x (4, 2) * s1 - rayExt x (2, 0) * l3

/-- The eigenvector of `2ν_*`. -/
theorem sharp_eigen {M : ℤ} (hM : |M| = 1) :
    HasEigenvalue (toLin' (rayMatrix 2 2 1 M)) (2 * slopeNu) := by
  have hM' : M = 1 ∨ M = -1 := by rcases abs_cases M with ⟨e, _⟩ | ⟨e, _⟩ <;> omega
  obtain ⟨B, hB, l1, l2, l3, l4, l5, y1, y2, y3, y4, s1, s2⟩ := sharp_links hM'
  obtain ⟨hν0, hν⟩ := slopeNu_facts
  rw [← hB] at hν
  generalize slopeNu = ν at *
  set W : ℤ × ℤ → ℝ := fun p => if p = (2, 0) then 2 * ν else if p = (4, -2 * M) then -(2 * ν) else
    if p = (0, 0) then rayX 2 2 (2, 0) else if p = (2, -2 * M) then B - 2 else
    if p = (4, 0) then rayX 2 2 (4, 0) - √3 * B else 0 with hW
  have hsite : ∀ p, p ∈ raySite 2 2 1 M ↔
      p = (2, 0) ∨ p = (4, -2 * M) ∨ p = (0, 0) ∨ p = (2, -2 * M) ∨ p = (4, 0) := fun p => by
    obtain ⟨p1, p2⟩ := p
    rw [mem_raySite]
    simp only [Prod.mk.injEq]
    push_cast
    rcases hM' with rfl | rfl <;> omega
  have hW0 : ∀ p, p ∉ raySite 2 2 1 M → W p = 0 := fun p hp => by
    rw [hsite] at hp
    push Not at hp
    simp only [hW]
    rw [ite_eq_right hp.1, ite_eq_right hp.2.1, ite_eq_right hp.2.2.1, ite_eq_right hp.2.2.2.1,
      ite_eq_right hp.2.2.2.2]
  have hext : rayExt (fun p : raySite 2 2 1 M => W p) = W := funext fun p => by
    by_cases h : p ∈ raySite 2 2 1 M
    · rw [rayExt_of_mem _ h]
    · rw [rayExt_of_notMem _ h, hW0 p h]
  refine hasEigenvalue_iff_mulVec.2 ⟨fun p => W p, fun h => ?_, funext fun p => ?_⟩
  · have h1 := congrFun h ⟨(2, 0), (hsite _).2 (Or.inl rfl)⟩
    simp only [hW, Pi.zero_apply, ite_true] at h1
    linarith
  rw [rayMatrix_mulVec, hext, Pi.smul_apply, smul_eq_mul]
  have x6 : ∀ g : ℤ, rayX 2 2 (6, g) = 0 := fun g => by unfold rayX pairLinkSq; norm_num
  obtain ⟨p, hp⟩ := p
  dsimp only
  rw [hsite] at hp
  rcases hM' with rfl | rfl
  · norm_num at y1 y2 y3 y4 hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [linkOp, hW] <;>
      norm_num [x6, y1, y2, y3, y4, l4, l5]
    · linear_combination l1 + l2 - l3 + s2 - 4 * hν
    · linear_combination l3 - s1 + 4 * hν
    all_goals ring
  · norm_num at y1 y2 y3 y4 hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp only [linkOp, hW] <;>
      norm_num [x6, y1, y2, y3, y4, l4, l5]
    · linear_combination l1 + l2 - l3 + s2 - 4 * hν
    · linear_combination l3 - s1 + 4 * hν
    all_goals ring

end ThreeSpin

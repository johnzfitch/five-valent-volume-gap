/-
"Two Reflections at Fixed Common Spin", Appendix A, the outer spins `1/2, 1, 1, J + 1/2`: the nonzero spectrum of the
grid matrix with the doubled spins `(S; 2, 2, 1, S + 1)`. The grid has the five sites `(0, S)`, `(2, S)`, `(4, S)`,
`(2, S + 2)`, `(4, S + 2)`; for `S = 1` the site `(4, S)` is not in the grid and its two links vanish.
-/
import VolumeGap.Grid

namespace TwoReflections

open VolumeGap Matrix Finset Module.End

/-- Five sites, a plaquette with a tail, at a nonzero level. The links `x`, `f` may vanish. -/
lemma five_site_ne {μ e c f x y : ℝ} (hμ : μ ≠ 0) (hg : f * x + y * c ≠ 0) :
    (∃ A B C D E : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 ∨ E ≠ 0) ∧ x * D + f * B = μ * A ∧
      f * A + y * C = μ * B ∧ c * D + y * B = μ * C ∧ e * E + x * A + c * C = μ * D ∧
      e * D = μ * E) ↔
    (μ ^ 2 - (e ^ 2 + x ^ 2 + c ^ 2)) * (μ ^ 2 - (f ^ 2 + y ^ 2)) - (f * x + y * c) ^ 2 = 0 := by
  constructor
  · rintro ⟨A, B, C, D, E, hne, h1, h2, h3, h4, h5⟩
    have hB : (μ ^ 2 - (f ^ 2 + y ^ 2)) * B = (f * x + y * c) * D := by
      linear_combination -μ * h2 - f * h1 - y * h3
    have hD : (μ ^ 2 - (e ^ 2 + x ^ 2 + c ^ 2)) * D = (f * x + y * c) * B := by
      linear_combination -μ * h4 - e * h5 - x * h1 - c * h3
    by_contra hdet
    have hB0 : B = 0 := by
      refine (mul_eq_zero.1 (?_ : ((μ ^ 2 - (e ^ 2 + x ^ 2 + c ^ 2)) * (μ ^ 2 - (f ^ 2 + y ^ 2)) -
        (f * x + y * c) ^ 2) * B = 0)).resolve_left hdet
      linear_combination (μ ^ 2 - (e ^ 2 + x ^ 2 + c ^ 2)) * hB + (f * x + y * c) * hD
    have hD0 : D = 0 := by
      refine (mul_eq_zero.1 (?_ : ((μ ^ 2 - (e ^ 2 + x ^ 2 + c ^ 2)) * (μ ^ 2 - (f ^ 2 + y ^ 2)) -
        (f * x + y * c) ^ 2) * D = 0)).resolve_left hdet
      linear_combination (μ ^ 2 - (f ^ 2 + y ^ 2)) * hD + (f * x + y * c) * hB
    subst hB0 hD0
    have hA0 : A = 0 := by simpa [hμ] using h1.symm
    have hC0 : C = 0 := by simpa [hμ] using h3.symm
    have hE0 : E = 0 := by simpa [hμ] using h5.symm
    simp [hA0, hC0, hE0] at hne
  · intro hdet
    refine ⟨(x * (μ ^ 2 - (f ^ 2 + y ^ 2)) + f * (f * x + y * c)) / μ, f * x + y * c,
      (c * (μ ^ 2 - (f ^ 2 + y ^ 2)) + y * (f * x + y * c)) / μ, μ ^ 2 - (f ^ 2 + y ^ 2),
      e * (μ ^ 2 - (f ^ 2 + y ^ 2)) / μ, Or.inr (Or.inl hg), ?_, ?_, ?_, ?_, ?_⟩
    · field_simp
    · field_simp
      ring
    · field_simp
    · field_simp
      linear_combination -hdet
    · field_simp

section Links

variable (r : ℕ)

lemma plus_gridX_sq (p q : ℤ) (h : (p = 2 ∧ q = r + 1) ∨ (p = 4 ∧ q = r + 1) ∨ (p = 4 ∧ q = r + 3)) :
    0 ≤ 2 * gridX (r + 1) 2 2 (p, q) ∧ (2 * gridX (r + 1) 2 2 (p, q)) ^ 2 =
      4 * (pairLinkSq 2 2 (p / 2) * (gridF (((r : ℝ) + 1) / 2) ((p - q) / 2 - 1 / 2) *
        gridG (((r : ℝ) + 1) / 2) ((p + q) / 2))) := by
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have h1 : 0 ≤ pairLinkSq 2 2 (p / 2) := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num [pairLinkSq]
  have h2 : 0 ≤ gridF (((r : ℝ) + 1) / 2) ((p - q) / 2 - 1 / 2) *
      gridG (((r : ℝ) + 1) / 2) ((p + q) / 2) := by
    unfold gridF gridG
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> apply mul_nonneg <;> nlinarith
  unfold gridX
  push_cast
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
  norm_num

lemma plus_gridD_sq (p q : ℤ) (h : (p = 2 ∧ q = r + 3) ∨ (p = 4 ∧ q = r + 3)) :
    0 ≤ 2 * gridD (r + 1) 1 (r + 2) (p, q) ∧ (2 * gridD (r + 1) 1 (r + 2) (p, q)) ^ 2 =
      4 * (pairLinkSq 1 (r + 2) (q / 2) * (gridF (((r : ℝ) + 1) / 2) ((p - q) / 2 + 1 / 2) *
        gridG (((r : ℝ) + 1) / 2) ((p + q) / 2))) := by
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have h1 : 0 ≤ pairLinkSq 1 (r + 2) (q / 2) := by
    unfold pairLinkSq
    rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> push_cast <;>
      refine div_nonneg (mul_nonneg ?_ ?_) ?_ <;> nlinarith
  have h2 : 0 ≤ gridF (((r : ℝ) + 1) / 2) ((p - q) / 2 + 1 / 2) *
      gridG (((r : ℝ) + 1) / 2) ((p + q) / 2) := by
    unfold gridF gridG
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> apply mul_nonneg <;> nlinarith
  unfold gridD
  push_cast
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
  norm_num

lemma plus_sites {p : ℤ × ℤ} : p ∈ gridSite (r + 1) 2 2 1 (r + 2) ↔
    (p = (4, (r : ℤ) + 1) ∧ 1 ≤ r) ∨ p = (4, (r : ℤ) + 3) ∨ p = (2, (r : ℤ) + 3) ∨ p = (2, (r : ℤ) + 1) ∨
      p = (0, (r : ℤ) + 1) := by
  obtain ⟨b, c⟩ := p
  rw [mem_gridSite]
  simp only [Prod.mk.injEq]
  push_cast
  omega

end Links

/-- The nonzero spectrum of `8T` at `(S; 2, 2, 1, S + 1)`, `S = r + 1`: the squares are the roots of the
characteristic polynomial of the two-column Gram matrix. -/
theorem plus_family (r : ℕ) {μ : ℝ} (hμ : μ ≠ 0) :
    HasEigenvalue (toLin' (gridMatrix 2 2 (r + 1) 2 2 1 (r + 2))) μ ↔
      (μ ^ 2 - (32 * (r + 1) * (r + 3) / 3 + 64 * r * (r + 4) / 3 + 8 * (r + 1) * (r + 4))) *
        (μ ^ 2 - (24 * (r + 5) * r + 16 * (r + 1) * (r + 5))) -
          128 * (r + 4) * (r + 5) * (3 * r + 1) ^ 2 = 0 := by
  rw [hasEigenvalue_gridMatrix_iff]
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  obtain ⟨he, he2⟩ := plus_gridX_sq r 2 (r + 1) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hx, hx2⟩ := plus_gridX_sq r 4 (r + 1) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨hy, hy2⟩ := plus_gridX_sq r 4 (r + 3) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  obtain ⟨hc, hc2⟩ := plus_gridD_sq r 2 (r + 3) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hf, hf2⟩ := plus_gridD_sq r 4 (r + 3) (Or.inr ⟨rfl, rfl⟩)
  set e := 2 * gridX (r + 1) 2 2 (2, (r : ℤ) + 1) with hed
  set x := 2 * gridX (r + 1) 2 2 (4, (r : ℤ) + 1) with hxd
  set y := 2 * gridX (r + 1) 2 2 (4, (r : ℤ) + 3) with hyd
  set c := 2 * gridD (r + 1) 1 (r + 2) (2, (r : ℤ) + 3) with hcd
  set f := 2 * gridD (r + 1) 1 (r + 2) (4, (r : ℤ) + 3) with hfd
  have hr4 : (r : ℝ) + 4 ≠ 0 := by positivity
  have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
  have d1 : 4 * (((r : ℝ) + 3) / 2) ^ 2 - 1 = (r + 2) * (r + 4) := by ring
  unfold pairLinkSq gridF gridG at hx2 hy2 he2 hc2 hf2
  push_cast at hx2 hy2 he2 hc2 hf2
  have he3 : e ^ 2 = 32 * (r + 1) * (r + 3) / 3 := by rw [he2]; ring
  have hx3 : x ^ 2 = 64 * r * (r + 4) / 3 := by rw [hx2]; ring
  have hy3 : y ^ 2 = 16 * (r + 1) * (r + 5) := by rw [hy2]; ring
  have hc3 : c ^ 2 = 8 * (r + 1) * (r + 4) := by rw [hc2, d1]; field_simp; ring
  have hf3 : f ^ 2 = 24 * (r + 5) * r := by rw [hf2, d1]; field_simp; ring
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 128 * (r + 4) * (r + 5) by positivity)
  set s := √(128 * ((r : ℝ) + 4) * (r + 5)) with hsd
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hfx : f * x = 2 * r * s := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, hf3, hx3, mul_pow, hs]; ring
  have hyc : y * c = (r + 1) * s := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, hy3, hc3, mul_pow, hs]; ring
  have hg2 : (f * x + y * c) ^ 2 = 128 * (r + 4) * (r + 5) * (3 * r + 1) ^ 2 := by
    rw [hfx, hyc]; linear_combination (3 * (r : ℝ) + 1) ^ 2 * hs
  have hg : f * x + y * c ≠ 0 := fun h => by
    rw [h] at hg2
    have : (0 : ℝ) < 128 * (r + 4) * (r + 5) * (3 * r + 1) ^ 2 := by positivity
    linarith
  rw [← hg2, ← he3, ← hx3, ← hc3, ← hf3, ← hy3, ← five_site_ne hμ hg]
  have hzero : r = 0 → x = 0 ∧ f = 0 := fun h => by
    rw [h] at hx3 hf3
    exact ⟨by simpa using hx3, by simpa using hf3⟩
  have op : ∀ (v : ℤ × ℤ → ℝ) (b q : ℤ), gridOp 2 2 (r + 1) 2 2 1 (r + 2) v (b, q) =
      2 * gridX (r + 1) 2 2 (b + 2, q) * v (b + 2, q) + 2 * gridX (r + 1) 2 2 (b, q) * v (b - 2, q) +
        2 * gridD (r + 1) 1 (r + 2) (b, q + 2) * v (b, q + 2) +
        2 * gridD (r + 1) 1 (r + 2) (b, q) * v (b, q - 2) := fun v b q => by
    rw [gridOp_apply]; norm_num
  constructor
  · rintro ⟨v, hv0, ⟨p, hp⟩, hv⟩
    have hz : ∀ b q : ℤ, ¬((b = 4 ∧ q = r + 1) ∨ (b = 4 ∧ q = r + 3) ∨ (b = 2 ∧ q = r + 3) ∨
        (b = 2 ∧ q = r + 1) ∨ (b = 0 ∧ q = r + 1)) → v (b, q) = 0 := fun b q h =>
      hv0 _ (by rw [plus_sites]; simp only [Prod.mk.injEq]; tauto)
    refine ⟨v (4, r + 1), v (4, r + 3), v (2, r + 3), v (2, r + 1), v (0, r + 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2, h3, h4, h5⟩ := hcon
      by_cases hm : p ∈ gridSite (r + 1) 2 2 1 (r + 2)
      · rcases (plus_sites r).1 hm with ⟨rfl, -⟩ | rfl | rfl | rfl | rfl <;> contradiction
      · exact hp (hv0 p hm)
    · rcases Nat.eq_zero_or_pos r with h0 | h0
      · obtain ⟨h1, h2⟩ := hzero h0
        rw [h1, h2, hv0 (4, r + 1) (by rw [plus_sites]; simp only [Prod.mk.injEq]; omega)]
        ring
      have h := hv (4, r + 1) ((plus_sites r).2 (by simp; omega))
      rw [op, hz (4 + 2) _ (by omega), hz 4 (r + 1 - 2) (by omega),
        show (r : ℤ) + 1 + 2 = r + 3 by ring] at h
      norm_num at h
      rw [← h]
    · have h := hv (4, r + 3) ((plus_sites r).2 (by simp))
      rw [op, hz (4 + 2) _ (by omega), hz 4 (r + 3 + 2) (by omega),
        show (r : ℤ) + 3 - 2 = r + 1 by ring] at h
      norm_num at h
      rw [← h]; ring
    · have h := hv (2, r + 3) ((plus_sites r).2 (by simp))
      rw [op, hz (2 - 2) _ (by omega), hz 2 (r + 3 + 2) (by omega),
        show (r : ℤ) + 3 - 2 = r + 1 by ring] at h
      norm_num at h
      rw [← h]; ring
    · have h := hv (2, r + 1) ((plus_sites r).2 (by simp))
      rw [op, hz 2 (r + 1 - 2) (by omega), show (r : ℤ) + 1 + 2 = r + 3 by ring] at h
      norm_num at h
      rw [← h]; ring
    · have h := hv (0, r + 1) ((plus_sites r).2 (by simp))
      rw [op, hz (0 - 2) _ (by omega), hz 0 (r + 1 + 2) (by omega), hz 0 (r + 1 - 2) (by omega)] at h
      norm_num at h
      rw [← h]
  · rintro ⟨A, B, C, D, E, hne, h1, h2, h3, h4, h5⟩
    have hA : r = 0 → A = 0 := fun h => by
      obtain ⟨hx0, hf0⟩ := hzero h
      rw [hx0, hf0] at h1
      simpa [hμ] using h1.symm
    obtain ⟨v, hvd⟩ : ∃ v : ℤ × ℤ → ℝ, v = fun p => if p = (4, (r : ℤ) + 1) then A else
      if p = (4, (r : ℤ) + 3) then B else if p = (2, (r : ℤ) + 3) then C else
      if p = (2, (r : ℤ) + 1) then D else if p = (0, (r : ℤ) + 1) then E else 0 := ⟨_, rfl⟩
    have vA : v (4, (r : ℤ) + 1) = A := by simp [hvd]
    have vB : v (4, (r : ℤ) + 3) = B := by simp [hvd]
    have vC : v (2, (r : ℤ) + 3) = C := by simp [hvd]
    have vD : v (2, (r : ℤ) + 1) = D := by simp [hvd]
    have vE : v (0, (r : ℤ) + 1) = E := by simp [hvd]
    have hz : ∀ b q : ℤ, ¬((b = 4 ∧ q = r + 1) ∨ (b = 4 ∧ q = r + 3) ∨ (b = 2 ∧ q = r + 3) ∨
        (b = 2 ∧ q = r + 1) ∨ (b = 0 ∧ q = r + 1)) → v (b, q) = 0 := fun b q h => by
      rw [hvd]
      simp only [Prod.mk.injEq]
      split_ifs <;> first | rfl | omega
    refine ⟨v, fun p hp => ?_, ?_, ?_⟩
    · obtain ⟨b, q⟩ := p
      rw [plus_sites] at hp
      simp only [Prod.mk.injEq] at hp
      by_cases h : b = 4 ∧ q = r + 1
      · obtain ⟨rfl, rfl⟩ := h
        rw [vA]
        exact hA (by omega)
      · exact hz b q (by omega)
    · rcases hne with h | h | h | h | h
      exacts [⟨_, vA.trans_ne h⟩, ⟨_, vB.trans_ne h⟩, ⟨_, vC.trans_ne h⟩, ⟨_, vD.trans_ne h⟩,
        ⟨_, vE.trans_ne h⟩]
    · intro p hp
      rcases (plus_sites r).1 hp with ⟨rfl, -⟩ | rfl | rfl | rfl | rfl
      · rw [op, hz (4 + 2) _ (by omega), hz 4 (r + 1 - 2) (by omega),
          show (r : ℤ) + 1 + 2 = r + 3 by ring, show (4 : ℤ) - 2 = 2 by norm_num, vA, vB, vD, ← h1]
        ring
      · rw [op, hz (4 + 2) _ (by omega), hz 4 (r + 3 + 2) (by omega),
          show (r : ℤ) + 3 - 2 = r + 1 by ring, show (4 : ℤ) - 2 = 2 by norm_num, vA, vB, vC, ← h2]
        ring
      · rw [op, hz (2 - 2) _ (by omega), hz 2 (r + 3 + 2) (by omega),
          show (r : ℤ) + 3 - 2 = r + 1 by ring, show (2 : ℤ) + 2 = 4 by norm_num, vB, vC, vD, ← h3]
        ring
      · rw [op, hz 2 (r + 1 - 2) (by omega), show (r : ℤ) + 1 + 2 = r + 3 by ring,
          show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) - 2 = 0 by norm_num, vA, vC, vD, vE, ← h4]
        ring
      · rw [op, hz (0 - 2) _ (by omega), hz 0 (r + 1 + 2) (by omega), hz 0 (r + 1 - 2) (by omega),
          show (0 : ℤ) + 2 = 2 by norm_num, vD, vE, ← h5]
        ring

end TwoReflections

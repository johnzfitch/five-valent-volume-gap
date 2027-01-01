/-
"Two Reflections at Fixed Common Spin", Appendix A, the outer spins `1/2, 1, 1, 1/2` at `J = 1`: the grid is a star
with the centre `(2, 2)` and the three outer sites `(0, 2)`, `(2, 0)`, `(4, 2)`.
-/
import VolumeGap.Grid

namespace TwoReflections

open VolumeGap Matrix Finset Module.End

lemma star_sites {p : ℤ × ℤ} : p ∈ gridSite 2 2 2 1 1 ↔
    p = (2, 2) ∨ p = (0, 2) ∨ p = (2, 0) ∨ p = (4, 2) := by
  obtain ⟨b, c⟩ := p
  rw [mem_gridSite]
  simp only [Prod.mk.injEq]
  omega

/-- The nonzero spectrum of `8T` at `(2; 2, 2, 1, 1)` is `±√224`. -/
theorem star_family {μ : ℝ} (hμ : μ ≠ 0) :
    HasEigenvalue (toLin' (gridMatrix 2 2 2 2 2 1 1)) μ ↔ μ ^ 2 = 224 := by
  rw [hasEigenvalue_gridMatrix_iff]
  have ha : (2 * gridX 2 2 2 (2, 2)) ^ 2 = 256 / 3 := by
    unfold gridX pairLinkSq gridF gridG
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hb : (2 * gridX 2 2 2 (4, 2)) ^ 2 = 320 / 3 := by
    unfold gridX pairLinkSq gridF gridG
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  have hc : (2 * gridD 2 1 1 (2, 2)) ^ 2 = 32 := by
    unfold gridD pairLinkSq gridF gridG
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
  set a := 2 * gridX 2 2 2 (2, 2) with had
  set b := 2 * gridX 2 2 2 (4, 2) with hbd
  set c := 2 * gridD 2 1 1 (2, 2) with hcd
  have op : ∀ (v : ℤ × ℤ → ℝ) (p q : ℤ), gridOp 2 2 2 2 2 1 1 v (p, q) =
      2 * gridX 2 2 2 (p + 2, q) * v (p + 2, q) + 2 * gridX 2 2 2 (p, q) * v (p - 2, q) +
        2 * gridD 2 1 1 (p, q + 2) * v (p, q + 2) + 2 * gridD 2 1 1 (p, q) * v (p, q - 2) := fun v p q => by
    rw [gridOp_apply]; norm_num
  constructor
  · rintro ⟨v, hv0, ⟨p, hp⟩, hv⟩
    have hz : ∀ p q : ℤ, ¬((p = 2 ∧ q = 2) ∨ (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 4 ∧ q = 2)) →
        v (p, q) = 0 := fun p q h => hv0 _ (by rw [star_sites]; simpa only [Prod.mk.injEq] using h)
    have h1 : b * v (4, 2) + a * v (0, 2) + c * v (2, 0) = μ * v (2, 2) := by
      have h := hv (2, 2) (star_sites.2 (by simp))
      rw [op, hz 2 (2 + 2) (by omega)] at h
      norm_num at h
      rw [← h]
    have h2 : a * v (2, 2) = μ * v (0, 2) := by
      have h := hv (0, 2) (star_sites.2 (by simp))
      rw [op, hz (0 - 2) _ (by omega), hz 0 (2 + 2) (by omega), hz 0 (2 - 2) (by omega)] at h
      norm_num at h
      rw [← h]
    have h3 : c * v (2, 2) = μ * v (2, 0) := by
      have h := hv (2, 0) (star_sites.2 (by simp))
      rw [op, hz (2 + 2) _ (by omega), hz (2 - 2) _ (by omega), hz 2 (0 - 2) (by omega)] at h
      norm_num at h
      rw [← h]
    have h4 : b * v (2, 2) = μ * v (4, 2) := by
      have h := hv (4, 2) (star_sites.2 (by simp))
      rw [op, hz (4 + 2) _ (by omega), hz 4 (2 + 2) (by omega), hz 4 (2 - 2) (by omega)] at h
      norm_num at h
      rw [← h]
    have hm : (μ ^ 2 - 224) * v (2, 2) = 0 := by
      linear_combination -μ * h1 - a * h2 - c * h3 - b * h4 + v (2, 2) * (ha + hb + hc)
    rcases mul_eq_zero.1 hm with h | h
    · linarith
    · exfalso
      rw [h, mul_zero] at h2 h3 h4
      have e2 := (mul_eq_zero.1 h2.symm).resolve_left hμ
      have e3 := (mul_eq_zero.1 h3.symm).resolve_left hμ
      have e4 := (mul_eq_zero.1 h4.symm).resolve_left hμ
      by_cases hm : p ∈ gridSite 2 2 2 1 1
      · rcases star_sites.1 hm with rfl | rfl | rfl | rfl <;> contradiction
      · exact hp (hv0 p hm)
  · intro h
    obtain ⟨v, hvd⟩ : ∃ v : ℤ × ℤ → ℝ, v = fun p => if p = (2, 2) then μ else
      if p = (0, 2) then a else if p = (2, 0) then c else if p = (4, 2) then b else 0 := ⟨_, rfl⟩
    have vA : v (2, 2) = μ := by simp [hvd]
    have vB : v (0, 2) = a := by simp [hvd]
    have vC : v (2, 0) = c := by simp [hvd]
    have vD : v (4, 2) = b := by simp [hvd]
    have hz : ∀ p q : ℤ, ¬((p = 2 ∧ q = 2) ∨ (p = 0 ∧ q = 2) ∨ (p = 2 ∧ q = 0) ∨ (p = 4 ∧ q = 2)) →
        v (p, q) = 0 := fun p q h => by
      rw [hvd]
      simp only [Prod.mk.injEq]
      split_ifs <;> first | rfl | omega
    refine ⟨v, fun p hp => hz p.1 p.2 fun h => hp (star_sites.2 ?_), ⟨(2, 2), by rwa [vA]⟩, ?_⟩
    · simpa only [Prod.ext_iff] using h
    · intro p hp
      rcases star_sites.1 hp with rfl | rfl | rfl | rfl
      · rw [op, hz 2 (2 + 2) (by omega), show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) - 2 = 0 by norm_num,
          vA, vB, vC, vD]
        linear_combination ha + hb + hc - h
      · rw [op, hz (0 - 2) _ (by omega), hz 0 (2 + 2) (by omega), hz 0 (2 - 2) (by omega),
          show (0 : ℤ) + 2 = 2 by norm_num, vA, vB]
        ring
      · rw [op, hz (2 + 2) _ (by omega), hz (2 - 2) _ (by omega), hz 2 (0 - 2) (by omega),
          show (0 : ℤ) + 2 = 2 by norm_num, vA, vC]
        ring
      · rw [op, hz (4 + 2) _ (by omega), hz 4 (2 + 2) (by omega), hz 4 (2 - 2) (by omega),
          show (4 : ℤ) - 2 = 2 by norm_num, vA, vD]
        ring

end TwoReflections

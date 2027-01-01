/-
The forward half of "Completeness of Separation": the operator `Q` on samples of a smooth function is the operator `dOp`.
-/
import Separation.ConsOp
import Separation.Grid
import UniformGap.Diagonal

namespace Separation.Cons

open Finset VolumeGap HalfStrip HalfStrip.Sampling Separation.Grid ConservedQuantity UniformGap

/-- The first coordinate of a site. -/
noncomputable def cX (S : ℕ) (p : ℤ × ℤ) : ℝ := (((p.1 : ℝ) + p.2) / 2 + 1) / kk S
/-- The second coordinate of a site. -/
noncomputable def cY (S : ℕ) (p : ℤ × ℤ) : ℝ := (((p.2 : ℝ) - p.1) / 2) / kk S

/-- The samples of a function. -/
noncomputable def samp (S : ℕ) (ψ : ℝ × ℝ → ℝ) (p : ℤ × ℤ) : ℝ := 2 / kk S * ψ (cX S p, cY S p)

/-- Half the difference of two spins. -/
noncomputable def hd (o₂ o₃ : ℕ) : ℝ := |(o₂ : ℝ) - o₃| / 2

variable {S o₂ o₃ o₄ o₅ : ℕ}

lemma casR_kk (S : ℕ) : casR S = kk S ^ 2 - 1 / 4 := by unfold casR kk; ring

lemma casR_ca (o₂ o₃ : ℕ) : casR o₂ + casR o₃ = ca (pairSum o₂ o₃) (hd o₂ o₃) - 1 / 4 := by
  unfold casR ca pairSum hd; rw [div_pow, sq_abs]; ring

lemma pl_eq (o₂ o₃ : ℕ) (l : ℝ) : pairLinkSq o₂ o₃ l = linkSq (pairSum o₂ o₃) (hd o₂ o₃) l := pairLinkSq_eq_linkSq _ _ _

/-- The link that changes `X`. -/
lemma same_eq (p : ℤ × ℤ) {X Y : ℝ} (hX : X = ((p.1 : ℝ) + p.2) / 2 / kk S) (hY : Y = cY S p) :
    8 / pairSum o₂ o₃ ^ 2 * linkSame S o₂ o₃ o₄ o₅ p = vS (kk S) (pairSum o₂ o₃) (pairSum o₄ o₅) (hd o₂ o₃) (hd o₄ o₅) X Y := by
  have hK := kk_pos S
  unfold linkSame vS lk
  rw [pl_eq, pl_eq, casR_kk, show kk S * (X - Y) / 2 = p.1 / 2 by rw [hX, hY, cY]; field_simp; ring,
    show kk S * (X + Y) / 2 = p.2 / 2 by rw [hX, hY, cY]; field_simp; ring]
  have h : (((p.1 : ℝ) + p.2) / 2 * ((p.1 + p.2) / 2 + 1) - (kk S ^ 2 - 1 / 4)) * ((((p.1 : ℝ) + p.2) / 2 - 1) * ((p.1 + p.2) / 2) - (kk S ^ 2 - 1 / 4)) =
      (kk S ^ 2) ^ 2 * ((X ^ 2 - 1 + (1 / kk S) ^ 2 / 4) ^ 2 - (1 / kk S) ^ 2 * X ^ 2) := by
    rw [hX]; field_simp; ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  ring

/-- The link that changes `Y`. -/
lemma opp_eq (p : ℤ × ℤ) {X Y : ℝ} (hX : X = cX S p) (hY : Y = (((p.2 : ℝ) - p.1) / 2 + 1) / kk S) :
    8 / pairSum o₂ o₃ ^ 2 * linkOpp S o₂ o₃ o₄ o₅ p = vO (kk S) (pairSum o₂ o₃) (pairSum o₄ o₅) (hd o₂ o₃) (hd o₄ o₅) X Y := by
  have hK := kk_pos S
  unfold linkOpp vO lk
  rw [pl_eq, pl_eq, casR_kk, show kk S * (X - Y) / 2 = p.1 / 2 by rw [hX, hY, cX]; field_simp; ring,
    show kk S * (X + Y) / 2 = p.2 / 2 + 1 by rw [hX, hY, cX]; field_simp; ring]
  have h : (kk S ^ 2 - 1 / 4 - ((p.1 : ℝ) - p.2) / 2 * ((p.1 - p.2) / 2 - 1)) * (kk S ^ 2 - 1 / 4 - (((p.1 : ℝ) - p.2) / 2 - 1) * ((p.1 - p.2) / 2 - 2)) =
      (kk S ^ 2) ^ 2 * ((1 - Y ^ 2 - (1 / kk S) ^ 2 / 4) ^ 2 - (1 / kk S) ^ 2 * Y ^ 2) := by
    rw [hY]; field_simp; ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  ring

lemma gam_same (p : ℤ × ℤ) : Grid.gam S p * Grid.gam S (p.1 - 2, p.2 - 2) = 1 := by
  have : colIndex S (p.1 - 2, p.2 - 2) = colIndex S p := by unfold colIndex; dsimp only; congr 3; ring
  unfold Grid.gam; rw [this, ← mul_pow]; norm_num

lemma gam_opp {p : ℤ × ℤ} (h : p.2 + 2 - (p.1 - 2) ≤ S) : Grid.gam S p * Grid.gam S (p.1 - 2, p.2 + 2) = -1 := by
  have : colIndex S p = colIndex S (p.1 - 2, p.2 + 2) + 1 := by unfold colIndex; dsimp only; omega
  unfold Grid.gam; rw [this, pow_succ, mul_right_comm, ← mul_pow]; norm_num

lemma gam_comm (p q : ℤ × ℤ) : Grid.gam S p * Grid.gam S q = Grid.gam S q * Grid.gam S p := mul_comm _ _

/-- **`Q` on samples.** -/
theorem qOp_samp (ψ : ℝ × ℝ → ℝ) {p : ℤ × ℤ} (hp : p ∈ gridSite S o₂ o₃ o₄ o₅)
    (hn : ∀ q : ℤ × ℤ, (q = (p.1 - 2, p.2 - 2) ∨ q = (p.1 + 2, p.2 + 2) ∨ q = (p.1 - 2, p.2 + 2) ∨ q = (p.1 + 2, p.2 - 2)) → ψ (cX S q, cY S q) ≠ 0 →
      q ∈ gridSite S o₂ o₃ o₄ o₅) :
    8 / pairSum o₂ o₃ ^ 2 * qOp S o₂ o₃ o₄ o₅ (samp S ψ) p - sh (kk S) (pairSum o₂ o₃) (pairSum o₄ o₅) (hd o₂ o₃) (hd o₄ o₅) * samp S ψ p =
      2 / kk S * dOp (kk S) (pairSum o₂ o₃) (pairSum o₄ o₅) (hd o₂ o₃) (hd o₄ o₅) ψ (cX S p) (cY S p) := by
  classical
  have hK := kk_pos S
  set f : ℤ × ℤ → ℝ := fun q => Grid.gam S p * Grid.gam S q * qEntry S o₂ o₃ o₄ o₅ p q * samp S ψ q with hf
  set N : Finset (ℤ × ℤ) := {p, (p.1 - 2, p.2 - 2), (p.1 + 2, p.2 + 2), (p.1 - 2, p.2 + 2), (p.1 + 2, p.2 - 2)} with hN
  obtain ⟨p1, p2⟩ := p
  dsimp only at *
  have h1 : qOp S o₂ o₃ o₄ o₅ (samp S ψ) (p1, p2) = ∑ q ∈ N, f q := by
    change ∑ q ∈ gridSite S o₂ o₃ o₄ o₅, f q = _
    refine (sum_subset (subset_union_left (s₂ := N)) fun q hq hq' => ?_).trans (sum_subset (subset_union_right (s₁ := gridSite S o₂ o₃ o₄ o₅)) fun q hq hq' => ?_).symm
    rotate_left
    · have h2 : qEntry S o₂ o₃ o₄ o₅ (p1, p2) q = 0 := by
        obtain ⟨q1, q2⟩ := q
        simp only [hN, mem_insert, mem_singleton, Prod.mk.injEq, not_or] at hq'
        unfold qEntry
        simp only [Prod.mk.injEq]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [hf, h2]; ring
    · have h3 : q ∈ N := (mem_union.1 hq).resolve_left hq'
      by_contra hne
      refine hq' ?_
      simp only [hN, mem_insert, mem_singleton] at h3
      rcases h3 with rfl | h3
      · exact hp
      · exact hn q h3 fun h0 => hne (by simp only [hf, samp, h0]; ring)
  have h4 : ∑ q ∈ N, f q = f (p1, p2) + (f (p1 - 2, p2 - 2) + (f (p1 + 2, p2 + 2) + (f (p1 - 2, p2 + 2) + f (p1 + 2, p2 - 2)))) := by
    rw [hN, sum_insert, sum_insert, sum_insert, sum_insert, sum_singleton] <;>
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] <;> omega
  have hs := mem_gridSite.1 hp
  have g0 : 8 / pairSum o₂ o₃ ^ 2 * f (p1, p2) = 2 / pairSum o₂ o₃ ^ 2 * (((kk S * (cX S (p1, p2) - cY S (p1, p2)) / 2) ^ 2 - ca (pairSum o₂ o₃) (hd o₂ o₃)) *
      ((kk S * (cX S (p1, p2) + cY S (p1, p2)) / 2) ^ 2 - ca (pairSum o₄ o₅) (hd o₄ o₅))) * samp S ψ (p1, p2) := by
    simp only [hf]
    rw [gam_sq, qEntry, ite_eq_left rfl, casR_ca, casR_ca, show kk S * (cX S (p1, p2) - cY S (p1, p2)) / 2 = (p1 : ℝ) / 2 + 1 / 2 by unfold cX cY; field_simp; ring,
      show kk S * (cX S (p1, p2) + cY S (p1, p2)) / 2 = (p2 : ℝ) / 2 + 1 / 2 by unfold cX cY; field_simp; ring]
    ring
  have g1 : 8 / pairSum o₂ o₃ ^ 2 * f (p1 - 2, p2 - 2) = vS (kk S) (pairSum o₂ o₃) (pairSum o₄ o₅) (hd o₂ o₃) (hd o₄ o₅) (cX S (p1, p2) - 1 / kk S) (cY S (p1, p2)) *
      (2 / kk S * ψ (cX S (p1, p2) - 2 / kk S, cY S (p1, p2))) := by
    rw [← same_eq (p1, p2) (by unfold cX; field_simp; ring) rfl]
    simp only [hf]
    rw [gam_same (p1, p2), qEntry, ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_left rfl, samp, show cX S (p1 - 2, p2 - 2) = cX S (p1, p2) - 2 / kk S by unfold cX; push_cast; field_simp; ring,
      show cY S (p1 - 2, p2 - 2) = cY S (p1, p2) by unfold cY; push_cast; ring_nf]
    ring
  have g2 : 8 / pairSum o₂ o₃ ^ 2 * f (p1 + 2, p2 + 2) = vS (kk S) (pairSum o₂ o₃) (pairSum o₄ o₅) (hd o₂ o₃) (hd o₄ o₅) (cX S (p1, p2) + 1 / kk S) (cY S (p1, p2)) *
      (2 / kk S * ψ (cX S (p1, p2) + 2 / kk S, cY S (p1, p2))) := by
    have e2 : cY S (p1 + 2, p2 + 2) = cY S (p1, p2) := by unfold cY; push_cast; ring_nf
    rw [← same_eq (p1 + 2, p2 + 2) (by unfold cX; push_cast; field_simp; ring) e2.symm]
    simp only [hf]
    have := gam_same (S := S) (p1 + 2, p2 + 2)
    simp only [add_sub_cancel_right] at this
    rw [gam_comm, this, qEntry_symm, qEntry, ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_left (by simp only [Prod.mk.injEq]; omega), samp, e2, show cX S (p1 + 2, p2 + 2) = cX S (p1, p2) + 2 / kk S by unfold cX; push_cast; field_simp; ring]
    ring
  have g3 : 8 / pairSum o₂ o₃ ^ 2 * f (p1 - 2, p2 + 2) = -(vO (kk S) (pairSum o₂ o₃) (pairSum o₄ o₅) (hd o₂ o₃) (hd o₄ o₅) (cX S (p1, p2)) (cY S (p1, p2) + 1 / kk S) *
      (2 / kk S * ψ (cX S (p1, p2), cY S (p1, p2) + 2 / kk S))) := by
    have e1 : cX S (p1 - 2, p2 + 2) = cX S (p1, p2) := by unfold cX; push_cast; ring_nf
    have e2 : cY S (p1 - 2, p2 + 2) = cY S (p1, p2) + 2 / kk S := by unfold cY; push_cast; field_simp; ring
    by_cases h0 : ψ (cX S (p1 - 2, p2 + 2), cY S (p1 - 2, p2 + 2)) = 0
    · simp only [hf, samp]; rw [h0, ← e2, ← e1, h0]; ring
    have h5 := mem_gridSite.1 (hn _ (Or.inr (Or.inr (Or.inl rfl))) h0)
    rw [← opp_eq (p1, p2) rfl (by unfold cY; field_simp)]
    simp only [hf]
    rw [gam_opp (p := (p1, p2)) (by dsimp only at h5 ⊢; omega), qEntry, ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_left (by simp only), samp, e1, e2]
    ring
  have g4 : 8 / pairSum o₂ o₃ ^ 2 * f (p1 + 2, p2 - 2) = -(vO (kk S) (pairSum o₂ o₃) (pairSum o₄ o₅) (hd o₂ o₃) (hd o₄ o₅) (cX S (p1, p2)) (cY S (p1, p2) - 1 / kk S) *
      (2 / kk S * ψ (cX S (p1, p2), cY S (p1, p2) - 2 / kk S))) := by
    have e1 : cX S (p1 + 2, p2 - 2) = cX S (p1, p2) := by unfold cX; push_cast; ring_nf
    have e2 : cY S (p1 + 2, p2 - 2) = cY S (p1, p2) - 2 / kk S := by unfold cY; push_cast; field_simp; ring
    rw [← opp_eq (p1 + 2, p2 - 2) e1.symm (by unfold cY; push_cast; field_simp; ring)]
    simp only [hf]
    have := gam_opp (S := S) (p := (p1 + 2, p2 - 2)) (by dsimp only at hs ⊢; omega)
    simp only [add_sub_cancel_right, sub_add_cancel] at this
    rw [gam_comm, this, qEntry_symm, qEntry, ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_right (by simp only [Prod.mk.injEq]; omega), ite_eq_left (by simp only [Prod.mk.injEq]; omega), samp, e1, e2]
    ring
  rw [h1, h4, mul_add, mul_add, mul_add, mul_add, g0, g1, g2, g3, g4]
  unfold dOp
  rw [show samp S ψ (p1, p2) = 2 / kk S * ψ (cX S (p1, p2), cY S (p1, p2)) from rfl]
  ring

end Separation.Cons

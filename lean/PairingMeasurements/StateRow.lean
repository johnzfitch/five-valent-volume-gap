/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the links of the pair `(2, 3)` between two middle rows are negative on the columns (`wm_split`).
-/
import PairingMeasurements.StateColX

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ConservedQuantity.Middle ThreePairings.Wave

set_option maxHeartbeats 800000 in
/-- The links between the rows of `p` and `r`: the main link is at least `M² / 100`, the others are small. -/
theorem wm_split (S : ℕ) (E : ℝ) (hE : 0 ≤ E) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin 5 → ℕ) (M : ℝ), Fam a S E M → ∀ p r : ℤ × ℤ, r.1 = p.1 + 2 → |p.1 - p.2| ≤ S → |r.1 - r.2| ≤ S →
    4 * (E + S + 3) + 2 * S + 8 * (casR S + 1) ≤ p.1 → p.1 + S + 4 ≤ M / 2 →
      (r.2 = p.2 + 2 → wm a p r ≤ -(M ^ 2 / 100)) ∧ (r.2 ≠ p.2 + 2 → |wm a p r| ≤ C * (M + M ^ 2 / (p.1 : ℝ) ^ 2)) := by
  obtain ⟨C₁, hC₁, h1⟩ := link_near S E hE
  have hs0 : (0 : ℝ) ≤ S := S.cast_nonneg
  have hc0 : 0 ≤ casR S := by unfold casR; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = casR S + (S + 2) ^ 2 := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  refine ⟨(1 + 32 * E) * (S + 2 + 2 * C₁) + 8 * G, by positivity, fun a M hF p r hr hp hr' hx hxM => ?_⟩
  obtain ⟨p1, p2⟩ := p
  obtain ⟨r1, r2⟩ := r
  dsimp only at *
  subst hr
  have hz : a 0 = S := hF.zero
  have hM := hF.big
  have hM0 : 0 < M := by linarith
  have n3 := abs_le.1 (hF.near 3 (by decide)); have n4 := abs_le.1 (hF.near 4 (by decide))
  have d1 : |(p1 : ℝ) - p2| ≤ S := by exact_mod_cast hp
  have d2 : |((p1 : ℝ) + 2) - r2| ≤ S := by exact_mod_cast hr'
  obtain ⟨d3, d4⟩ := abs_le.1 d1
  obtain ⟨d5, d6⟩ := abs_le.1 d2
  have hx0 : (0 : ℝ) < p1 := by linarith
  have y0 : (p1 : ℝ) / 2 ≤ p2 := by linarith
  have z0 : (p1 : ℝ) / 2 ≤ r2 := by linarith
  have hy0 : (0 : ℝ) < p2 := by linarith
  have hr0 : (0 : ℝ) < r2 := by linarith
  have hpl : ∀ (b c : Fin 5) (L : ℝ), b ≠ 0 → c ≠ 0 → 2 * (E + 1) ≤ L → L ≤ M / 4 → M / 5 ≤ √(pairLinkSq (a b) (a c) L) ∧ √(pairLinkSq (a b) (a c) L) ≤ 2 * M := by
    intro b c L hb hc hL hL'
    obtain ⟨u, v, e1, -, -, e4, e5, e6, e7⟩ := pl_facts hE hM (hF.near b hb) (hF.near c hc) hL hL'
    have hv0 : 0 ≤ v := by linarith
    have hu0 : 0 ≤ u := le_trans (by positivity) e4
    rw [e1]
    constructor
    · refine Real.le_sqrt_of_sq_le ?_
      have := mul_le_mul e4 e6 (by norm_num) hu0
      nlinarith [sq_nonneg M]
    · rw [Real.sqrt_le_left (by positivity)]
      have := mul_le_mul e5 e7 hv0 (by positivity)
      nlinarith [sq_nonneg M]
  have q0 : 0 ≤ M ^ 2 / (p1 : ℝ) ^ 2 := by positivity
  constructor
  · intro h
    subst h
    obtain ⟨g1, -⟩ := hpl 1 2 (((p1 + 2 : ℤ) : ℝ) / 2) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨g2, -⟩ := hpl 3 4 (((p2 + 2 : ℤ) : ℝ) / 2) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
    unfold wm
    dsimp only
    rw [ite_eq_left rfl, hz]
    unfold linkSame
    dsimp only
    obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (((p1 + 2 : ℤ) : ℝ) + ((p2 + 2 : ℤ) : ℝ)) / 2 := ⟨_, rfl⟩
    rw [← hv]
    have hv1 : v = (p1 + p2) / 2 + 2 := by rw [hv]; push_cast; ring
    have hv2 : 4 * (casR S + 1) ≤ v := by linarith
    have hv3 : v ^ 2 / 2 ≤ √((v * (v + 1) - casR S) * ((v - 1) * v - casR S)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have i1 : v ^ 2 / 2 ≤ (v - 1) * v - casR S := by nlinarith
      have i2 : v ^ 2 / 2 ≤ v * (v + 1) - casR S := by nlinarith
      calc (v ^ 2 / 2) ^ 2 = v ^ 2 / 2 * (v ^ 2 / 2) := by ring
        _ ≤ _ := mul_le_mul i2 i1 (by positivity) (le_trans (by positivity) i2)
    have hrr : ((p1 + 2 : ℤ) : ℝ) * ((p2 + 2 : ℤ) : ℝ) ≤ v ^ 2 := by
      rw [hv]; nlinarith [sq_nonneg (((p1 + 2 : ℤ) : ℝ) - ((p2 + 2 : ℤ) : ℝ))]
    have hrp : 0 < ((p1 + 2 : ℤ) : ℝ) * ((p2 + 2 : ℤ) : ℝ) := by push_cast; positivity
    generalize √(pairLinkSq (a 1) (a 2) (((p1 + 2 : ℤ) : ℝ) / 2)) = q1 at *
    generalize √(pairLinkSq (a 3) (a 4) (((p2 + 2 : ℤ) : ℝ) / 2)) = q2 at *
    generalize √((v * (v + 1) - casR S) * ((v - 1) * v - casR S)) = q3 at *
    rw [neg_le_neg_iff, le_div_iff₀ hrp]
    have j1 : M / 5 * (M / 5) ≤ q1 * q2 := mul_le_mul g1 g2 (by positivity) (le_trans (by positivity) g1)
    have j2 : M / 5 * (M / 5) * (v ^ 2 / 2) ≤ q1 * q2 * q3 := mul_le_mul j1 hv3 (by positivity) (le_trans (by positivity) j1)
    have j3 : M ^ 2 / 100 * (((p1 + 2 : ℤ) : ℝ) * ((p2 + 2 : ℤ) : ℝ)) ≤ M ^ 2 / 100 * v ^ 2 := by gcongr
    have j4 : 0 ≤ M ^ 2 * v ^ 2 := by positivity
    linarith [show M / 5 * (M / 5) * (v ^ 2 / 2) = M ^ 2 * v ^ 2 / 50 by ring, show M ^ 2 / 100 * v ^ 2 = M ^ 2 * v ^ 2 / 100 by ring]
  · intro h
    unfold wm
    dsimp only
    rw [ite_eq_right h, hz]
    split_ifs with c1 c2
    · subst c1
      have l1 := h1 (a 1) (a 2) M hM (hF.near 1 (by decide)) (hF.near 2 (by decide)) (r2, p1 + 2) (by rw [abs_sub_comm]; exact hr') (by push_cast; linarith) (by push_cast; linarith)
      rw [gridD_eq_gridX_swap] at l1
      dsimp only [Prod.swap] at l1
      push_cast at l1 ⊢
      have r1 : √(((S : ℝ) - (r2 - (p1 + 2))) * (S + (r2 - (p1 + 2)) + 2)) ≤ 2 * (S + 2) := by
        rw [Real.sqrt_le_left (by positivity)]
        calc _ ≤ (2 * (S + 2) : ℝ) * (2 * (S + 2)) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
          _ = _ := by ring
      have r0 := Real.sqrt_nonneg (((S : ℝ) - (r2 - (p1 + 2))) * (S + (r2 - (p1 + 2)) + 2))
      generalize √(((S : ℝ) - (r2 - (p1 + 2))) * (S + (r2 - (p1 + 2)) + 2)) = f at *
      have r2' : M / ((p1 : ℝ) + 2) + (p1 + 2) ≤ 2 * M := by
        have : M / ((p1 : ℝ) + 2) ≤ M := div_le_self hM0.le (by linarith)
        linarith
      have r3 := l1.trans (mul_le_mul_of_nonneg_left r2' hC₁)
      have r4 : |gridX S (a 1) (a 2) (p1 + 2, r2) / ((p1 : ℝ) + 2)| ≤ M * (S + 2 + 2 * C₁) := by
        obtain ⟨u1, u2⟩ := abs_le.1 r3
        have u3 : M / 4 * f ≤ M / 4 * (2 * (S + 2)) := by gcongr
        have u4 : 0 ≤ M / 4 * f := by positivity
        have u5 : 0 ≤ M * (S : ℝ) := by positivity
        rw [abs_le]; constructor <;> nlinarith
      have hcy : (p1 : ℝ) ^ 2 / 16 ≤ (r2 : ℝ) / 2 * (r2 / 2 + 1) := by nlinarith
      have hcy0 : (0 : ℝ) < (r2 : ℝ) / 2 * (r2 / 2 + 1) := by positivity
      have hd : |casR (a 3) - casR (a 4)| ≤ 2 * E * M := by
        unfold casR
        rw [show (a 3 : ℝ) / 2 * (a 3 / 2 + 1) - (a 4 : ℝ) / 2 * (a 4 / 2 + 1) = (a 3 - a 4) * ((a 3 + a 4 + 2) / 4) by ring, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a 3 + a 4 + 2) / 4)]
        have : |(a 3 : ℝ) - a 4| ≤ 2 * E := by rw [abs_le]; constructor <;> linarith
        exact mul_le_mul this (by linarith) (by positivity) (by positivity)
      have r5 : |(casR (a 3) - casR (a 4)) / ((r2 : ℝ) / 2 * (r2 / 2 + 1))| ≤ 32 * E * (M / (p1 : ℝ) ^ 2) := by
        rw [abs_div, abs_of_pos hcy0, div_le_iff₀ hcy0]
        calc _ ≤ 2 * E * M := hd
          _ = 32 * E * (M / (p1 : ℝ) ^ 2) * ((p1 : ℝ) ^ 2 / 16) := by field_simp; ring
          _ ≤ _ := by gcongr
      have r6 : |1 + (casR (a 3) - casR (a 4)) / ((r2 : ℝ) / 2 * (r2 / 2 + 1))| ≤ 1 + 32 * E * (M / (p1 : ℝ) ^ 2) :=
        (abs_add_le _ _).trans (by rw [abs_one]; linarith)
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_assoc, abs_mul]
      have r7 := mul_le_mul r6 r4 (abs_nonneg _) (by positivity)
      have r8 : (1 + 32 * E * (M / (p1 : ℝ) ^ 2)) * (M * (S + 2 + 2 * C₁)) = (M + 32 * E * (M ^ 2 / (p1 : ℝ) ^ 2)) * (S + 2 + 2 * C₁) := by ring
      have w0 : 0 ≤ (1 + 32 * E * (M / (p1 : ℝ) ^ 2)) * (M * (S + 2 + 2 * C₁)) := by positivity
      have r9 : ((1 + 32 * E) * (S + 2 + 2 * C₁) + 8 * G) * (M + M ^ 2 / (p1 : ℝ) ^ 2) - (M + 32 * E * (M ^ 2 / (p1 : ℝ) ^ 2)) * (S + 2 + 2 * C₁) =
        (S + 2 + 2 * C₁) * (32 * E * M + M ^ 2 / (p1 : ℝ) ^ 2) + 8 * G * (M + M ^ 2 / (p1 : ℝ) ^ 2) := by ring
      have r10 : 0 ≤ (S + 2 + 2 * C₁) * (32 * E * M + M ^ 2 / (p1 : ℝ) ^ 2) + 8 * G * (M + M ^ 2 / (p1 : ℝ) ^ 2) := by positivity
      linarith
    · have c3 : (p2 : ℝ) = r2 + 2 := by rw [c2]; push_cast; ring
      obtain ⟨-, g1⟩ := hpl 1 2 (((p1 + 2 : ℤ) : ℝ) / 2) (by decide) (by decide) (by push_cast; linarith) (by push_cast; linarith)
      obtain ⟨-, g2⟩ := hpl 3 4 ((r2 : ℝ) / 2 + 1) (by decide) (by decide) (by linarith) (by linarith)
      unfold linkOpp
      dsimp only
      obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (((p1 + 2 : ℤ) : ℝ) - (r2 : ℝ)) / 2 := ⟨_, rfl⟩
      rw [← hv]
      have hv1 : |v| ≤ S := by rw [hv]; push_cast; rw [abs_le]; constructor <;> linarith
      obtain ⟨v1, v2⟩ := abs_le.1 hv1
      have k1 : ∀ w : ℝ, |w| ≤ (S + 2) ^ 2 → |casR S - w| ≤ G := fun w hw => by
        obtain ⟨w1, w2⟩ := abs_le.1 hw
        rw [abs_le, hG]; constructor <;> linarith
      have k2 : |v * (v - 1)| ≤ (S + 2 : ℝ) ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (by linarith) (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by linarith)
      have k3 : |(v - 1) * (v - 2)| ≤ (S + 2 : ℝ) ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) (by linarith)
      have k4 : √((casR S - v * (v - 1)) * (casR S - (v - 1) * (v - 2))) ≤ G := by
        rw [Real.sqrt_le_left hG0, sq]
        exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (k1 _ k2) (k1 _ k3) (abs_nonneg _) hG0)
      have s1 := Real.sqrt_nonneg (pairLinkSq (a 1) (a 2) (((p1 + 2 : ℤ) : ℝ) / 2))
      have s2 := Real.sqrt_nonneg (pairLinkSq (a 3) (a 4) ((r2 : ℝ) / 2 + 1))
      have s3 := Real.sqrt_nonneg ((casR S - v * (v - 1)) * (casR S - (v - 1) * (v - 2)))
      generalize √(pairLinkSq (a 1) (a 2) (((p1 + 2 : ℤ) : ℝ) / 2)) = q1 at *
      generalize √(pairLinkSq (a 3) (a 4) ((r2 : ℝ) / 2 + 1)) = q2 at *
      generalize √((casR S - v * (v - 1)) * (casR S - (v - 1) * (v - 2))) = q3 at *
      have hrp : 0 < ((p1 + 2 : ℤ) : ℝ) * (p2 : ℝ) := by push_cast; positivity
      have hrq : (p1 : ℝ) ^ 2 / 2 ≤ ((p1 + 2 : ℤ) : ℝ) * (p2 : ℝ) := by push_cast; nlinarith
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hrp]
      have j1 : q1 * q2 * q3 ≤ 2 * M * (2 * M) * G := mul_le_mul (mul_le_mul g1 g2 s2 (by positivity)) k4 s3 (by positivity)
      have j2 : 8 * G * (M ^ 2 / (p1 : ℝ) ^ 2) * ((p1 : ℝ) ^ 2 / 2) ≤ ((1 + 32 * E) * (S + 2 + 2 * C₁) + 8 * G) * (M + M ^ 2 / (p1 : ℝ) ^ 2) * (((p1 + 2 : ℤ) : ℝ) * (p2 : ℝ)) := by
        refine mul_le_mul ?_ hrq (by positivity) (by positivity)
        have : 0 ≤ (1 + 32 * E) * (S + 2 + 2 * C₁) * (M + M ^ 2 / (p1 : ℝ) ^ 2) + 8 * G * M := by positivity
        linarith [show ((1 + 32 * E) * (S + 2 + 2 * C₁) + 8 * G) * (M + M ^ 2 / (p1 : ℝ) ^ 2) = (1 + 32 * E) * (S + 2 + 2 * C₁) * (M + M ^ 2 / (p1 : ℝ) ^ 2) + 8 * G * M + 8 * G * (M ^ 2 / (p1 : ℝ) ^ 2) by ring]
      have j3 : 8 * G * (M ^ 2 / (p1 : ℝ) ^ 2) * ((p1 : ℝ) ^ 2 / 2) = 2 * M * (2 * M) * G := by field_simp; ring
      linarith [show 8 * (1 / 8 * q1 * q2 * q3) = q1 * q2 * q3 by ring]
    · rw [abs_zero]; positivity

end PairingMeasurements.StateSite

/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: in the middle rows the columns of the wave are almost eigenvectors of the pair `(0, 4)` (`col_eigen`).
-/
import PairingMeasurements.StateCol
import PairingMeasurements.StateIso

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ConservedQuantity.Middle ThreePairings.Wave

/-- The column of the row `x`, as a function on the grid. -/
noncomputable def rowF (a : Fin 5 → ℕ) (R : ℕ) (s : ℝ) (x : ℤ) : EuclideanSpace ℂ (Gs a) := WithLp.toLp 2 fun p => if p.1.1 = x then col (a 0) R s (p.1.1 - p.1.2) else 0

/-- The site of a middle row. -/
lemma mid_site {a : Fin 5 → ℕ} {S : ℕ} {E M : ℝ} (h : Fam a S E M) (hev : Even (a 0 + a 1 + a 2 + a 3 + a 4)) {x y : ℤ} (hx : (x - a 1 - a 2) % 2 = 0) (hS : |x - y| ≤ S) (hy : (x + y - S) % 2 = 0)
    (h1 : 2 * E + S + 1 ≤ x) (h2 : x + S + 2 ≤ M) : (x, y) ∈ gridSite (a 0) (a 1) (a 2) (a 3) (a 4) := by
  have n1 := abs_le.1 (h.near 1 (by decide)); have n2 := abs_le.1 (h.near 2 (by decide)); have n3 := abs_le.1 (h.near 3 (by decide)); have n4 := abs_le.1 (h.near 4 (by decide))
  have hE := h.big
  have hE0 := h.pos
  have hS' := abs_le.1 hS
  have z0 : (a 0 : ℤ) = S := by rw [h.zero]
  have r1 : ((S : ℤ) : ℝ) = S := by push_cast; ring
  have b1 : -((S : ℤ) : ℝ) ≤ ((x - y : ℤ) : ℝ) := by exact_mod_cast hS'.1
  have b2 : ((x - y : ℤ) : ℝ) ≤ ((S : ℤ) : ℝ) := by exact_mod_cast hS'.2
  push_cast at b1 b2
  have hs0 : (0 : ℝ) ≤ S := S.cast_nonneg
  have c1 : (a 1 : ℤ) - a 2 ≤ x := by have : (a 1 : ℝ) - a 2 ≤ x := by linarith [n1.2, n2.1]
                                      exact_mod_cast this
  have c2 : (a 2 : ℤ) - a 1 ≤ x := by have : (a 2 : ℝ) - a 1 ≤ x := by linarith [n1.1, n2.2]
                                      exact_mod_cast this
  have c3 : x ≤ a 1 + a 2 := by have : (x : ℝ) ≤ a 1 + a 2 := by linarith [n1.1, n2.1]
                                exact_mod_cast this
  have c4 : (a 3 : ℤ) - a 4 ≤ y := by have : (a 3 : ℝ) - a 4 ≤ y := by linarith [n3.2, n4.1]
                                      exact_mod_cast this
  have c5 : (a 4 : ℤ) - a 3 ≤ y := by have : (a 4 : ℝ) - a 3 ≤ y := by linarith [n3.1, n4.2]
                                      exact_mod_cast this
  have c6 : y ≤ a 3 + a 4 := by have : (y : ℝ) ≤ a 3 + a 4 := by linarith [n3.1, n4.1]
                                exact_mod_cast this
  have c7 : (S : ℤ) ≤ x + y := by have : (S : ℝ) ≤ x + y := by linarith
                                  exact_mod_cast this
  obtain ⟨t, ht⟩ := hev
  rw [mem_gridSite]
  refine ⟨⟨c1, c2, c3, hx⟩, ⟨c4, c5, c6, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

lemma card_row (a : Fin 5 → ℕ) (x : ℤ) : (univ.filter fun p : Gs a => p.1.1 = x).card ≤ 2 * a 0 + 1 := by
  have h : ((univ.filter fun p : Gs a => p.1.1 = x).image fun p => p.1.2) ⊆ Icc (x - a 0) (x + a 0) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    have h1 := (mem_filter.1 hp).2
    have h2 := mem_gridSite.1 p.2
    rw [mem_Icc]; omega
  have h2 := card_le_card h
  rw [card_image_of_injOn fun p hp q hq h3 => Subtype.ext (Prod.ext (((mem_filter.1 hp).2).trans ((mem_filter.1 hq).2).symm) h3), Int.card_Icc] at h2
  omega

/-- The norm of a function on one row. -/
lemma row_norm (a : Fin 5 → ℕ) (x : ℤ) (v : EuclideanSpace ℂ (Gs a)) {B : ℝ} (hB : 0 ≤ B) (h0 : ∀ p : Gs a, p.1.1 ≠ x → v p = 0) (h : ∀ p : Gs a, p.1.1 = x → ‖v p‖ ≤ B) : ‖v‖ ≤ (2 * a 0 + 1) * B := by
  have h1 : ‖v‖ ^ 2 ≤ ((2 * a 0 + 1 : ℕ) : ℝ) * B ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← sum_filter_add_sum_filter_not univ (fun p : Gs a => p.1.1 = x), sum_eq_zero (s := univ.filter fun p : Gs a => ¬p.1.1 = x) (fun p hp => by rw [h0 p (mem_filter.1 hp).2]; simp), add_zero]
    calc _ ≤ ∑ _p ∈ univ.filter fun p : Gs a => p.1.1 = x, B ^ 2 := sum_le_sum fun p hp => pow_le_pow_left₀ (norm_nonneg _) (h p (mem_filter.1 hp).2) 2
      _ = ((univ.filter fun p : Gs a => p.1.1 = x).card : ℝ) * B ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr; exact card_row a x
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  push_cast
  have : (2 * a 0 + 1 : ℝ) ≤ (2 * a 0 + 1) ^ 2 := by nlinarith [(a 0).cast_nonneg (α := ℝ)]
  nlinarith [sq_nonneg B]

/-- The pair `(0, 4)` on a function: at most three terms. -/
lemma xm_apply (a : Fin 5 → ℕ) (F : ℤ × ℤ → ℂ) (p : Gs a) (hup : (p.1.1, p.1.2 + 2) ∈ Gs a ∨ F (p.1.1, p.1.2 + 2) = 0) (hdn : (p.1.1, p.1.2 - 2) ∈ Gs a ∨ F (p.1.1, p.1.2 - 2) = 0) :
    ∑ r : Gs a, (xm a p.1 r.1 : ℂ) * F r.1 = (xm a p.1 p.1 : ℂ) * F p.1 + (-(gridD (a 0) (a 3) (a 4) (p.1.1, p.1.2 + 2) / (p.1.2 + 2)) : ℝ) * F (p.1.1, p.1.2 + 2) +
      (-(gridD (a 0) (a 3) (a 4) p.1 / p.1.2) : ℝ) * F (p.1.1, p.1.2 - 2) := by
  have e : ∑ r : Gs a, (xm a p.1 r.1 : ℂ) * F r.1 = ∑ r ∈ Gs a, (xm a p.1 r : ℂ) * F r := sum_coe_sort (Gs a) fun r => (xm a p.1 r : ℂ) * F r
  obtain ⟨⟨x, y⟩, hp⟩ := p
  dsimp only at *
  rw [e, ← sum_subset (s₁ := (Gs a).filter fun r => r = (x, y) ∨ r = (x, y + 2) ∨ r = (x, y - 2)) (filter_subset _ _)]
  · have hs : ∀ G : ℤ × ℤ → ℂ, (G (x, y + 2) ≠ 0 → (x, y + 2) ∈ Gs a) → (G (x, y - 2) ≠ 0 → (x, y - 2) ∈ Gs a) →
        ∑ r ∈ (Gs a).filter (fun r => r = (x, y) ∨ r = (x, y + 2) ∨ r = (x, y - 2)), G r = G (x, y) + G (x, y + 2) + G (x, y - 2) := by
      intro G g1 g2
      rw [sum_subset (s₂ := {(x, y), (x, y + 2), (x, y - 2)})]
      · rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]; ring
      · intro r hr
        have := (mem_filter.1 hr).2
        simp only [mem_insert, mem_singleton]; exact this
      · intro r hr hn
        simp only [mem_insert, mem_singleton] at hr
        by_contra h0
        refine hn (mem_filter.2 ⟨?_, hr⟩)
        rcases hr with rfl | rfl | rfl
        · exact hp
        · exact g1 h0
        · exact g2 h0
    rw [hs (fun r => (xm a (x, y) r : ℂ) * F r) (fun h => hup.resolve_right (right_ne_zero_of_mul h)) (fun h => hdn.resolve_right (right_ne_zero_of_mul h))]
    have e1 : xm a (x, y) (x, y + 2) = -(gridD (a 0) (a 3) (a 4) (x, y + 2) / (y + 2)) := by
      unfold xm; rw [ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩]; push_cast; rfl
    have e2 : xm a (x, y) (x, y - 2) = -(gridD (a 0) (a 3) (a 4) (x, y) / y) := by
      unfold xm; rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), ite_eq_left ⟨rfl, by simp⟩]
    rw [e1, e2]
  · intro r hr hn
    have h1 : ¬(r = (x, y) ∨ r = (x, y + 2) ∨ r = (x, y - 2)) := fun h => hn (mem_filter.2 ⟨hr, h⟩)
    have : xm a (x, y) r = 0 := by
      unfold xm
      rw [ite_eq_right (fun h => h1 (Or.inl h.symm)), ite_eq_right, ite_eq_right]
      · rintro ⟨h2, h3⟩; exact h1 (Or.inr (Or.inr (Prod.ext h2.symm (by dsimp only at h3 ⊢; omega))))
      · rintro ⟨h2, h3⟩; exact h1 (Or.inr (Or.inl (Prod.ext h2.symm h3)))
    rw [this]; simp

/-- The diagonal of the pair `(0, 4)`. -/
lemma xm_diag {a : Fin 5 → ℕ} {S : ℕ} {E M : ℝ} (h : Fam a S E M) {p : ℤ × ℤ} (hS : |p.1 - p.2| ≤ S) (hx : 2 * (S + 1 : ℝ) ≤ p.1) :
    |xm a p p - casR (a 4)| ≤ (casR S + S * (S + 4)) * (1 + 32 * E) * (M / p.1 + p.1) := by
  obtain ⟨x, y⟩ := p
  dsimp only at *
  have hs0 : (0 : ℝ) ≤ S := S.cast_nonneg
  have hc0 : 0 ≤ casR S := by unfold casR; positivity
  have n3 := abs_le.1 (h.near 3 (by decide)); have n4 := abs_le.1 (h.near 4 (by decide))
  have hE := h.big
  have hE0 := h.pos
  have b1 : |(x : ℝ) - y| ≤ S := by exact_mod_cast hS
  obtain ⟨b2, b3⟩ := abs_le.1 b1
  have hy : (x : ℝ) / 2 ≤ y := by linarith
  have hx1 : (2 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hM : 0 < M := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = casR S + S * (S + 4) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (x : ℝ) / 2 * (x / 2 + 1) - (y : ℝ) / 2 * (y / 2 + 1) := ⟨_, rfl⟩
  have hu1 : |u| ≤ S * (S + 4) * x := by
    rw [hu, show (x : ℝ) / 2 * (x / 2 + 1) - (y : ℝ) / 2 * (y / 2 + 1) = (x - y) * ((x + y + 2) / 4) by ring, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < (x + y + 2) / 4), mul_assoc]
    refine mul_le_mul b1 ?_ (by linarith) hs0
    nlinarith
  have hcy : (x : ℝ) ^ 2 / 16 ≤ (y : ℝ) / 2 * (y / 2 + 1) := by nlinarith
  have hcy0 : (0 : ℝ) < (y : ℝ) / 2 * (y / 2 + 1) := by positivity
  have hd : |casR (a 3) - casR (a 4)| ≤ 2 * E * M := by
    unfold casR
    rw [show (a 3 : ℝ) / 2 * (a 3 / 2 + 1) - (a 4 : ℝ) / 2 * (a 4 / 2 + 1) = (a 3 - a 4) * ((a 3 + a 4 + 2) / 4) by ring, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a 3 + a 4 + 2) / 4)]
    have : |(a 3 : ℝ) - a 4| ≤ 2 * E := by rw [abs_le]; constructor <;> linarith
    exact mul_le_mul this (by linarith) (by positivity) (by positivity)
  have e1 : xm a (x, y) (x, y) - casR (a 4) = (casR S + u) / 2 + (casR (a 3) - casR (a 4)) * ((casR S - u) / 2) / ((y : ℝ) / 2 * (y / 2 + 1)) := by
    unfold xm
    rw [ite_eq_left rfl, h.zero, hu]
    dsimp only
    field_simp
    ring
  have g1 : |(casR S + u) / 2| ≤ K * x := by
    rw [abs_le, hK]
    obtain ⟨c1, c2⟩ := abs_le.1 hu1
    have : casR S ≤ casR S * x := by nlinarith
    constructor <;> nlinarith
  have g2 : |(casR S - u) / 2| ≤ K * x := by
    rw [abs_le, hK]
    obtain ⟨c1, c2⟩ := abs_le.1 hu1
    have : casR S ≤ casR S * x := by nlinarith
    constructor <;> nlinarith
  have g3 : |(casR (a 3) - casR (a 4)) * ((casR S - u) / 2) / ((y : ℝ) / 2 * (y / 2 + 1))| ≤ 32 * E * K * (M / x) := by
    rw [abs_div, abs_of_pos hcy0, abs_mul, div_le_iff₀ hcy0]
    calc _ ≤ 2 * E * M * (K * x) := mul_le_mul hd g2 (abs_nonneg _) (by positivity)
      _ = 32 * E * K * (M / x) * ((x : ℝ) ^ 2 / 16) := by field_simp; ring
      _ ≤ _ := by gcongr
  rw [e1, ← hK]
  refine (abs_add_le _ _).trans ((add_le_add g1 g3).trans ?_)
  have q1 : 0 ≤ M / x := by positivity
  have q2 : K * (1 + 32 * E) * (M / x + x) - (K * x + 32 * E * K * (M / x)) = K * (M / x) + 32 * E * K * x := by ring
  have q3 : 0 ≤ K * (M / x) + 32 * E * K * x := by positivity
  linarith

/-- **The columns are almost eigenvectors.** -/
theorem col_eigen (S : ℕ) (E : ℝ) (hE : 0 ≤ E) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin 5 → ℕ) (M : ℝ), Fam a S E M → Even (a 0 + a 1 + a 2 + a 3 + a 4) → ∀ R : ℕ, R ≤ S → R % 2 = S % 2 → ∀ s : ℝ, s = 1 ∨ s = -1 →
    ∀ x : ℤ, 4 * (E + S + 3) + S + 2 ≤ x → x + S + 2 ≤ M / 2 →
      ‖toEuclideanLin (of fun p r : Gs a => (xm a p.1 r.1 : ℂ)) (rowF a R s x) - ((casR (a 4) - M / 2 * (s * R) : ℝ) : ℂ) • rowF a R s x‖ ≤ C * (M / x + x) := by
  obtain ⟨C₁, hC₁, h1⟩ := link_near S E hE
  choose W hW0 hW using fun R => col_bound S R
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ R ≤ S, W R ≤ B :=
    ⟨∑ R ∈ range (S + 1), W R, sum_nonneg fun R _ => hW0 R, fun R hR => single_le_sum (f := W) (fun R _ => hW0 R) (mem_range.2 (by omega))⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (casR S + S * (S + 4)) * (1 + 32 * E) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; unfold casR; positivity
  refine ⟨(2 * S + 1) * ((K + 8 * C₁) * B), by positivity, fun a M hF hev R hR hR2 s hs x hx hxM => ?_⟩
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : (0 : ℝ) ≤ S := S.cast_nonneg
  have hx0 : (0 : ℝ) < x := by linarith
  have hM := hF.big
  have hM0 : 0 < M := by linarith
  have hcb : ∀ D, ‖col S R s D‖ ≤ B := fun D => (hW R s hs1 D).trans (hB R hR)
  have hq0 : 0 ≤ M / x + x := by positivity
  rw [mul_assoc]
  have hz : (a 0 : ℝ) = S := by rw [hF.zero]
  rw [← hz]
  refine row_norm a x _ (by positivity) (fun p hp => ?_) fun p hp => ?_
  · have h0 : (rowF a R s x) p = 0 := ite_eq_right hp
    change ∑ r : Gs a, (xm a p.1 r.1 : ℂ) * (rowF a R s x) r - _ * (rowF a R s x) p = 0
    rw [h0, mul_zero, sub_zero]
    refine sum_eq_zero fun r _ => ?_
    by_cases hr : r.1.1 = x
    · have : xm a p.1 r.1 = 0 := by
        have hne : p.1.1 ≠ r.1.1 := fun h => hp (h.trans hr)
        unfold xm
        rw [ite_eq_right (fun h => hne (congrArg Prod.fst h)), ite_eq_right (fun h => hne h.1), ite_eq_right (fun h => hne h.1)]
      rw [this]; simp
    · have : (rowF a R s x) r = 0 := ite_eq_right hr
      rw [this, mul_zero]
  · have hp0 := mem_gridSite.1 p.2
    have hzz : (a 0 : ℤ) = S := by rw [hF.zero]
    have hD : |x - p.1.2| ≤ S := by rw [abs_le]; omega
    have hDp : (x - p.1.2 - S) % 2 = 0 := by omega
    have hDr : |(x : ℝ) - p.1.2| ≤ S := by exact_mod_cast hD
    obtain ⟨d1, d2⟩ := abs_le.1 hDr
    have hsite : ∀ y : ℤ, (x + y - S) % 2 = 0 → (x, y) ∈ Gs a ∨ col S R s (x - y) = 0 := fun y hy => by
      by_cases h : |x - y| ≤ S
      · exact Or.inl (mid_site hF hev (by omega) h hy (by linarith) (by linarith))
      · right; unfold Middle.col; exact ite_eq_right fun h' => h h'.1
    have hrow : ∀ y : ℤ, col (a 0) R s (x - y) = col S R s (x - y) := fun y => by rw [hF.zero]
    have e0 : ∑ r : Gs a, (xm a p.1 r.1 : ℂ) * (rowF a R s x) r = ∑ r : Gs a, (xm a p.1 r.1 : ℂ) * (fun q : ℤ × ℤ => if q.1 = x then col S R s (q.1 - q.2) else 0) r.1 :=
      sum_congr rfl fun r _ => by rw [← hF.zero]; rfl
    have ep : (rowF a R s x) p = col S R s (x - p.1.2) := by
      change (if p.1.1 = x then col (a 0) R s (p.1.1 - p.1.2) else 0) = _
      rw [ite_eq_left hp, hp, hrow]
    change ‖∑ r : Gs a, (xm a p.1 r.1 : ℂ) * (rowF a R s x) r - _ * (rowF a R s x) p‖ ≤ _
    rw [e0, ep, xm_apply a (fun q : ℤ × ℤ => if q.1 = x then col S R s (q.1 - q.2) else 0) p]
    rotate_left
    · rw [hp]; dsimp only; rw [ite_eq_left rfl]; exact hsite _ (by omega)
    · rw [hp]; dsimp only; rw [ite_eq_left rfl]; exact hsite _ (by omega)
    simp only [hp, ite_true]
    have hj := jx_col hR hR2 hs2 hD hDp
    rw [show x - (p.1.2 + 2) = x - p.1.2 - 2 by ring, show x - (p.1.2 - 2) = x - p.1.2 + 2 by ring]
    have l1 := h1 (a 3) (a 4) M hM (hF.near 3 (by decide)) (hF.near 4 (by decide)) (x, p.1.2 + 2)
    have l2 := h1 (a 3) (a 4) M hM (hF.near 3 (by decide)) (hF.near 4 (by decide)) p.1
    have dg := xm_diag hF (p := p.1) (by rw [hp]; exact hD) (by rw [hp]; linarith)
    rw [← hK, hp] at dg
    dsimp only at l1
    rw [hp] at l2
    replace l1 := fun h => l1 h (by push_cast; linarith) (by push_cast; linarith)
    have hedge : ¬|x - (p.1.2 + 2)| ≤ S → col S R s (x - p.1.2 - 2) = 0 := fun h => by
      unfold Middle.col; exact ite_eq_right fun h' => h (by rw [show x - (p.1.2 + 2) = x - p.1.2 - 2 by ring]; exact h'.1)
    replace l2 := l2 hD (by linarith) (by linarith)
    have y0 : (x : ℝ) / 2 ≤ p.1.2 := by linarith
    have y1 : (0 : ℝ) < p.1.2 := by linarith
    have m1 : M / (p.1.2 : ℝ) ≤ 2 * (M / x) := by rw [div_le_iff₀ y1, show 2 * (M / x) * (p.1.2 : ℝ) = M * (2 * p.1.2 / x) by ring]; exact le_mul_of_one_le_right hM0.le ((one_le_div hx0).2 (by linarith))
    have m2 : M / ((p.1.2 : ℝ) + 2) ≤ 2 * (M / x) := (div_le_div_of_nonneg_left hM0.le y1 (by linarith)).trans m1
    push_cast at l1
    replace l1 := fun h => (l1 h).trans (mul_le_mul_of_nonneg_left (add_le_add m2 (by linarith : (p.1.2 : ℝ) + 2 ≤ 2 * x)) hC₁)
    replace l2 := l2.trans (mul_le_mul_of_nonneg_left (add_le_add m1 (by linarith : (p.1.2 : ℝ) ≤ 2 * x)) hC₁)
    push_cast at hj
    rw [show gridD (a 0) = gridD S by rw [hF.zero]]
    rw [show ((x : ℝ) - ((p.1.2 : ℝ) + 2)) = (x : ℝ) - p.1.2 - 2 by ring] at l1
    generalize √(((S : ℝ) - ((x : ℝ) - p.1.2 - 2)) * (S + ((x : ℝ) - p.1.2 - 2) + 2)) = f1 at *
    generalize √(((S : ℝ) - ((x : ℝ) - p.1.2)) * (S + ((x : ℝ) - p.1.2) + 2)) = f2 at *
    have k0 := hcb (x - p.1.2)
    have k1 := hcb (x - p.1.2 - 2)
    have k2 := hcb (x - p.1.2 + 2)
    generalize col S R s (x - p.1.2) = c0 at *
    generalize col S R s (x - p.1.2 - 2) = c1 at *
    generalize col S R s (x - p.1.2 + 2) = c2 at *
    generalize gridD S (a 3) (a 4) (x, p.1.2 + 2) / ((p.1.2 : ℝ) + 2) = g1 at *
    generalize gridD S (a 3) (a 4) p.1 / (p.1.2 : ℝ) = g2 at *
    generalize xm a p.1 p.1 = A at *
    rw [show (A : ℂ) * c0 + ((-g1 : ℝ) : ℂ) * c1 + ((-g2 : ℝ) : ℂ) * c2 - ((casR (a 4) - M / 2 * (s * R) : ℝ) : ℂ) * c0 =
      ((A - casR (a 4) : ℝ) : ℂ) * c0 - ((g1 - M / 4 * f1 : ℝ) : ℂ) * c1 - ((g2 - M / 4 * f2 : ℝ) : ℂ) * c2 by push_cast; linear_combination (-(M : ℂ) / 4) * hj]
    have r0 : ‖((A - casR (a 4) : ℝ) : ℂ) * c0‖ ≤ K * (M / x + x) * B := by
      rw [norm_mul, Complex.norm_real]; exact mul_le_mul dg k0 (norm_nonneg _) (by positivity)
    have r1 : ‖((g1 - M / 4 * f1 : ℝ) : ℂ) * c1‖ ≤ C₁ * (2 * (M / x) + 2 * x) * B := by
      by_cases hc : |x - (p.1.2 + 2)| ≤ S
      · rw [norm_mul, Complex.norm_real]; exact mul_le_mul (l1 hc) k1 (norm_nonneg _) (by positivity)
      · rw [hedge hc, mul_zero, norm_zero]; positivity
    have r2 : ‖((g2 - M / 4 * f2 : ℝ) : ℂ) * c2‖ ≤ C₁ * (2 * (M / x) + 2 * x) * B := by
      rw [norm_mul, Complex.norm_real]; exact mul_le_mul l2 k2 (norm_nonneg _) (by positivity)
    have r3 : 0 ≤ C₁ * B * (M / x + x) := by positivity
    have r4 : (K + 8 * C₁) * B * (M / x + x) = K * (M / x + x) * B + 8 * (C₁ * B * (M / x + x)) := by ring
    have r5 : C₁ * (2 * (M / x) + 2 * x) * B = 2 * (C₁ * B * (M / x + x)) := by ring
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add r0 r1)) r2).trans ?_)
    linarith

end PairingMeasurements.StateSite

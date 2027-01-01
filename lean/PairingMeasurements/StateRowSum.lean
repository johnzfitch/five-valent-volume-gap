/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the norm of a column in a middle row (`rowF_norm`), and the pair `(2, 3)` between two such columns (`row_link`).
-/
import PairingMeasurements.StateRow

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ConservedQuantity.Middle ThreePairings.Wave

/-- The square of the norm of a column. -/
noncomputable def kap (S R : ℕ) : ℝ := ∑ n ∈ range (S + 1), colN S R n ^ 2

lemma one_le_kap (S R : ℕ) : 1 ≤ kap S R := col_sq S R

/-- A sum over a middle row. -/
lemma row_sum {a : Fin 5 → ℕ} {S : ℕ} {E M : ℝ} (h : Fam a S E M) (hev : Even (a 0 + a 1 + a 2 + a 3 + a 4)) {x : ℤ} (hx : (x - a 1 - a 2) % 2 = 0) (h1 : 2 * E + S + 1 ≤ x) (h2 : x + S + 2 ≤ M) (g : ℤ → ℝ) :
    ∑ p : Gs a, (if p.1.1 = x then g (x - p.1.2) else 0) = ∑ n ∈ range (S + 1), g (2 * n - S) := by
  rw [← sum_filter]
  refine sum_bij' (i := fun p _ => ((S + (x - p.1.2)) / 2).toNat) (j := fun n hn => ⟨(x, x - (2 * n - S)), mid_site h hev hx (by have := mem_range.1 hn; rw [abs_le]; omega) (by omega) h1 h2⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have h3 := (mem_filter.1 hp).2
    have h4 := mem_gridSite.1 p.2
    have hz := h.zero
    rw [mem_range]; omega
  · intro n hn; exact mem_filter.2 ⟨mem_univ _, rfl⟩
  · intro p hp
    have h3 := (mem_filter.1 hp).2
    have h4 := mem_gridSite.1 p.2
    have hz := h.zero
    refine Subtype.ext (Prod.ext h3.symm ?_)
    dsimp only; omega
  · intro n hn; dsimp only; omega
  · intro p hp
    have h3 := (mem_filter.1 hp).2
    have h4 := mem_gridSite.1 p.2
    have hz := h.zero
    congr 1; omega

/-- The columns are real. -/
lemma col_re (S R : ℕ) (s : ℝ) (D : ℤ) : col S R s D = (((col S R s D).re : ℝ) : ℂ) := by
  unfold Middle.col
  split_ifs
  · rw [Complex.ofReal_re]
  · simp

lemma re_sq {S R : ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1) {n : ℕ} (hn : n ≤ S) : (col S R s (2 * n - S)).re ^ 2 = colN S R n ^ 2 := by
  rw [col_eq S R s hn rfl, Complex.ofReal_re, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
  rcases hs with rfl | rfl <;> norm_num

theorem rowF_norm {a : Fin 5 → ℕ} {S : ℕ} {E M : ℝ} (h : Fam a S E M) (hev : Even (a 0 + a 1 + a 2 + a 3 + a 4)) {x : ℤ} (hx : (x - a 1 - a 2) % 2 = 0) (h1 : 2 * E + S + 1 ≤ x) (h2 : x + S + 2 ≤ M)
    (R : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) : ‖rowF a R s x‖ ^ 2 = kap S R := by
  rw [EuclideanSpace.norm_sq_eq]
  have h3 := row_sum h hev hx h1 h2 fun D => (col S R s D).re ^ 2
  rw [sum_congr rfl fun n hn => re_sq hs (by have := mem_range.1 hn; omega)] at h3
  refine Eq.trans (sum_congr rfl fun p _ => ?_) h3
  change ‖(if p.1.1 = x then col (a 0) R s (p.1.1 - p.1.2) else 0)‖ ^ 2 = _
  split_ifs with hp
  · rw [hp, h.zero, col_re, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re]
  · simp

/-- **The pair `(2, 3)` between two columns.** -/
theorem row_link (S : ℕ) (E : ℝ) (hE : 0 ≤ E) : ∃ C K : ℝ, 0 ≤ C ∧ 1 ≤ K ∧ ∀ (a : Fin 5 → ℕ) (M : ℝ), Fam a S E M → Even (a 0 + a 1 + a 2 + a 3 + a 4) → ∀ w : Matrix (Gs a) (Gs a) ℂ, (∀ p r : Gs a, r.1.1 = p.1.1 + 2 → w p r = (wm a p.1 r.1 : ℂ)) →
    ∀ R : ℕ, R ≤ S → ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ x : ℤ, (x - a 1 - a 2) % 2 = 0 → K ≤ x → x + K ≤ M / 2 →
      ∃ T : ℝ, inner ℂ (rowF a R s x) (toEuclideanLin w (rowF a R s (x + 2))) = (T : ℂ) ∧ T ≤ -(M ^ 2 / 100) + C * (M + M ^ 2 / (x : ℝ) ^ 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := wm_split S E hE
  choose W hW0 hW using fun R => col_bound S R
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ R ≤ S, W R ≤ B :=
    ⟨∑ R ∈ range (S + 1), W R, sum_nonneg fun R _ => hW0 R, fun R hR => single_le_sum (f := W) (fun R _ => hW0 R) (mem_range.2 (by omega))⟩
  have hc0 : 0 ≤ casR S := by unfold casR; positivity
  have hs0 : (0 : ℝ) ≤ S := S.cast_nonneg
  refine ⟨(2 * S + 1) * ((2 * S + 1) * (C₁ * B ^ 2)), 4 * (E + S + 3) + 2 * S + 8 * (casR S + 1), by positivity, by linarith, fun a M hF hev w hw R hR s hs x hx hxK hxM => ?_⟩
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hM := hF.big
  have hM0 : 0 < M := by linarith
  have hz := hF.zero
  have hx0 : (0 : ℝ) < x := by linarith
  let c : ℤ → ℝ := fun D => (col S R s D).re
  have hcb : ∀ D, |c D| ≤ B := fun D => (Complex.abs_re_le_norm _).trans ((hW R s hs1 D).trans (hB R hR))
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = C₁ * (M + M ^ 2 / (x : ℝ) ^ 2) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hrow : ∀ (y : ℤ) (p : Gs a), (rowF a R s y) p = (((if p.1.1 = y then c (y - p.1.2) else 0 : ℝ)) : ℂ) := fun y p => by
    change (if p.1.1 = y then col (a 0) R s (p.1.1 - p.1.2) else 0) = _
    split_ifs with hp
    · rw [hp, hz]; exact col_re S R s _
    · simp
  -- the double sum
  let t : Gs a → Gs a → ℝ := fun p r => if p.1.1 = x then (if r.1.1 = x + 2 then c (x - p.1.2) * wm a p.1 r.1 * c (x + 2 - r.1.2) else 0) else 0
  refine ⟨∑ p, ∑ r, t p r, ?_, ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ p, (∑ r, w p r * (rowF a R s (x + 2)) r) * star ((rowF a R s x) p) = _
    push_cast
    refine sum_congr rfl fun p _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun r _ => ?_
    rw [hrow, hrow]
    simp only [t]
    by_cases hp : p.1.1 = x
    · by_cases hr : r.1.1 = x + 2
      · rw [ite_eq_left hp, ite_eq_left hr, ite_eq_left hp, ite_eq_left hr, hw p r (by rw [hp, hr]), Complex.star_def, Complex.conj_ofReal]; push_cast; ring
      · rw [ite_eq_right hr, ite_eq_left hp, ite_eq_left hp, ite_eq_right hr]; simp
    · rw [ite_eq_right hp, ite_eq_right hp]; simp
  · -- one row
    have hone : ∀ p : Gs a, ∑ r, t p r ≤ if p.1.1 = x then -(M ^ 2 / 100) * c (x - p.1.2) ^ 2 + (2 * S + 1) * (G * B ^ 2) else 0 := by
      intro p
      by_cases hp : p.1.1 = x
      · have hp0 := mem_gridSite.1 p.2
        have hD : |x - p.1.2| ≤ S := by rw [abs_le]; omega
        have hsite : (x + 2, p.1.2 + 2) ∈ Gs a := mid_site hF hev (by omega) (by rw [abs_le]; omega) (by omega) (by push_cast; linarith) (by push_cast; linarith)
        rw [ite_eq_left hp]
        have hterm : ∀ r : Gs a, t p r ≤ (if r = ⟨_, hsite⟩ then -(M ^ 2 / 100) * c (x - p.1.2) ^ 2 else 0) + if r.1.1 = x + 2 then G * B ^ 2 else 0 := by
          intro r
          simp only [t]
          rw [ite_eq_left hp]
          by_cases hr : r.1.1 = x + 2
          · rw [ite_eq_left hr, ite_eq_left hr]
            have hr0 := mem_gridSite.1 r.2
            obtain ⟨g1, g2⟩ := h1 a M hF p.1 r.1 (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega) (by rw [hp]; linarith) (by rw [hp]; linarith)
            by_cases hc : r.1.2 = p.1.2 + 2
            · rw [ite_eq_left (Subtype.ext (Prod.ext hr hc)), hc, show x + 2 - (p.1.2 + 2) = x - p.1.2 by ring]
              have := mul_le_mul_of_nonneg_right (g1 hc) (sq_nonneg (c (x - p.1.2)))
              have h0 : 0 ≤ G * B ^ 2 := by positivity
              linarith [show c (x - p.1.2) * wm a p.1 r.1 * c (x - p.1.2) = wm a p.1 r.1 * c (x - p.1.2) ^ 2 by ring]
            · rw [ite_eq_right (fun h => hc (congrArg (fun q : Gs a => q.1.2) h)), zero_add]
              have g3 := g2 hc
              rw [hp, ← hG] at g3
              refine (le_abs_self _).trans ?_
              rw [abs_mul, abs_mul]
              calc _ ≤ B * G * B := mul_le_mul (mul_le_mul (hcb _) g3 (abs_nonneg _) hB0) (hcb _) (abs_nonneg _) (by positivity)
                _ = _ := by ring
          · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right (fun h => hr (congrArg (fun q : Gs a => q.1.1) h)), add_zero]
        refine (sum_le_sum fun r _ => hterm r).trans ?_
        rw [sum_add_distrib, sum_ite_eq' univ, ite_eq_left (mem_univ _), ← sum_filter, sum_const, nsmul_eq_mul]
        have : (((univ.filter fun r : Gs a => r.1.1 = x + 2).card : ℕ) : ℝ) ≤ 2 * S + 1 := by have := card_row a (x + 2); rw [hz] at this; exact_mod_cast this
        gcongr
      · rw [ite_eq_right hp]
        refine le_of_eq (sum_eq_zero fun r _ => ?_)
        simp only [t]; rw [ite_eq_right hp]
    refine (sum_le_sum fun p _ => hone p).trans ?_
    rw [row_sum hF hev hx (by linarith) (by linarith) fun D => -(M ^ 2 / 100) * c D ^ 2 + (2 * S + 1) * (G * B ^ 2), sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum,
      sum_congr rfl fun n hn => re_sq hs (by have := mem_range.1 hn; omega)]
    have h3 := one_le_kap S R
    unfold kap at h3
    have h4 : M ^ 2 / 100 * 1 ≤ M ^ 2 / 100 * ∑ n ∈ range (S + 1), colN S R n ^ 2 := by gcongr
    have h5 : (((S + 1 : ℕ) : ℝ)) * ((2 * S + 1) * (G * B ^ 2)) ≤ (2 * S + 1) * ((2 * S + 1) * (G * B ^ 2)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      push_cast; linarith
    rw [hG] at h5 ⊢
    linarith [show (2 * S + 1 : ℝ) * ((2 * S + 1) * (C₁ * (M + M ^ 2 / (x : ℝ) ^ 2) * B ^ 2)) = (2 * S + 1) * ((2 * S + 1) * (C₁ * B ^ 2)) * (M + M ^ 2 / (x : ℝ) ^ 2) by ring]

end PairingMeasurements.StateSite

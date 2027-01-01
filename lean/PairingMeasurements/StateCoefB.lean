/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the coordinates of a wave on the grid in the basis of a sector (`wave_coef`).
-/
import PairingMeasurements.StateCoef

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings.Wave PairingMeasurements.State Form SectorRow Radial
open ConservedQuantity.Middle (nu site_pos col_bound)

/-- The size of the error at the label `i`. -/
noncomputable def er (M : ℝ) (i : ℕ) : ℝ := 1 / (1 + (i : ℝ)) + 1 / √M

lemma er_nonneg (M : ℝ) (i : ℕ) : 0 ≤ er M i := by unfold er; positivity

/-- A wave on one row. -/
lemma wave_row (S : ℕ) (hS : 0 < S) (al B C₀ : ℝ) (hal : 0 ≤ al) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin 5 → ℕ) (M : ℝ), a 0 = S → ∀ (R : ℕ) (σ p : ℝ), |p| ≤ 1 →
    (∀ D, ‖Middle.col S R σ D‖ ≤ B) → (∀ D, ‖Middle.col S R (-σ) D‖ ≤ B) → ∀ α β : ℂ, ‖α‖ = 1 → ‖β‖ = 1 → ∀ F : EuclideanSpace ℂ (Gs a),
      (∀ q : Gs a, ‖F q - (α * wf p (nu q.1) * Middle.col S R σ (q.1.1 - q.1.2) + β * wf (-p) (nu q.1) * Middle.col S R (-σ) (q.1.1 - q.1.2))‖ ≤ C₀ * (1 / nu q.1 + 1 / √M)) →
      ∀ (i : ℕ) (x : ℤ), (x : ℝ) = 2 * (al + i) → ∀ q : Gs a, q.1.1 = x →
        ‖(F - ((α * wf p (1 + i)) • rowF a R σ x + (β * wf (-p) (1 + i)) • rowF a R (-σ) x)) q‖ ≤ C * er M i := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (S : ℝ) := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by rw [hs]; exact_mod_cast hS
  refine ⟨C₀ * (s + 4) + 4 * (al + 1 + s) * (s + 4) ^ 2 * B, by positivity, fun a M hz R σ p hp h1 h2 α β hα hβ F hF i x hx q hq => ?_⟩
  have hi : (0 : ℝ) ≤ i := i.cast_nonneg
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 + (i : ℝ) := ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by linarith
  have hq0 := mem_gridSite.1 q.2
  have hD : |q.1.1 - q.1.2| ≤ S := by rw [abs_le]; omega
  have hD' : |(q.1.1 : ℝ) - q.1.2| ≤ s := by rw [hs]; exact_mod_cast hD
  obtain ⟨d1, d2⟩ := abs_le.1 hD'
  have hn : nu q.1 = u + (al - 1 / 2 - ((q.1.1 : ℝ) - q.1.2) / 4) := by
    have : (q.1.1 : ℝ) = 2 * (al + i) := by rw [hq, hx]
    unfold Middle.nu; rw [hu]; linarith
  have hn2 : 1 / 2 < nu q.1 := site_pos (hz ▸ hS) q.2
  have hx0 : u / (s + 4) ≤ nu q.1 := by
    rw [div_le_iff₀ (by positivity)]
    rcases le_total u ((s + 4) / 2) with h | h
    · nlinarith
    · have : u / 2 ≤ nu q.1 := by rw [hn]; linarith
      nlinarith
  have hx1 : u / (s + 4) ≤ u := div_le_self (by linarith) (by linarith)
  have hx00 : 0 < u / (s + 4) := by positivity
  have hdiff : |nu q.1 - u| ≤ al + 1 + s := by rw [hn, abs_le]; constructor <;> linarith
  have hw : ∀ p, |p| ≤ 1 → ‖wf p (nu q.1) - wf p u‖ ≤ 2 * (al + 1 + s) * (s + 4) ^ 2 * (1 / u) := fun p hp => by
    refine (wf_near hp hx00 hx0 hx1).trans ?_
    have h3 : 1 / (u / (s + 4) * √(u / (s + 4))) ≤ (s + 4) ^ 2 * (1 / u) := by
      have h4 : 1 / (s + 4) ≤ √(u / (s + 4)) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc 1 / (u / (s + 4) * √(u / (s + 4))) ≤ 1 / (u / (s + 4) * (1 / (s + 4))) := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h4 hx00.le)
        _ = _ := by field_simp
    rw [div_eq_mul_one_div]
    calc 2 * |nu q.1 - u| * _ ≤ 2 * (al + 1 + s) * ((s + 4) ^ 2 * (1 / u)) := mul_le_mul (by linarith) h3 (by positivity) (by positivity)
      _ = _ := by ring
  have hrow : ∀ τ : ℝ, (rowF a R τ x) q = Middle.col S R τ (q.1.1 - q.1.2) := fun τ => by
    change (if q.1.1 = x then Middle.col (a 0) R τ (q.1.1 - q.1.2) else 0) = _
    rw [ite_eq_left hq, hz]
  change ‖F q - (α * wf p (1 + i) * (rowF a R σ x) q + β * wf (-p) (1 + i) * (rowF a R (-σ) x) q)‖ ≤ _
  rw [hrow, hrow, ← hu]
  have b1 := hF q
  have b2 := hw p hp
  have b3 := hw (-p) (by rw [abs_neg]; exact hp)
  have c1 := h1 (q.1.1 - q.1.2)
  have c2 := h2 (q.1.1 - q.1.2)
  generalize Middle.col S R σ (q.1.1 - q.1.2) = k1 at *
  generalize Middle.col S R (-σ) (q.1.1 - q.1.2) = k2 at *
  have b4 : C₀ * (1 / nu q.1 + 1 / √M) ≤ C₀ * (s + 4) * (1 / u + 1 / √M) := by
    have h3 : 1 / nu q.1 ≤ (s + 4) * (1 / u) := by
      calc 1 / nu q.1 ≤ 1 / (u / (s + 4)) := one_div_le_one_div_of_le hx00 hx0
        _ = _ := by field_simp
    have h4 : 0 ≤ 1 / √M := by positivity
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₀
    nlinarith
  rw [show F q - (α * wf p u * k1 + β * wf (-p) u * k2) = (F q - (α * wf p (nu q.1) * k1 + β * wf (-p) (nu q.1) * k2)) + (α * (wf p (nu q.1) - wf p u) * k1 + β * (wf (-p) (nu q.1) - wf (-p) u) * k2) by ring]
  refine (norm_add_le _ _).trans ((add_le_add (b1.trans b4) (norm_add_le _ _)).trans ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hα, hβ, one_mul, one_mul]
  have e1 := mul_le_mul b2 c1 (norm_nonneg _) (by positivity)
  have e2 := mul_le_mul b3 c2 (norm_nonneg _) (by positivity)
  unfold er
  rw [← hu]
  have h5 : 0 ≤ 4 * (al + 1 + s) * (s + 4) ^ 2 * B * (1 / √M) := by positivity
  linarith

set_option maxHeartbeats 800000 in
/-- **The coordinates of a wave.** -/
theorem wave_coef (S : ℕ) (hS : 0 < S) (E al C₀ : ℝ) (hE : 0 ≤ E) (hal : 0 ≤ al) (hC₀ : 0 ≤ C₀) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin 5 → ℕ) (M : ℝ), Fam a S E M → Even (a 0 + a 1 + a 2 + a 3 + a 4) →
    ∀ (U : EuclideanSpace ℂ (Gs a) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex a)) (w : Matrix (Gs a) (Gs a) ℂ), IsIso a U →
    (∀ v, toEuclideanLin (pairCas a 0 4) (U v) = U (toEuclideanLin (of fun p r : Gs a => (xm a p.1 r.1 : ℂ)) v)) →
    (∀ v, toEuclideanLin (pairCas a 2 3) (U v) = U (toEuclideanLin w v)) → (∀ p r : Gs a, r.1.1 = p.1.1 + 2 → w p r = (wm a p.1 r.1 : ℂ)) →
    ∀ R : ℕ, 0 < R → R ≤ S → R % 2 = S % 2 → ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ p : ℝ, |p| ≤ 1 → ∀ α β : ℂ, ‖α‖ = 1 → ‖β‖ = 1 → ∀ F : EuclideanSpace ℂ (Gs a),
      (∀ q : Gs a, ‖F q - (α * wf p (nu q.1) * Middle.col S R σ (q.1.1 - q.1.2) + β * wf (-p) (nu q.1) * Middle.col S R (-σ) (q.1.1 - q.1.2))‖ ≤ C₀ * (1 / nu q.1 + 1 / √M)) →
      ∀ (y : ℕ) (D : Dat) (e : ℕ → SpinIndex a → ℂ), D.al = al → Frame a y (pairCas a 1 2) (pairCas a 2 3) D e → (∀ v ∈ secSp a y, toEuclideanLin (pairCas a 2 3) v ∈ secSp a y) →
        ((y : ℝ) = a 4 - σ * R → ∃ c : ℂ, ‖c‖ ≤ C ∧ ∀ i < D.n, ‖co e (U F) i - c * wf p (1 + i)‖ ≤ C * er M i) ∧
        ((y : ℝ) ≠ a 4 - σ * R → (y : ℝ) ≠ a 4 + σ * R → ∀ i < D.n, ‖co e (U F) i‖ ≤ C * er M i) := by
  choose W hW0 hW using fun R => col_bound S R
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ R ≤ S, W R ≤ B :=
    ⟨∑ R ∈ range (S + 1), W R, sum_nonneg fun R _ => hW0 R, fun R hR => single_le_sum (f := W) (fun R _ => hW0 R) (mem_range.2 (by omega))⟩
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ R ≤ S, √(kap S R) ≤ κ :=
    ⟨∑ R ∈ range (S + 1), √(kap S R), sum_nonneg fun R _ => Real.sqrt_nonneg _, fun R hR => single_le_sum (f := fun R => √(kap S R)) (fun R _ => Real.sqrt_nonneg _) (mem_range.2 (by omega))⟩
  obtain ⟨C₁, hC₁, h1⟩ := wave_row S hS al B C₀ hal hB0 hC₀
  obtain ⟨C₂, K₂, hC₂, hK₂, h2⟩ := col_sector S E hE
  obtain ⟨C₃, K₃, η, hC₃, hK₃, hη, hη4, h3⟩ := col_frame S E hE
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = K₂ + K₃ := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (2 * S + 1) * B := ⟨_, rfl⟩
  have hs0 : (0 : ℝ) ≤ S := S.cast_nonneg
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 2 + 2 * (2 * al + 2) := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ, T' = (1 + K) + (2 * al + 2) / η := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hT'0 : 0 ≤ T' := by rw [hT']; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (2 * S + 1) * C₁ + 2 * (C₂ + C₃) * T + (2 * G + κ) * T' := ⟨_, rfl⟩
  refine ⟨κ + Q, by rw [hQ]; positivity, ?_⟩
  intro a M hF hev U w hU hX hW' hw R hR0 hR hR2 σ hσ p hp α β hα hβ F hFw y D e hDal h hpres
  have hM := hF.big
  have hM0 : 0 < M := by linarith
  have hz : (a 0 : ℝ) = S := by rw [hF.zero]
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have hcb : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ D, ‖Middle.col S R τ D‖ ≤ B := fun τ hτ D => (hW R τ (by rcases hτ with rfl | rfl <;> simp) D).trans (hB R hR)
  have hinv : ∀ v, U v ∈ invariantSpace a := fun v => hU.mem _
  -- the terms of one row
  have hsplit : ∀ i < D.n, ∀ x : ℤ, (x : ℝ) = 2 * D.ell i →
      ‖co e (U F) i - (α * wf p (1 + i) * co e (U (rowF a R σ x)) i + β * wf (-p) (1 + i) * co e (U (rowF a R (-σ) x)) i)‖ ≤ (2 * S + 1) * C₁ * er M i := fun i hi x hx => by
    have g1 := h1 a M hF.zero R σ p hp (hcb σ hσ) (hcb (-σ) hσ') α β hα hβ F hFw i x (by rw [hx]; unfold Dat.ell; rw [hDal])
    have g2 := co_row hU h hi hx _ (mul_nonneg hC₁ (er_nonneg M i)) g1
    rw [hz, ← mul_assoc] at g2
    refine le_of_eq_of_le ?_ g2
    congr 1
    simp only [co_inner, map_sub, map_add, map_smul, inner_sub_right, inner_add_right, inner_smul_right]
  have hgb : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → ∀ i < D.n, ∀ x : ℤ, (x : ℝ) = 2 * D.ell i → ‖co e (U (rowF a R τ x)) i‖ ≤ G := fun τ hτ i hi x hx => by
    have g2 := co_row hU h hi hx (rowF a R τ x) hB0 fun q hq => by
      change ‖(if q.1.1 = x then Middle.col (a 0) R τ (q.1.1 - q.1.2) else 0)‖ ≤ B
      rw [ite_eq_left hq, hF.zero]; exact hcb τ hτ _
    rw [hz] at g2; rw [hG]; exact g2
  -- sizes
  have hub : ∀ i < D.n, (1 : ℝ) + i ≤ 2 * M := fun i hi => by
    obtain ⟨x, hx, -, hx2⟩ := exists_row hU h hi
    have n1 := abs_le.1 (hF.near 1 (by decide)); have n2 := abs_le.1 (hF.near 2 (by decide))
    have : (x : ℝ) ≤ a 1 + a 2 := by exact_mod_cast hx2
    rw [hx] at this; unfold Dat.ell at this; rw [hDal] at this
    linarith
  have hsM : 0 < √M := Real.sqrt_pos.2 hM0
  have hsM2 := Real.sq_sqrt hM0.le
  have hsmall : ∀ i < D.n, ∀ x : ℤ, (x : ℝ) = 2 * D.ell i → 1 ≤ (x : ℝ) → (√(1 + (i : ℝ)))⁻¹ * (1 / x + x / M) ≤ T * er M i := fun i hi x hx x1 => by
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have hu2 := hub i hi
    have hx' : (x : ℝ) = 2 * (al + i) := by rw [hx]; unfold Dat.ell; rw [hDal]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(1 + (i : ℝ)) := ⟨_, rfl⟩
    have hr2 : r ^ 2 = 1 + i := by rw [hr]; exact Real.sq_sqrt (by positivity)
    have hr1 : 1 ≤ r := by rw [hr, Real.one_le_sqrt]; linarith
    have hrM : r ≤ 2 * √M := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hsM2, hr2]; linarith
    have q1 : r⁻¹ * (1 / x) ≤ 2 * (1 / (1 + (i : ℝ))) := by
      have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      calc r⁻¹ * (1 / x) ≤ 1 * (1 / x) := by gcongr
        _ ≤ _ := by rw [one_mul, mul_one_div, div_le_div_iff₀ (by linarith) (by positivity)]; linarith
    have q2 : r⁻¹ * (x / M) ≤ 2 * (2 * al + 2) * (1 / √M) := by
      have e1 : (x : ℝ) ≤ (2 * al + 2) * r ^ 2 := by rw [hr2, hx']; nlinarith
      calc r⁻¹ * (x / M) ≤ r⁻¹ * ((2 * al + 2) * r ^ 2 / M) := by gcongr
        _ = (2 * al + 2) * (r / M) := by field_simp
        _ ≤ (2 * al + 2) * (2 * √M / M) := by gcongr
        _ = _ := by rw [mul_div_assoc, show √M / M = 1 / √M by rw [div_eq_div_iff hM0.ne' hsM.ne', ← sq, hsM2, one_mul]]; ring
    have q3 : 0 ≤ 1 / (1 + (i : ℝ)) := by positivity
    have q4 : 0 ≤ 1 / √M := by positivity
    rw [← hr, mul_add, hT]; unfold er
    have q5 : 0 ≤ (2 * (2 * al + 2)) * (1 / (1 + (i : ℝ))) := by positivity
    linarith
  have hbad : ∀ i < D.n, ∀ x : ℤ, (x : ℝ) = 2 * D.ell i → ¬(K ≤ (x : ℝ) ∧ (x : ℝ) ≤ η * M) → (√(1 + (i : ℝ)))⁻¹ ≤ T' * er M i := fun i hi x hx hb => by
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have hx' : (x : ℝ) = 2 * (al + i) := by rw [hx]; unfold Dat.ell; rw [hDal]
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √(1 + (i : ℝ)) := ⟨_, rfl⟩
    have hr2 : r ^ 2 = 1 + i := by rw [hr]; exact Real.sq_sqrt (by positivity)
    have hr1 : 1 ≤ r := by rw [hr, Real.one_le_sqrt]; linarith
    have q3 : 0 ≤ 1 / (1 + (i : ℝ)) := by positivity
    have q4 : 0 ≤ 1 / √M := by positivity
    have hT1 : 1 + K ≤ T' := by rw [hT']; exact le_add_of_nonneg_right (by positivity)
    have hT2 : (2 * al + 2) / η ≤ T' := by rw [hT']; exact le_add_of_nonneg_left (by positivity)
    rw [← hr]; unfold er
    rcases not_and_or.1 hb with h4 | h4
    · push Not at h4
      have q5 : r⁻¹ ≤ (1 + K) * (1 / (1 + (i : ℝ))) := by
        rw [← hr2, mul_one_div, le_div_iff₀ (by positivity), show r⁻¹ * r ^ 2 = r by field_simp]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hT1 q3, mul_nonneg hT'0 q4]
    · push Not at h4
      obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (2 * al + 2) / η := ⟨_, rfl⟩
      have hg1 : 1 ≤ g := by rw [hg, le_div_iff₀ hη]; linarith
      have e1 : (x : ℝ) ≤ (2 * al + 2) * r ^ 2 := by rw [hr2, hx']; nlinarith
      have e2 : M ≤ g * r ^ 2 := by rw [hg, div_mul_eq_mul_div, le_div_iff₀ hη]; linarith
      have q5 : √M ≤ g * r := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [sq_nonneg r]
      have q6 : r⁻¹ ≤ g * (1 / √M) := by
        rw [mul_one_div, le_div_iff₀ hsM, inv_mul_le_iff₀ (by linarith)]; linarith
      rw [← hg] at hT2
      nlinarith [mul_le_mul_of_nonneg_right hT2 q4, mul_nonneg hT'0 q3]
  have hwn : ∀ p (i : ℕ), ‖wf p (1 + i)‖ = (√(1 + (i : ℝ)))⁻¹ := fun p i => wf_norm _ _
  -- the columns of the other sectors
  have hoth : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → (y : ℝ) ≠ a 4 - τ * R → ∀ i < D.n, ∀ x : ℤ, (x : ℝ) = 2 * D.ell i → K ≤ (x : ℝ) → (x : ℝ) ≤ η * M → ‖co e (U (rowF a R τ x)) i‖ ≤ (C₂ + C₃) * (1 / x + x / M) := fun τ hτ hy i hi x hx x1 x2 => by
    have hx0 : 0 < (x : ℝ) := by linarith
    have hx4 : η * M ≤ M / 4 := by nlinarith
    have g1 := h2 a M hF hev U hX R hR hR2 τ hτ x (by linarith) (by linarith)
    refine (col_other h hy (hinv _) g1 hi).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have her := er_nonneg M
  have hQs : ∀ i, (2 * S + 1) * C₁ * er M i + 2 * (C₂ + C₃) * (T * er M i) ≤ (κ + Q) * er M i ∧ (2 * S + 1) * C₁ * er M i + (2 * G + κ) * (T' * er M i) ≤ (κ + Q) * er M i := fun i => by
    have q1 : 0 ≤ κ * er M i := mul_nonneg hκ0 (her i)
    have q2 : 0 ≤ 2 * (C₂ + C₃) * (T * er M i) := mul_nonneg (by positivity) (mul_nonneg hT0 (her i))
    have q3 : 0 ≤ (2 * G + κ) * (T' * er M i) := mul_nonneg (by positivity) (mul_nonneg hT'0 (her i))
    rw [hQ]; constructor <;> linarith
  constructor
  · intro hy
    obtain ⟨ζ, hζ, h4⟩ := h3 a M hF hev U w hU hX hW' hw R hR hR2 σ hσ y D e hy h hpres
    have hy' : (y : ℝ) ≠ a 4 - -σ * R := fun h5 => by
      have hR0' : (0 : ℝ) < R := by exact_mod_cast hR0
      have h6 : σ * R = 0 := by linarith
      rcases hσ with rfl | rfl <;> linarith
    have hκR := hκ R hR
    have hκR0 := Real.sqrt_nonneg (kap S R)
    refine ⟨((√(kap S R) : ℝ) : ℂ) * ζ * α, ?_, fun i hi => ?_⟩
    · rw [norm_mul, norm_mul, hζ, hα, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hκR0]
      exact hκR.trans (le_add_of_nonneg_right (by rw [hQ]; positivity))
    obtain ⟨x, hx, -, -⟩ := exists_row hU h hi
    have s1 := hsplit i hi x hx
    have hr0 : 0 ≤ (√(1 + (i : ℝ)))⁻¹ := by positivity
    by_cases hgood : K ≤ (x : ℝ) ∧ (x : ℝ) ≤ η * M
    · obtain ⟨x1, x2⟩ := hgood
      obtain ⟨t, t1, t2⟩ := h4 i hi x hx (by linarith) x2
      have s2 := hoth (-σ) hσ' hy' i hi x hx x1 x2
      have s3 := hsmall i hi x hx (by linarith)
      have hx0 : 0 < (x : ℝ) := by linarith
      have hεp : 0 ≤ 1 / (x : ℝ) + x / M := by positivity
      have t3 : |t - √(kap S R)| ≤ (C₂ + C₃) * (1 / x + x / M) := t2.trans (mul_le_mul_of_nonneg_right (by linarith) hεp)
      rw [t1] at s1
      generalize co e (U (rowF a R (-σ) x)) i = g2 at *
      rw [show co e (U F) i - ((√(kap S R) : ℝ) : ℂ) * ζ * α * wf p (1 + i) = (co e (U F) i - (α * wf p (1 + i) * ((t : ℂ) * ζ) + β * wf (-p) (1 + i) * g2)) +
        (α * wf p (1 + i) * (((t - √(kap S R) : ℝ) : ℂ) * ζ) + β * wf (-p) (1 + i) * g2) by push_cast; ring]
      refine (norm_add_le _ _).trans ((add_le_add s1 (norm_add_le _ _)).trans (le_trans ?_ (hQs i).1))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hα, hβ, hζ, hwn, hwn, one_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have q1 := mul_le_mul_of_nonneg_left t3 hr0
      have q2 := mul_le_mul_of_nonneg_left s2 hr0
      have q3 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ 2 * (C₂ + C₃))
      linarith
    · have s2 := hbad i hi x hx hgood
      have g1 := hgb σ hσ i hi x hx
      have g2 := hgb (-σ) hσ' i hi x hx
      generalize co e (U (rowF a R (-σ) x)) i = v2 at *
      generalize co e (U (rowF a R σ x)) i = v1 at *
      rw [show co e (U F) i - ((√(kap S R) : ℝ) : ℂ) * ζ * α * wf p (1 + i) = (co e (U F) i - (α * wf p (1 + i) * v1 + β * wf (-p) (1 + i) * v2)) +
        (α * wf p (1 + i) * v1 + β * wf (-p) (1 + i) * v2 - ((√(kap S R) : ℝ) : ℂ) * ζ * α * wf p (1 + i)) by ring]
      refine (norm_add_le _ _).trans ((add_le_add s1 ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _))).trans (le_trans ?_ (hQs i).2))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hα, hβ, hζ, hwn, hwn, one_mul, mul_one, mul_one, Complex.norm_real, Real.norm_of_nonneg hκR0]
      have q1 := mul_le_mul_of_nonneg_left g1 hr0
      have q2 := mul_le_mul_of_nonneg_left g2 hr0
      have q3 := mul_le_mul_of_nonneg_left hκR hr0
      have q4 := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ 2 * G + κ)
      linarith
  · intro hy1 hy2 i hi
    obtain ⟨x, hx, -, -⟩ := exists_row hU h hi
    have s1 := hsplit i hi x hx
    have hr0 : 0 ≤ (√(1 + (i : ℝ)))⁻¹ := by positivity
    have hy2' : (y : ℝ) ≠ a 4 - -σ * R := fun h5 => hy2 (by linarith)
    have hsum : ‖co e (U F) i‖ ≤ (2 * S + 1) * C₁ * er M i + ((√(1 + (i : ℝ)))⁻¹ * ‖co e (U (rowF a R σ x)) i‖ + (√(1 + (i : ℝ)))⁻¹ * ‖co e (U (rowF a R (-σ) x)) i‖) := by
      have q0 := norm_add_le (co e (U F) i - (α * wf p (1 + i) * co e (U (rowF a R σ x)) i + β * wf (-p) (1 + i) * co e (U (rowF a R (-σ) x)) i))
        (α * wf p (1 + i) * co e (U (rowF a R σ x)) i + β * wf (-p) (1 + i) * co e (U (rowF a R (-σ) x)) i)
      rw [sub_add_cancel] at q0
      refine q0.trans (add_le_add s1 ((norm_add_le _ _).trans (le_of_eq ?_)))
      rw [norm_mul, norm_mul, norm_mul, norm_mul, hα, hβ, hwn, hwn, one_mul]
    by_cases hgood : K ≤ (x : ℝ) ∧ (x : ℝ) ≤ η * M
    · obtain ⟨x1, x2⟩ := hgood
      have s3 := hsmall i hi x hx (by linarith)
      have q1 := mul_le_mul_of_nonneg_left (hoth σ hσ hy1 i hi x hx x1 x2) hr0
      have q2 := mul_le_mul_of_nonneg_left (hoth (-σ) hσ' hy2' i hi x hx x1 x2) hr0
      have q3 := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ 2 * (C₂ + C₃))
      refine hsum.trans (le_trans ?_ (hQs i).1)
      linarith
    · have s2 := hbad i hi x hx hgood
      have q1 := mul_le_mul_of_nonneg_left (hgb σ hσ i hi x hx) hr0
      have q2 := mul_le_mul_of_nonneg_left (hgb (-σ) hσ' i hi x hx) hr0
      have q4 := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ 2 * G + κ)
      have q5 : 0 ≤ (√(1 + (i : ℝ)))⁻¹ * κ := mul_nonneg hr0 hκ0
      refine hsum.trans (le_trans ?_ (hQs i).2)
      linarith

end PairingMeasurements.StateSite

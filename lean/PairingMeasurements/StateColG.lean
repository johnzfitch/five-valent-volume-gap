/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: in the middle rows a column of the wave is a positive multiple of the basis vector of its sector, up to one
phase for all rows (`col_frame`).
-/
import PairingMeasurements.StateColF

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings.Wave PairingMeasurements.State Form SectorRow Radial

/-- A negative link fixes the phase of the next vector. -/
lemma link_phase {a : Fin 5 → ℕ} {y : ℕ} {D : Dat} {e : ℕ → SpinIndex a → ℂ} (h : Frame a y (pairCas a 1 2) (pairCas a 2 3) D e)
    (hpres : ∀ v ∈ secSp a y, toEuclideanLin (pairCas a 2 3) v ∈ secSp a y) {i : ℕ} (hi : i + 1 < D.n) {f f' : EuclideanSpace ℂ (SpinIndex a)} (hf : f ∈ invariantSpace a) (hf' : f' ∈ invariantSpace a)
    {c c' : ℂ} (h1 : pr a y f = c • eb e i) (h2 : pr a y f' = c' • eb e (i + 1)) (hc : c ≠ 0) (hz1 : (starRingEnd ℂ) ((starRingEnd ℂ) c * c') = (starRingEnd ℂ) c * c') {T B : ℝ}
    (hT : inner ℂ f (toEuclideanLin (pairCas a 2 3) f') = (T : ℂ)) (hB : ‖(inner ℂ (f - pr a y f) (toEuclideanLin (pairCas a 2 3) (f' - pr a y f')) : ℂ)‖ ≤ B) (hTB : T + B < 0) :
    ∃ r : ℝ, 0 < r ∧ c' = r * c := by
  have hi' : i < D.n := by omega
  have s1 := link_split hpres _ _ hf hf'
  rw [hT, h1, h2, map_smul, inner_smul_left, inner_smul_right, ← h1, ← h2] at s1
  have s2 : (inner ℂ (eb e i) (toEuclideanLin (pairCas a 2 3) (eb e (i + 1))) : ℂ) = (tri D i (i + 1) : ℂ) := by
    rw [← co_inner]
    change star (e i) ⬝ᵥ (pairCas a 2 3 *ᵥ e (i + 1)) = _
    rw [h.trid i hi' (e (i + 1)), sum_eq_single_of_mem (i + 1) (mem_range.2 hi) fun j hj hne => ?_]
    · rw [h.orth _ hi _ hi, ite_eq_left rfl, mul_one]
    · rw [h.orth j (mem_range.1 hj) _ hi, ite_eq_right hne, mul_zero]
  have ht0 : tri D i (i + 1) < 0 := by
    unfold tri
    rw [ite_eq_right (by omega), ite_eq_left rfl, neg_lt_zero, Real.sqrt_pos]
    exact mul_pos (D.cb_pos hi) (D.ca_pos hi)
  rw [s2] at s1
  generalize (inner ℂ (f - pr a y f) (toEuclideanLin (pairCas a 2 3) (f' - pr a y f')) : ℂ) = q at *
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (starRingEnd ℂ) (c) * c' := ⟨_, rfl⟩
  rw [← hz] at hz1
  have hz2 : z = (z.re : ℂ) := (Complex.conj_eq_iff_re.1 hz1).symm
  have s3 : (T : ℂ) = z * (tri D i (i + 1) : ℂ) + q := by rw [hz]; linear_combination s1
  have s4 : T = z.re * tri D i (i + 1) + q.re := by
    have := congrArg Complex.re s3
    rw [hz2] at this
    simpa using this
  have s5 := (abs_le.1 ((Complex.abs_re_le_norm q).trans hB)).1
  have hzp : 0 < z.re := by
    by_contra hn
    push Not at hn
    have := mul_nonneg_of_nonpos_of_nonpos hn ht0.le
    linarith
  have hgi := hc
  have hgn : 0 < ‖c‖ ^ 2 := by have := norm_pos_iff.2 hgi; positivity
  refine ⟨z.re / ‖c‖ ^ 2, by positivity, ?_⟩
  have e3 : (starRingEnd ℂ) (c) * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hgn' : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hgn.ne'
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hgn', ← hz2, hz, ← e3]; ring

set_option maxHeartbeats 800000 in
/-- **The columns in the basis of the sector.** -/
theorem col_frame (S : ℕ) (E : ℝ) (hE : 0 ≤ E) : ∃ C K η : ℝ, 0 ≤ C ∧ 1 ≤ K ∧ 0 < η ∧ η ≤ 1 / 4 ∧ ∀ (a : Fin 5 → ℕ) (M : ℝ), Fam a S E M → Even (a 0 + a 1 + a 2 + a 3 + a 4) →
    ∀ (U : EuclideanSpace ℂ (Gs a) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex a)) (w : Matrix (Gs a) (Gs a) ℂ), IsIso a U →
    (∀ v, toEuclideanLin (pairCas a 0 4) (U v) = U (toEuclideanLin (of fun p r : Gs a => (xm a p.1 r.1 : ℂ)) v)) →
    (∀ v, toEuclideanLin (pairCas a 2 3) (U v) = U (toEuclideanLin w v)) → (∀ p r : Gs a, r.1.1 = p.1.1 + 2 → w p r = (wm a p.1 r.1 : ℂ)) →
    ∀ R : ℕ, R ≤ S → R % 2 = S % 2 → ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ (y : ℕ) (D : Dat) (e : ℕ → SpinIndex a → ℂ), (y : ℝ) = a 4 - s * R → Frame a y (pairCas a 1 2) (pairCas a 2 3) D e →
      (∀ v ∈ secSp a y, toEuclideanLin (pairCas a 2 3) v ∈ secSp a y) →
      ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ i < D.n, ∀ x : ℤ, (x : ℝ) = 2 * D.ell i → K ≤ x → x ≤ η * M → ∃ t : ℝ, co e (U (rowF a R s x)) i = (t : ℂ) * ζ ∧ |t - √(kap S R)| ≤ C * (1 / x + x / M) := by
  obtain ⟨C₁, K₁, hC₁, hK₁, h1⟩ := col_sector S E hE
  obtain ⟨C₂, K₂, hC₂, hK₂, h2⟩ := row_link S E hE
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 1 + 4 * C₁ + C₂ := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by linarith
  refine ⟨C₁, 1000 * T * (K₁ + K₂) + 1000 * T + 2 * E + S + 2, 1 / (1000 * T), hC₁, by nlinarith [S.cast_nonneg (α := ℝ)], by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  intro a M hF hev U w hU hX hW hw R hR hR2 s hs y D e hy h hpres
  have hs0 : (0 : ℝ) ≤ S := S.cast_nonneg
  have hM := hF.big
  have hM0 : 0 < M := by linarith
  obtain ⟨v, ω, hv, hsup, hω⟩ := real_basis hU hX hW hw h
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1000 * T * (K₁ + K₂) + 1000 * T + 2 * E + S + 2 := ⟨_, rfl⟩
  rw [← hK]
  have hKK : 1000 * (K₁ + K₂) ≤ 1000 * T * (K₁ + K₂) := by nlinarith
  -- the row of a basis vector
  have hrow : ∀ i < D.n, ∃ x : ℤ, (x : ℝ) = 2 * D.ell i ∧ (x - a 1 - a 2) % 2 = 0 := fun i hi => by
    have h0 : v i ≠ 0 := fun h0 => by
      have h3 := hv i hi
      rw [h0, map_zero] at h3
      have h4 := h.orth i hi i hi
      have h5 : e i = 0 := (congrArg WithLp.ofLp h3).symm
      rw [h5, ite_eq_left rfl] at h4; simp at h4
    obtain ⟨p, hp⟩ : ∃ p, v i p ≠ 0 := by
      by_contra hc; push Not at hc; exact h0 (by ext p; exact hc p)
    exact ⟨p.1.1, hsup i hi p hp, (mem_gridSite.1 p.2).1.2.2.2⟩
  let g : ℕ → ℤ → ℂ := fun i x => co e (U (rowF a R s x)) i
  have hinv : ∀ x, U (rowF a R s x) ∈ invariantSpace a := fun x => hU.mem _
  -- one vector
  have hone : ∀ i < D.n, ∀ x : ℤ, (x : ℝ) = 2 * D.ell i → pr a y (U (rowF a R s x)) = g i x • eb e i := fun i hi x hx => by
    refine pr_one h (hinv x) hi fun j hj hne => ?_
    rw [co_inner, ← hv j hj, U.inner_map_map, inner_grid]
    refine sum_eq_zero fun p _ => ?_
    by_contra h3
    have h4 : v j p ≠ 0 := fun h4 => h3 (by rw [h4, star_zero, zero_mul])
    have h5 : p.1.1 = x := by
      by_contra h5
      exact h3 (by rw [show (rowF a R s x) p = 0 from ite_eq_right h5, mul_zero])
    have h6 := hsup j hj p h4
    rw [h5, hx] at h6
    unfold Dat.ell at h6
    exact hne (by exact_mod_cast (show (j : ℝ) = i by linarith))
  have hebn : ∀ i < D.n, ‖eb e i‖ = 1 := fun i hi => by
    have h4 : (inner ℂ (eb e i) (eb e i) : ℂ) = 1 := by rw [← co_inner]; exact (h.orth i hi i hi).trans (ite_eq_left rfl)
    rw [inner_self_eq_norm_sq_to_K] at h4
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (Complex.ofReal_injective (by push_cast; exact h4))
  -- good rows
  have hgood : ∀ x : ℤ, K ≤ x → (x : ℝ) ≤ 1 / (1000 * T) * M → K₁ ≤ x ∧ x + K₁ ≤ M / 2 ∧ K₂ ≤ x ∧ x + K₂ ≤ M / 2 ∧ 2 * E + S + 1 ≤ x ∧ x + S + 2 ≤ M ∧ C₁ * (1 / x + x / M) ≤ 1 / 100 ∧ (x : ℝ) + 2 ≤ M ∧ 1000 * T * x ≤ M := fun x x1 x2 => by
    have x3 : 1000 * T * x ≤ M := by rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at x2; linarith
    have x0 : 1000 * T ≤ x := by nlinarith
    have x00 : 0 < (x : ℝ) := by linarith
    have x4 : 1000 * (x : ℝ) ≤ 1000 * T * x := by nlinarith
    have x5 : 1 / (x : ℝ) ≤ 1 / (1000 * T) := one_div_le_one_div_of_le (by positivity) x0
    have x6 : (x : ℝ) / M ≤ 1 / (1000 * T) := by rw [div_le_div_iff₀ hM0 (by positivity)]; linarith
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, ?_, by linarith, x3⟩
    calc C₁ * (1 / x + x / M) ≤ T * (1 / (1000 * T) + 1 / (1000 * T)) := mul_le_mul (by linarith) (add_le_add x5 x6) (by positivity) (by linarith)
      _ ≤ 1 / 100 := by field_simp; norm_num
  have hrest : ∀ x : ℤ, K ≤ x → (x : ℝ) ≤ 1 / (1000 * T) * M → ‖U (rowF a R s x) - pr a y (U (rowF a R s x))‖ ≤ C₁ * (1 / x + x / M) := fun x x1 x2 => by
    rw [hy]
    obtain ⟨g1, g2, -⟩ := hgood x x1 x2
    exact h1 a M hF hev U hX R hR hR2 s hs x g1 g2
  have hkap := one_le_kap S R
  have hk1 : 1 ≤ √(kap S R) := by rw [Real.one_le_sqrt]; exact hkap
  -- the modulus
  have hmod : ∀ i < D.n, ∀ x : ℤ, (x : ℝ) = 2 * D.ell i → K ≤ x → (x : ℝ) ≤ 1 / (1000 * T) * M → |‖g i x‖ - √(kap S R)| ≤ C₁ * (1 / x + x / M) := fun i hi x hx x1 x2 => by
    obtain ⟨x', hx', hpar⟩ := hrow i hi
    have hxx : x' = x := by exact_mod_cast hx'.trans hx.symm
    rw [hxx] at hpar
    obtain ⟨-, -, -, -, g5, g6, -⟩ := hgood x x1 x2
    have h3 := rowF_norm hF hev hpar g5 g6 R hs
    have h4 : ‖U (rowF a R s x)‖ = √(kap S R) := by rw [U.norm_map, ← h3, Real.sqrt_sq (norm_nonneg _)]
    have h5 : ‖pr a y (U (rowF a R s x))‖ = ‖g i x‖ := by rw [hone i hi x hx, norm_smul, hebn i hi, mul_one]
    rw [← h4, ← h5, abs_sub_comm]
    exact (abs_norm_sub_norm_le _ _).trans (hrest x x1 x2)
  have hg0 : ∀ i < D.n, ∀ x : ℤ, (x : ℝ) = 2 * D.ell i → K ≤ x → (x : ℝ) ≤ 1 / (1000 * T) * M → g i x ≠ 0 := fun i hi x hx x1 x2 h0 => by
    have h3 := hmod i hi x hx x1 x2
    obtain ⟨-, -, -, -, -, -, g7, -⟩ := hgood x x1 x2
    rw [h0, norm_zero, zero_sub, abs_neg, abs_of_pos (by linarith)] at h3
    linarith
  -- the phase of neighbours
  have hstep : ∀ i, i + 1 < D.n → ∀ x : ℤ, (x : ℝ) = 2 * D.ell i → K ≤ x → ((x + 2 : ℤ) : ℝ) ≤ 1 / (1000 * T) * M → ∃ r : ℝ, 0 < r ∧ g (i + 1) (x + 2) = r * g i x := by
    intro i hi x hx x1 x2
    have hi' : i < D.n := by omega
    have x2' : (x : ℝ) ≤ 1 / (1000 * T) * M := le_trans (by push_cast; linarith) x2
    have x1' : K ≤ ((x + 2 : ℤ) : ℝ) := by push_cast; linarith
    have hx' : ((x + 2 : ℤ) : ℝ) = 2 * D.ell (i + 1) := by push_cast; rw [hx]; unfold Dat.ell; push_cast; ring
    obtain ⟨x'', hx'', hpar⟩ := hrow i hi'
    have hxx : x'' = x := by exact_mod_cast hx''.trans hx.symm
    rw [hxx] at hpar
    obtain ⟨-, -, g3, g4, -, -, g7, -, g9⟩ := hgood x x1 x2'
    obtain ⟨-, -, -, -, -, -, g7', -⟩ := hgood (x + 2) x1' x2
    obtain ⟨T', t1, t2⟩ := h2 a M hF hev w hw R hR s hs x hpar g3 g4
    have x0 : 1000 * T ≤ x := by nlinarith
    have x00 : 0 < (x : ℝ) := by linarith
    have hMT : 1000 * T ≤ M := by nlinarith
    have t3 : T' ≤ -(M ^ 2 / 100) + 2 * (M ^ 2 / 1000) := by
      refine t2.trans ?_
      have q1 : T * M ≤ M ^ 2 / 1000 := by nlinarith
      have q2 : T * (M ^ 2 / (x : ℝ) ^ 2) ≤ M ^ 2 / 1000 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 1000 * T ≤ (x : ℝ) ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg M)]
      have q3 : C₂ * (M + M ^ 2 / (x : ℝ) ^ 2) ≤ T * (M + M ^ 2 / (x : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have r1 := (hrest x x1 x2').trans g7
    have r2 := (hrest (x + 2) x1' x2).trans g7'
    have r3 : ‖(inner ℂ (U (rowF a R s x) - pr a y (U (rowF a R s x))) (toEuclideanLin (pairCas a 2 3) (U (rowF a R s (x + 2)) - pr a y (U (rowF a R s (x + 2))))) : ℂ)‖ ≤ M ^ 2 / 1000 := by
      have n2 := abs_le.1 (hF.near 2 (by decide)); have n3 := abs_le.1 (hF.near 3 (by decide))
      have q1 : (((a 2 : ℝ) + a 3) / 2 * (((a 2 : ℝ) + a 3) / 2 + 1)) ≤ 2 * M ^ 2 := by
        calc _ ≤ (9 * M / 8) * (9 * M / 8) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
          _ ≤ _ := by nlinarith [sq_nonneg M]
      calc _ ≤ _ * _ := norm_inner_le_norm _ _
        _ ≤ 1 / 100 * (2 * M ^ 2 * (1 / 100)) := mul_le_mul r1 ((cas_norm _).trans (mul_le_mul q1 r2 (norm_nonneg _) (by positivity))) (norm_nonneg _) (by norm_num)
        _ ≤ _ := by nlinarith [sq_nonneg M]
    -- the product is real
    have hcF : ∀ z : ℤ, cj (rowF a R s z) = rowF a R s z := fun z => by
      ext p
      change star (if p.1.1 = z then Middle.col (a 0) R s (p.1.1 - p.1.2) else 0) = if p.1.1 = z then Middle.col (a 0) R s (p.1.1 - p.1.2) else 0
      split_ifs
      · rw [col_re, Complex.star_def, Complex.conj_ofReal]
      · simp
    have hreal : ∀ j < D.n, ∀ z : ℤ, (starRingEnd ℂ) ω * g j z = (starRingEnd ℂ) (g j z) := fun j hj z => by
      have e1 : g j z = inner ℂ (v j) (rowF a R s z) := by simp only [g]; rw [co_inner, ← hv j hj, U.inner_map_map]
      have e2 := inner_cj (v j) (rowF a R s z)
      rw [hcF, hω j hj, inner_smul_left, ← e1] at e2
      exact e2
    refine link_phase h hpres hi (hinv x) (hinv (x + 2)) (hone i hi' x hx) (hone (i + 1) hi (x + 2) hx') (hg0 i hi' x hx x1 x2') ?_ (by rw [hW, U.inner_map_map]; exact t1) r3 (by nlinarith [mul_pos hM0 hM0])
    rw [map_mul, Complex.conj_conj, ← hreal i hi' x, ← hreal _ hi (x + 2)]; ring
  -- the phase of all rows
  have hall : ∀ k i, i + k < D.n → ∀ x x' : ℤ, (x : ℝ) = 2 * D.ell i → (x' : ℝ) = 2 * D.ell (i + k) → K ≤ x → (x' : ℝ) ≤ 1 / (1000 * T) * M → ∃ r : ℝ, 0 < r ∧ g (i + k) x' = r * g i x := by
    intro k
    induction k with
    | zero =>
      intro i hi x x' hx hx' _ _
      have : x' = x := by exact_mod_cast hx'.trans hx.symm
      exact ⟨1, one_pos, by rw [this]; simp⟩
    | succ k ih =>
      intro i hi x x' hx hx' x1 x2
      have e1 : ((x' - 2 : ℤ) : ℝ) = 2 * D.ell (i + k) := by push_cast; rw [hx']; unfold Dat.ell; push_cast; ring
      obtain ⟨r, hr, h3⟩ := ih i (by omega) x (x' - 2) hx e1 x1 (le_trans (by push_cast; linarith) x2)
      have hxk : K ≤ ((x' - 2 : ℤ) : ℝ) := x1.trans (by rw [e1, hx]; unfold Dat.ell; push_cast; linarith [k.cast_nonneg (α := ℝ)])
      obtain ⟨r', hr', h4⟩ := hstep (i + k) (by omega) (x' - 2) e1 hxk (by rw [sub_add_cancel]; exact x2)
      rw [sub_add_cancel] at h4
      exact ⟨r' * r, by positivity, by rw [← add_assoc, h4, h3]; push_cast; ring⟩
  by_cases hex : ∃ i < D.n, ∃ x : ℤ, (x : ℝ) = 2 * D.ell i ∧ K ≤ x ∧ (x : ℝ) ≤ 1 / (1000 * T) * M
  · obtain ⟨i₀, hi₀, x₀, hx₀, k1, k2⟩ := hex
    have hn0 := hg0 i₀ hi₀ x₀ hx₀ k1 k2
    have hnp := norm_pos_iff.2 hn0
    refine ⟨g i₀ x₀ / ‖g i₀ x₀‖, by rw [norm_div, Complex.norm_real, norm_norm, div_self hnp.ne'], fun i hi x hx x1 x2 => ⟨‖g i x‖, ?_, hmod i hi x hx x1 x2⟩⟩
    have hr : ∃ r : ℝ, 0 < r ∧ g i x = r * g i₀ x₀ := by
      rcases le_total i₀ i with hc | hc
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
        exact hall k i₀ hi x₀ x hx₀ hx k1 x2
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
        obtain ⟨r, hr, h3⟩ := hall k i hi₀ x x₀ hx hx₀ x1 k2
        have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        exact ⟨r⁻¹, inv_pos.2 hr, by rw [h3, Complex.ofReal_inv, inv_mul_cancel_left₀ hrc]⟩
    obtain ⟨r, hr, h3⟩ := hr
    change g i x = _
    have hnc : ((‖g i₀ x₀‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
    rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    push_cast; field_simp
  · exact ⟨1, norm_one, fun i hi x hx x1 x2 => absurd ⟨i, hi, x, hx, x1, x2⟩ hex⟩

end PairingMeasurements.StateSite

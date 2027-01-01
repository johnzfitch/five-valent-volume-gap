/-
"The Other Conserved Quantity" (`conserved.tex`), Theorems 1.3 and 1.4: the scalar product of a packet with the wave of an eigenvector (`pair`).
-/
import ConservedQuantity.MiddleBump

namespace ConservedQuantity.Middle

open Set VolumeGap HalfStrip TwoReflections.Mode Finset

/-- `exp (-i p t)`. -/
noncomputable def ph (p t : ℝ) : ℂ := Complex.exp (-(p * t : ℝ) * Complex.I)

theorem norm_ph (p t : ℝ) : ‖ph p t‖ = 1 := by
  unfold ph
  have := Complex.norm_exp_ofReal_mul_I (-(p * t))
  push_cast at this ⊢; exact this

theorem ph_conj (p t : ℝ) : (starRingEnd ℂ) (ph p t) = ph (-p) t := by
  unfold ph
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

theorem ph_mul (p q t : ℝ) : ph p t * ph q t = ph (p + q) t := by
  unfold ph
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ph_zero (t : ℝ) : ph 0 t = 1 := by unfold ph; simp

theorem ph_deriv (p t : ℝ) : HasDerivAt (ph p) (-(p * Complex.I) * ph p t) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((p * t : ℝ) : ℂ)) (p : ℂ) t := by simpa using ((hasDerivAt_id t).const_mul p).ofReal_comp
  refine ((h1.fun_neg.mul_const Complex.I).cexp).congr_deriv ?_
  unfold ph; push_cast; ring

/-- The wave in the middle: two waves in the rows, with the columns `o_r` and `o_{-r}`. -/
noncomputable def wave (S R₁ : ℕ) (p : ℝ) (α β : ℂ) (q : ℤ × ℤ) : ℂ :=
  ((nu q ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * (α * ph p (Real.log (nu q)) * col S R₁ 1 (q.1 - q.2) + β * ph (-p) (Real.log (nu q)) * col S R₁ (-1) (q.1 - q.2))

/-- The packet with the profile `k` at the scale `R`. -/
noncomputable def pack (k : ℝ → ℂ) (R p : ℝ) : ℝ → ℂ := fun t => k (t - Real.log R) * ph p t

theorem site_col {S x y z w : ℕ} (hS : 0 < S) {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) (R₁ : ℕ) (s : ℝ) :
    col S R₁ s (q.1 - q.2) = ((s ^ dia S q * colN S R₁ (dia S q) : ℝ) : ℂ) := by
  obtain ⟨h1, h2, -⟩ := site_facts hS hq
  exact col_eq S R₁ s h2 (by omega)

theorem site_pos {S x y z w : ℕ} (hS : 0 < S) {q : ℤ × ℤ} (hq : q ∈ gridSite S x y z w) : 1 / 2 < nu q := by
  rw [nu_row]; exact (site_facts hS hq).2.2.2.2.2.2.2

theorem nu_sq {N : ℝ} (hN : 0 < N) : ((N ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * ((N ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) = ((N⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add hN, ← Real.rpow_neg_one]; norm_num

/-- The scalar product of a packet and a wave with another frequency. -/
theorem pair_gen {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (R₁ R₂ : ℕ) :
    ∃ C C₀ : ℝ, 0 ≤ C ∧ 2 ≤ C₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ R : ℝ, C₀ ≤ R → 5 * R ≤ secondSmallest x y z w + 1 →
      ∀ (k k' : ℝ → ℂ) (B : ℝ), (∀ x, HasDerivAt k (k' x) x) → (∀ x, ‖k x‖ ≤ B) → (∀ x, ‖k' x‖ ≤ B) → (∀ x, x ∉ Set.Icc (0 : ℝ) 1 → k x = 0) →
        ∀ p ∈ Set.Icc (-1 : ℝ) 1, ∀ p' ∈ Set.Icc (-1 : ℝ) 1, ∀ α β : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 →
          ‖∑ q ∈ gridSite S x y z w, (starRingEnd ℂ) (pk (lp (1 / 2) (pack k R p)) (col S R₁ 1) q) * wave S R₂ p' α β q -
            ((∫ x in (0 : ℝ)..1, (starRingEnd ℂ) (k x) * ph (p' - p) (x + Real.log R)) * (α * (∑ n ∈ range (S + 1), colN S R₁ n * colN S R₂ n : ℝ)) +
              (∫ x in (0 : ℝ)..1, (starRingEnd ℂ) (k x) * ph (-p - p') (x + Real.log R)) * (β * (∑ n ∈ range (S + 1), (-1) ^ n * (colN S R₁ n * colN S R₂ n) : ℝ)))‖ ≤ C * B / R := by
  obtain ⟨C₀, h0, h⟩ := packet_sum (m := m) (lam := lam) hS hn
  set σ := ∑ n ∈ range (S + 1), |colN S R₁ n * colN S R₂ n| with hσ
  have hσ0 : 0 ≤ σ := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨144 * σ, C₀, by positivity, h0, fun x y z w hp R hR hM k k' B dk b0 b1 hs p hp1 p' hp1' α β hα hβ => ?_⟩
  have hR0' : 0 < R := by linarith
  have hB : 0 ≤ B := (norm_nonneg _).trans (b0 0)
  set L := Real.log R
  -- the profiles
  let F : ℝ → ℝ → ℂ := fun a x => (starRingEnd ℂ) (k x) * ph a (x + L)
  let F' : ℝ → ℝ → ℂ := fun a x => (starRingEnd ℂ) (k' x) * ph a (x + L) + (starRingEnd ℂ) (k x) * (-(a * Complex.I) * ph a (x + L))
  have d : ∀ a x, HasDerivAt (F a) (F' a x) x := fun a x => (dk x).star.mul ((ph_deriv a (x + L)).comp_add_const x L)
  have B1 : ∀ a x, ‖F a x‖ ≤ 3 * B := fun a x => by simp only [F, norm_mul, RCLike.norm_conj, norm_ph, mul_one]; linarith [b0 x]
  have B2 : ∀ a, |a| ≤ 2 → ∀ x, ‖F' a x‖ ≤ 3 * B := fun a ha x => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, RCLike.norm_conj, RCLike.norm_conj, norm_ph, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [b0 x, b1 x, norm_nonneg (k x), abs_nonneg a]
  have s1 : ∀ a x, x ∉ Set.Icc (0 : ℝ) 1 → F a x = 0 := fun a x hx => by simp only [F, hs x hx, map_zero, zero_mul]
  have a1 : |p' - p| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hp1.1, hp1.2, hp1'.1, hp1'.2]
  have a2 : |-p - p'| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hp1.1, hp1.2, hp1'.1, hp1'.2]
  have r1 := h x y z w hp R hR hM (F (p' - p)) _ (3 * B) (d _) (B1 _) (B2 _ a1) (s1 _) (fun n => α * ((colN S R₁ n * colN S R₂ n : ℝ) : ℂ))
  have r2 := h x y z w hp R hR hM (F (-p - p')) _ (3 * B) (d _) (B1 _) (B2 _ a2) (s1 _) (fun n => β * (((-1) ^ n * (colN S R₁ n * colN S R₂ n) : ℝ) : ℂ))
  have n1 : ∑ n ∈ range (S + 1), ‖α * ((colN S R₁ n * colN S R₂ n : ℝ) : ℂ)‖ ≤ σ := sum_le_sum fun n _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_left (abs_nonneg _) hα
  have n2 : ∑ n ∈ range (S + 1), ‖β * (((-1) ^ n * (colN S R₁ n * colN S R₂ n) : ℝ) : ℂ)‖ ≤ σ := sum_le_sum fun n _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hβ
  have t1 : ∑ n ∈ range (S + 1), α * ((colN S R₁ n * colN S R₂ n : ℝ) : ℂ) = α * (∑ n ∈ range (S + 1), colN S R₁ n * colN S R₂ n : ℝ) := by rw [← mul_sum, Complex.ofReal_sum]
  have t2 : ∑ n ∈ range (S + 1), β * (((-1) ^ n * (colN S R₁ n * colN S R₂ n) : ℝ) : ℂ) = β * (∑ n ∈ range (S + 1), (-1) ^ n * (colN S R₁ n * colN S R₂ n) : ℝ) := by
    rw [← mul_sum, Complex.ofReal_sum]
  have main : ∑ q ∈ gridSite S x y z w, (starRingEnd ℂ) (pk (lp (1 / 2) (pack k R p)) (col S R₁ 1) q) * wave S R₂ p' α β q =
      ∑ q ∈ gridSite S x y z w, ker (F (p' - p)) R (nu q) * (α * ((colN S R₁ (dia S q) * colN S R₂ (dia S q) : ℝ) : ℂ)) +
        ∑ q ∈ gridSite S x y z w, ker (F (-p - p')) R (nu q) * (β * (((-1) ^ (dia S q) * (colN S R₁ (dia S q) * colN S R₂ (dia S q)) : ℝ) : ℂ)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    have hN : 0 < nu q := by linarith [site_pos hS hq]
    have e2 : ph (p' - p) (Real.log (nu q) - L + L) = ph (-p) (Real.log (nu q)) * ph p' (Real.log (nu q)) := by rw [sub_add_cancel, ph_mul]; congr 1; ring
    have e3 : ph (-p - p') (Real.log (nu q) - L + L) = ph (-p) (Real.log (nu q)) * ph (-p') (Real.log (nu q)) := by rw [sub_add_cancel, ph_mul]; congr 1
    unfold pk wave lp pack ker
    simp only [F]
    rw [site_col hS hq, site_col hS hq, site_col hS hq, e2, e3, ← nu_sq hN]
    simp only [map_mul, Complex.conj_ofReal, ph_conj, one_pow, one_mul]
    push_cast
    ring
  rw [t1] at r1
  rw [t2] at r2
  rw [main]
  have e : ∀ a b c d : ℂ, a + b - (c + d) = (a - c) + (b - d) := fun a b c d => by ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add r1 r2).trans ?_)
  have hq : 0 ≤ 24 * (3 * B) / R := by positivity
  calc _ ≤ 24 * (3 * B) / R * σ + 24 * (3 * B) / R * σ := by gcongr
    _ = _ := by ring

/-- **The scalar product of a packet and the wave.** -/
theorem pair {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) {R₁ : ℕ} (hR0 : 0 < R₁) (hRS : R₁ ≤ S) (hR₁ : R₁ % 2 = S % 2) :
    ∃ C C₀ : ℝ, 0 ≤ C ∧ 2 ≤ C₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ R : ℝ, C₀ ≤ R → 5 * R ≤ secondSmallest x y z w + 1 →
      ∀ (k k' : ℝ → ℂ) (B : ℝ), (∀ x, HasDerivAt k (k' x) x) → (∀ x, ‖k x‖ ≤ B) → (∀ x, ‖k' x‖ ≤ B) → (∀ x, x ∉ Set.Icc (0 : ℝ) 1 → k x = 0) →
        ∀ p ∈ Set.Icc (-1 : ℝ) 1, ∀ α β : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 →
          ‖∑ q ∈ gridSite S x y z w, (starRingEnd ℂ) (pk (lp (1 / 2) (pack k R p)) (col S R₁ 1) q) * wave S R₁ p α β q -
            α * ((starRingEnd ℂ) (∫ x in (0 : ℝ)..1, k x)) * (∑ n ∈ range (S + 1), colN S R₁ n ^ 2 : ℝ)‖ ≤ C * B / R := by
  obtain ⟨C, C₀, h0, h1, h⟩ := pair_gen (m := m) (lam := lam) hS hn R₁ R₁
  refine ⟨C, C₀, h0, h1, fun x y z w hp R hR hM k k' B dk b0 b1 hs p hp1 α β hα hβ => ?_⟩
  have := h x y z w hp R hR hM k k' B dk b0 b1 hs p hp1 p hp1 α β hα hβ
  have e1 : ∑ n ∈ range (S + 1), (-1 : ℝ) ^ n * (colN S R₁ n * colN S R₁ n) = 0 := by simpa only [pow_two] using col_orth hR0 hRS hR₁
  have i1 : ∫ x in (0 : ℝ)..1, (starRingEnd ℂ) (k x) * ph (p - p) (x + Real.log R) = (starRingEnd ℂ) (∫ x in (0 : ℝ)..1, k x) := by
    simp only [sub_self, ph_zero, mul_one, intervalIntegral, map_sub]; rw [integral_conj, integral_conj]
  rw [e1, i1, Complex.ofReal_zero, mul_zero, mul_zero, add_zero] at this
  refine le_of_eq_of_le ?_ this
  simp only [pow_two]; congr 1; ring

/-- A packet does not see a wave with another frequency. -/
theorem pair_ne {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) {R₁ R₂ : ℕ} (hR0 : 0 < R₁) (hRS : R₁ ≤ S) (hR₁ : R₁ % 2 = S % 2) (hRS' : R₂ ≤ S)
    (hR₂ : R₂ % 2 = S % 2) (hne : R₁ ≠ R₂) :
    ∃ C C₀ : ℝ, 0 ≤ C ∧ 2 ≤ C₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ R : ℝ, C₀ ≤ R → 5 * R ≤ secondSmallest x y z w + 1 →
      ∀ (k k' : ℝ → ℂ) (B : ℝ), (∀ x, HasDerivAt k (k' x) x) → (∀ x, ‖k x‖ ≤ B) → (∀ x, ‖k' x‖ ≤ B) → (∀ x, x ∉ Set.Icc (0 : ℝ) 1 → k x = 0) →
        ∀ p ∈ Set.Icc (-1 : ℝ) 1, ∀ p' ∈ Set.Icc (-1 : ℝ) 1, ∀ α β : ℂ, ‖α‖ ≤ 1 → ‖β‖ ≤ 1 →
          ‖∑ q ∈ gridSite S x y z w, (starRingEnd ℂ) (pk (lp (1 / 2) (pack k R p)) (col S R₁ 1) q) * wave S R₂ p' α β q‖ ≤ C * B / R := by
  obtain ⟨C, C₀, h0, h1, h⟩ := pair_gen (m := m) (lam := lam) hS hn R₁ R₂
  refine ⟨C, C₀, h0, h1, fun x y z w hp R hR hM k k' B dk b0 b1 hs p hp1 p' hp1' α β hα hβ => ?_⟩
  have := h x y z w hp R hR hM k k' B dk b0 b1 hs p hp1 p' hp1' α β hα hβ
  have e1 := col_orth_ne hRS hR₁ hRS' hR₂ hne (s := -1) (Or.inr rfl) hR0
  have e2 := col_orth_ne hRS hR₁ hRS' hR₂ hne (s := 1) (Or.inl rfl) hR0
  simp only [one_pow, one_mul] at e2
  rw [e1, e2] at this
  simpa using this

end ConservedQuantity.Middle

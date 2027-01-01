/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.3: a joint eigenvector that is close to the wave in the middle has the eigenvalue `r² - p²` of `𝒬`,
up to a small error (`test`).
-/
import ConservedQuantity.MiddleTest

namespace ConservedQuantity.Middle

open Set VolumeGap HalfStrip TwoReflections.Mode Finset

/-- The inequality of Cauchy and Schwarz. -/
theorem cs {ι : Type*} [Fintype ι] {a b : ι → ℂ} {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : ∑ i, ‖a i‖ ^ 2 ≤ X ^ 2) (hb : ∑ i, ‖b i‖ ^ 2 ≤ Y ^ 2) :
    ‖∑ i, (starRingEnd ℂ) (a i) * b i‖ ≤ X * Y := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ i, ‖(starRingEnd ℂ) (a i) * b i‖ = ‖a i‖ * ‖b i‖ := fun i => by rw [norm_mul, RCLike.norm_conj]
  simp only [h1]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [mul_pow]
  exact mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem pack_zero {k : ℝ → ℂ} {R p t : ℝ} (hs : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → k x = 0) (hR : 0 < R) (ht : 0 < t) (h : t < R ∨ 14 / 5 * R < t) : pack k R p (Real.log t) = 0 := by
  unfold pack
  rw [hs _ fun hx => ?_, zero_mul]
  rcases h with h | h
  · linarith [hx.1, Real.log_lt_log ht h]
  · have h1 := Real.log_lt_log (by positivity) h
    rw [Real.log_mul (by norm_num) hR.ne'] at h1
    have h3 : 1 ≤ Real.log (14 / 5) := by rw [Real.le_log_iff_exp_le (by norm_num)]; linarith [Real.exp_one_lt_d9]
    linarith [hx.2]

variable {S x y z w : ℕ}

theorem half_sq {N : ℝ} (hN : 0 < N) : (N ^ (-(1 / 2) : ℝ)) ^ 2 = N⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_neg_one]; norm_num

/-- The square sum over a window. -/
theorem sum_window {T R X : ℝ} (hS : 0 < S) (hT : ∑ q ∈ (gridSite S x y z w).filter (fun q => R / 2 ≤ nu q ∧ nu q ≤ 3 * R), (nu q)⁻¹ ≤ T ^ 2) {a : gridSite S x y z w → ℂ}
    (h0 : ∀ q : gridSite S x y z w, ¬(R / 2 ≤ nu q ∧ nu q ≤ 3 * R) → a q = 0) (h1 : ∀ q : gridSite S x y z w, R / 2 ≤ nu q ∧ nu q ≤ 3 * R → ‖a q‖ ≤ X * nu q ^ (-(1 / 2) : ℝ)) : ∑ q, ‖a q‖ ^ 2 ≤ (X * T) ^ 2 := by
  have e : ∀ q : gridSite S x y z w, ‖a q‖ ^ 2 ≤ X ^ 2 * (if R / 2 ≤ nu q ∧ nu q ≤ 3 * R then (nu q)⁻¹ else 0) := fun q => by
    have hN : 0 < nu q := by linarith [site_pos hS q.2]
    split_ifs with h
    · rw [← half_sq hN, ← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (h1 q h) 2
    · rw [h0 q h]; simp
  refine (sum_le_sum fun q _ => e q).trans ?_
  rw [← mul_sum, sum_coe_sort (gridSite S x y z w) (fun q => if R / 2 ≤ nu q ∧ nu q ≤ 3 * R then (nu q)⁻¹ else 0), ← sum_filter, mul_pow]
  exact mul_le_mul_of_nonneg_left hT (sq_nonneg _)

theorem pack_window {k : ℝ → ℂ} {R p B W : ℝ} {o : ℤ → ℂ} (hs : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → k x = 0) (hS : 0 < S) (hR : 1 ≤ R) (hk : ∀ x, ‖k x‖ ≤ B) (ho : ∀ D, ‖o D‖ ≤ W) :
    (∀ q ∈ gridSite S x y z w, (nu q < R ∨ 14 / 5 * R < nu q) → pk (lp (1 / 2) (pack k R p)) o q = 0) ∧
      ∀ q ∈ gridSite S x y z w, ‖pk (lp (1 / 2) (pack k R p)) o q‖ ≤ B * W * nu q ^ (-(1 / 2) : ℝ) := by
  constructor
  · intro q hq h
    unfold pk lp
    rw [pack_zero hs (by linarith) (by linarith [site_pos hS hq]) h]; simp
  · intro q hq
    have hN : 0 < nu q := by linarith [site_pos hS hq]
    unfold pk lp pack
    rw [norm_mul, norm_mul, norm_mul, norm_ph, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := hk (Real.log (nu q) - Real.log R)
    have h2 := ho (q.1 - q.2)
    have hB := (norm_nonneg _).trans h1
    calc _ ≤ nu q ^ (-(1 / 2) : ℝ) * B * W := by gcongr
      _ = _ := by ring

theorem err_window {A R N : ℝ} (hA : 0 < A) (hR : 0 < R) (h1 : R / 2 ≤ N) (h2 : N ≤ 3 * R) : err A N ≤ 81 * err A R := by
  have hN : 0 < N := by linarith
  have a1 : 1 / N ≤ 2 * (1 / R) := by rw [div_le_iff₀ hN]; field_simp; linarith
  have a2 : N / A ≤ 3 * (R / A) := by rw [← mul_div_assoc]; gcongr
  have a3 : N ^ 4 / A ^ 2 ≤ 81 * (R ^ 4 / A ^ 2) := by
    rw [← mul_div_assoc]; gcongr
    calc N ^ 4 ≤ (3 * R) ^ 4 := by gcongr
      _ = _ := by ring
  have b1 : 0 ≤ 1 / R := by positivity
  have b2 : 0 ≤ R / A := by positivity
  unfold err; linarith

/-- The derivatives of a packet. -/
theorem pack_deriv {k : ℝ → ℂ} {k' : ℂ} {R p t : ℝ} (h : HasDerivAt k k' (t - Real.log R)) :
    HasDerivAt (pack k R p) ((k' - p * Complex.I * k (t - Real.log R)) * ph p t) t := by
  refine ((h.comp_sub_const t (Real.log R)).mul (ph_deriv p t)).congr_deriv ?_
  ring

/-- The operator on the packet of the test: the eigenvalue, the packet of the derivatives, and an error. -/
theorem packet_split {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) {R₁ : ℕ} (hRS : R₁ ≤ S) (hR₁ : R₁ % 2 = S % 2) {χ χ₁ χ₂ χ₃ : ℝ → ℝ} {B : ℝ} (hB : 1 ≤ B)
    (hχ : Bump χ χ₁ χ₂ χ₃ B) : ∃ K C₀ : ℝ, 0 ≤ K ∧ 5 ≤ C₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ R : ℝ, C₀ ≤ R → C₀ * R ≤ scA x y z w → ∀ p ∈ Set.Icc (-1 : ℝ) 1,
      ∀ q : gridSite S x y z w, (¬(R / 2 ≤ nu q ∧ nu q ≤ 3 * R) →
        act S x y z w (pk (lp (1 / 2) (pack (fun t => (χ t : ℂ)) R p)) (col S R₁ 1)) q - (((R₁ / 2 : ℝ) ^ 2 - p ^ 2 : ℝ) : ℂ) * pk (lp (1 / 2) (pack (fun t => (χ t : ℂ)) R p)) (col S R₁ 1) q -
          pk (lp (1 / 2) (pack (fun t => (χ₂ t : ℂ) - 2 * p * Complex.I * χ₁ t) R p)) (col S R₁ 1) q = 0) ∧ (R / 2 ≤ nu q ∧ nu q ≤ 3 * R →
        ‖act S x y z w (pk (lp (1 / 2) (pack (fun t => (χ t : ℂ)) R p)) (col S R₁ 1)) q - (((R₁ / 2 : ℝ) ^ 2 - p ^ 2 : ℝ) : ℂ) * pk (lp (1 / 2) (pack (fun t => (χ t : ℂ)) R p)) (col S R₁ 1) q -
          pk (lp (1 / 2) (pack (fun t => (χ₂ t : ℂ) - 2 * p * Complex.I * χ₁ t) R p)) (col S R₁ 1) q‖ ≤ K * err (scA x y z w) R * nu q ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨K, N₀, hK, hN₀, hp⟩ := packet_pattern S m dn lam
  obtain ⟨W, hW, hcol⟩ := col_bound S R₁
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  refine ⟨K * W * (8 * B) * 81, 2 * N₀ + 5 + 4 * (S + 10), by positivity, by linarith, fun x y z w hpat R hR hA p hp1 q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · have hR5 : 5 ≤ R := by linarith
    have z0 : ∀ t, t ∉ Set.Icc (0 : ℝ) 1 → ((χ t : ℝ) : ℂ) = 0 := fun t ht => by rw [hχ.z₀ t fun h => ht (Ioo_subset_Icc_self h), Complex.ofReal_zero]
    have z1 : ∀ t, t ∉ Set.Icc (0 : ℝ) 1 → ((χ₂ t : ℂ) - 2 * p * Complex.I * χ₁ t) = 0 := fun t ht => by
      rw [hχ.z₂ t fun h => ht (Ioo_subset_Icc_self h), hχ.z₁ t fun h => ht (Ioo_subset_Icc_self h)]; simp
    have hw0 := (pack_window (S := S) (x := x) (y := y) (z := z) (w := w) (R := R) (p := p) (B := B) (W := W) (o := col S R₁ 1) z0 hS (by linarith)
      (fun t => by rw [Complex.norm_real]; exact hχ.b₀ t) (hcol 1 abs_one)).1
    have b1 : ∃ B', ∀ t, ‖((χ₂ t : ℂ) - 2 * p * Complex.I * χ₁ t)‖ ≤ B' := ⟨B + 2 * |p| * B, fun t => by
      refine (norm_sub_le _ _).trans (add_le_add (by rw [Complex.norm_real]; exact hχ.b₂ t) ?_)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_ofNat, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      have := hχ.b₁ t; gcongr⟩
    obtain ⟨B', b1⟩ := b1
    have hw1 := (pack_window (S := S) (x := x) (y := y) (z := z) (w := w) (R := R) (p := p) (B := B') (W := W) (o := col S R₁ 1) z1 hS (by linarith) b1 (hcol 1 abs_one)).1
    have out : ∀ q' ∈ gridSite S x y z w, |nu q' - nu q| ≤ 1 → nu q' < R ∨ 14 / 5 * R < nu q' := fun q' _ h => by
      have h1 := abs_le.1 h
      rw [not_and_or, not_le, not_le] at hq
      rcases hq with hq | hq
      · left; linarith
      · right; linarith
    rw [act_zero fun q' h1 h2 => hw0 q' h1 (out q' h1 h2), hw0 q q.2 (out q q.2 (by simp)), hw1 q q.2 (out q q.2 (by simp))]; simp
  · have hN : 0 < nu q := by linarith [site_pos hS q.2]
    have hA0 : 0 < scA x y z w := by unfold scA; positivity
    have hR0 : 0 < R := by linarith
    have hp2 : |p| ≤ 1 := abs_le.2 hp1
    set L := Real.log R with hL
    let k₁ : ℝ → ℂ := fun t => (χ₁ t : ℂ) - p * Complex.I * χ t
    let k₂ : ℝ → ℂ := fun t => ((χ₂ t : ℂ) - p * Complex.I * χ₁ t) - p * Complex.I * k₁ t
    let k₃ : ℝ → ℂ := fun t => (((χ₃ t : ℂ) - p * Complex.I * χ₂ t) - p * Complex.I * ((χ₂ t : ℂ) - p * Complex.I * χ₁ t)) - p * Complex.I * k₂ t
    have dχ : ∀ t, HasDerivAt (fun t => (χ t : ℂ)) (χ₁ t : ℂ) t := fun t => (hχ.d₁ t).ofReal_comp
    have dχ₁ : ∀ t, HasDerivAt (fun t => (χ₁ t : ℂ)) (χ₂ t : ℂ) t := fun t => (hχ.d₂ t).ofReal_comp
    have dχ₂ : ∀ t, HasDerivAt (fun t => (χ₂ t : ℂ)) (χ₃ t : ℂ) t := fun t => (hχ.d₃ t).ofReal_comp
    have dk₁ : ∀ t, HasDerivAt k₁ ((χ₂ t : ℂ) - p * Complex.I * χ₁ t) t := fun t => (dχ₁ t).sub ((dχ t).const_mul _)
    have dk₂ : ∀ t, HasDerivAt k₂ (((χ₃ t : ℂ) - p * Complex.I * χ₂ t) - p * Complex.I * ((χ₂ t : ℂ) - p * Complex.I * χ₁ t)) t := fun t =>
      ((dχ₂ t).sub ((dχ₁ t).const_mul _)).sub ((dk₁ t).const_mul _)
    have tri : ∀ {a b : ℂ} {X Y : ℝ}, ‖a‖ ≤ X → ‖b‖ ≤ Y → ‖a - p * Complex.I * b‖ ≤ X + Y := fun {a b X Y} h1 h2 => by
      refine (norm_sub_le _ _).trans (add_le_add h1 ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp2).trans h2
    have c0 : ∀ t, ‖(χ t : ℂ)‖ ≤ B := fun t => by rw [Complex.norm_real]; exact hχ.b₀ t
    have c1 : ∀ t, ‖(χ₁ t : ℂ)‖ ≤ B := fun t => by rw [Complex.norm_real]; exact hχ.b₁ t
    have c2 : ∀ t, ‖(χ₂ t : ℂ)‖ ≤ B := fun t => by rw [Complex.norm_real]; exact hχ.b₂ t
    have c3 : ∀ t, ‖(χ₃ t : ℂ)‖ ≤ B := fun t => by rw [Complex.norm_real]; exact hχ.b₃ t
    have e1 : ∀ t, ‖k₁ t‖ ≤ B + B := fun t => tri (c1 t) (c0 t)
    have e2 : ∀ t, ‖k₂ t‖ ≤ (B + B) + (B + B) := fun t => tri (tri (c2 t) (c1 t)) (e1 t)
    have e3 : ∀ t, ‖k₃ t‖ ≤ ((B + B) + (B + B)) + ((B + B) + (B + B)) := fun t => tri (tri (tri (c3 t) (c2 t)) (tri (c2 t) (c1 t))) (e2 t)
    have np : ∀ (k : ℝ → ℂ) (Y : ℝ), (∀ t, ‖k t‖ ≤ Y) → ∀ t, ‖pack k R p t‖ ≤ Y := fun k Y h t => by unfold pack; rw [norm_mul, norm_ph, mul_one]; exact h _
    have main := hp x y z w hpat q (by linarith [hq.1]) (by nlinarith [hq.2]) (pack (fun t => (χ t : ℂ)) R p) (pack k₁ R p) (pack k₂ R p) (pack k₃ R p) (col S R₁ 1) (8 * B) W
      (fun t => ⟨pack_deriv (dχ _), pack_deriv (dk₁ _), pack_deriv (dk₂ _), (np _ _ c0 t).trans (by linarith), (np _ _ e1 t).trans (by linarith), (np _ _ e2 t).trans (by linarith),
        (np _ _ e3 t).trans (by linarith)⟩) (hcol 1 abs_one)
    obtain ⟨h1, h2, -⟩ := site_facts hS q.2
    rw [jx2_col hRS hR₁ (one_pow 2) h2 (by omega)] at main
    have he := err_window hA0 hR0 hq.1 hq.2
    have hr : 0 < nu q ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hN _
    refine (le_of_eq ?_).trans (main.trans ?_)
    · congr 1
      unfold pk lp pack
      simp only [k₂, k₁]
      push_cast
      linear_combination ((nu q ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * (χ (Real.log (nu q) - L) : ℂ) * ph p (Real.log (nu q)) * col S R₁ 1 (q.1.1 - q.1.2) * p ^ 2 * Complex.I_sq
    · calc _ ≤ K * W * (8 * B) * (81 * err (scA x y z w) R) * nu q ^ (-(1 / 2) : ℝ) := by gcongr
        _ = _ := by ring

/-- The numbers at the end of the test. -/
theorem finish {e y₀ E δ C₂ B W T K σ R : ℝ} {P α f₁ f₂ h₁ h₂ e₁ e₂ : ℂ} (hα : ‖α‖ = 1) (hσ : 1 ≤ σ) (hC : 0 ≤ C₂) (hB : 1 ≤ B) (hW : 0 ≤ W) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hE : 0 ≤ E) (hR0 : 0 < R) (hR : 4 * C₂ * B ≤ R) (hRE : 1 / R ≤ E) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / (4 * B)) (hP : P = f₁ + f₂)
    (eqn : ((e - y₀ : ℝ) : ℂ) * P = h₁ + h₂ + (e₁ + e₂)) (P1 : ‖f₁ - α * (σ : ℝ)‖ ≤ C₂ * B / R) (Q1 : ‖f₂‖ ≤ B * δ) (P2 : ‖h₁‖ ≤ C₂ * (3 * B) / R)
    (Q2 : ‖h₂‖ ≤ 3 * B * δ) (Q4 : ‖e₁‖ ≤ K * E * T * (2 * W * T)) (Q3 : ‖e₂‖ ≤ K * E * T * 1) :
    |e - y₀| ≤ 2 * (3 * C₂ * B + 3 * B + K * T * (2 * W * T + 1)) * (E + δ) := by
  have hB0 : 0 < B := by linarith
  have PP : 1 / 2 ≤ ‖P‖ := by
    have h1 : ‖α * (σ : ℝ)‖ = σ := by rw [norm_mul, hα, one_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h2 : C₂ * B / R ≤ 1 / 4 := by rw [div_le_iff₀ hR0]; linarith
    have h3 : B * δ ≤ 1 / 4 := by
      calc _ ≤ B * (1 / (4 * B)) := by gcongr
        _ = 1 / 4 := by field_simp
    have h4 : ‖α * (σ : ℝ)‖ ≤ ‖P‖ + ‖f₁ - α * (σ : ℝ)‖ + ‖f₂‖ := by
      have : α * (σ : ℝ) = P - (f₁ - α * (σ : ℝ)) - f₂ := by rw [hP]; ring
      nth_rewrite 1 [this]
      exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  have up : ‖((e - y₀ : ℝ) : ℂ) * P‖ ≤ (3 * C₂ * B + 3 * B + K * T * (2 * W * T + 1)) * (E + δ) := by
    rw [eqn]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add P2 Q2)) ((norm_add_le _ _).trans (add_le_add Q4 Q3))).trans ?_)
    have a1 : C₂ * (3 * B) / R ≤ 3 * C₂ * B * E := by
      calc _ = 3 * C₂ * B * (1 / R) := by ring
        _ ≤ _ := by gcongr
    have b1 : 0 ≤ 3 * C₂ * B * δ := by positivity
    have b2 : 0 ≤ 3 * B * E := by positivity
    have b3 : 0 ≤ K * T * (2 * W * T + 1) * δ := by positivity
    nlinarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at up
  have := mul_le_mul_of_nonneg_left PP (abs_nonneg (e - y₀))
  linarith

/-- The profile of the derivatives. -/
theorem bump_two {χ χ₁ χ₂ χ₃ : ℝ → ℝ} {B p : ℝ} (hχ : Bump χ χ₁ χ₂ χ₃ B) (hp2 : |p| ≤ 1) :
    (∀ t, t ∉ Set.Icc (0 : ℝ) 1 → ((χ₂ t : ℂ) - 2 * p * Complex.I * χ₁ t) = 0) ∧ (∀ t, ‖(χ₂ t : ℂ) - 2 * p * Complex.I * χ₁ t‖ ≤ 3 * B) ∧
      (∀ t, ‖(χ₃ t : ℂ) - 2 * p * Complex.I * χ₂ t‖ ≤ 3 * B) ∧
        (∀ t, HasDerivAt (fun t => (χ₂ t : ℂ) - 2 * p * Complex.I * χ₁ t) ((χ₃ t : ℂ) - 2 * p * Complex.I * χ₂ t) t) ∧
          ∫ t in (0 : ℝ)..1, ((χ₂ t : ℂ) - 2 * p * Complex.I * χ₁ t) = 0 := by
  have tri : ∀ {a b : ℝ}, |a| ≤ B → |b| ≤ B → ‖(a : ℂ) - 2 * p * Complex.I * b‖ ≤ 3 * B := fun {a b} h1 h2 => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_ofNat, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg p, abs_nonneg b]
  have dk : ∀ t, HasDerivAt (fun t => (χ₂ t : ℂ) - 2 * p * Complex.I * χ₁ t) ((χ₃ t : ℂ) - 2 * p * Complex.I * χ₂ t) t := fun t =>
    (hχ.d₃ t).ofReal_comp.sub ((hχ.d₂ t).ofReal_comp.const_mul _)
  refine ⟨fun t ht => ?_, fun t => tri (hχ.b₂ t) (hχ.b₁ t), fun t => tri (hχ.b₃ t) (hχ.b₂ t), dk, ?_⟩
  · rw [hχ.z₂ t fun h => ht (Ioo_subset_Icc_self h), hχ.z₁ t fun h => ht (Ioo_subset_Icc_self h)]; simp
  · have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => (χ₁ t : ℂ) - 2 * p * Complex.I * χ t) ((χ₂ t : ℂ) - 2 * p * Complex.I * χ₁ t) t := fun t _ =>
      (hχ.d₂ t).ofReal_comp.sub ((hχ.d₁ t).ofReal_comp.const_mul _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_iff_continuousAt.2 fun t => (dk t).continuousAt).intervalIntegrable _ _),
      hχ.z₁ 1 (by simp), hχ.z₁ 0 (by simp), hχ.z₀ 1 (by simp), hχ.z₀ 0 (by simp)]; simp

/-- The size of the wave. -/
theorem wave_norm {S x y z w R₁ : ℕ} (hS : 0 < S) {W p : ℝ} (hcol : ∀ s : ℝ, |s| = 1 → ∀ D, ‖col S R₁ s D‖ ≤ W) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {q : ℤ × ℤ}
    (hq : q ∈ gridSite S x y z w) : ‖wave S R₁ p α β q‖ ≤ 2 * W * nu q ^ (-(1 / 2) : ℝ) := by
  unfold wave
  have hN : 0 < nu q := by linarith [site_pos hS hq]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans ?_) (by positivity)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_ph, norm_ph]
  have w1 := hcol 1 abs_one (q.1 - q.2)
  have w2 := hcol (-1) (by simp) (q.1 - q.2)
  nlinarith [norm_nonneg α, norm_nonneg β, norm_nonneg (col S R₁ (-1) (q.1 - q.2)), norm_nonneg (col S R₁ 1 (q.1 - q.2))]

/-- The equation of the test. -/
theorem test_eq {S x y z w : ℕ} (f H v : ℤ × ℤ → ℂ) {e y₀ : ℝ} (hv : ∀ q : gridSite S x y z w, act S x y z w v q = e * v q) :
    ((e - y₀ : ℝ) : ℂ) * ∑ q : gridSite S x y z w, (starRingEnd ℂ) (f q) * v q =
      ∑ q : gridSite S x y z w, (starRingEnd ℂ) (H q) * v q + ∑ q : gridSite S x y z w, (starRingEnd ℂ) (act S x y z w f q - (y₀ : ℂ) * f q - H q) * v q := by
  have h1 := act_symm (S := S) (x := x) (y := y) (z := z) (w := w) f v
  have h2 : ∑ q : gridSite S x y z w, (starRingEnd ℂ) (f q) * act S x y z w v q = e * ∑ q : gridSite S x y z w, (starRingEnd ℂ) (f q) * v q := by
    rw [mul_sum]; exact sum_congr rfl fun q _ => by rw [hv q]; ring
  have h3 : ∑ q : gridSite S x y z w, (starRingEnd ℂ) (act S x y z w f q) * v q = y₀ * (∑ q : gridSite S x y z w, (starRingEnd ℂ) (f q) * v q) +
      (∑ q : gridSite S x y z w, (starRingEnd ℂ) (H q) * v q + ∑ q : gridSite S x y z w, (starRingEnd ℂ) (act S x y z w f q - (y₀ : ℂ) * f q - H q) * v q) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    simp only [map_sub, map_mul, Complex.conj_ofReal]; ring
  rw [h2, h3] at h1
  push_cast; linear_combination -h1

/-- **The test.** An eigenvector of `𝒬` that looks like the wave to all packets, and is within a bounded distance of the wave in the middle, has the eigenvalue
`r² - p²`, up to a small error. -/
theorem test {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) {R₁ : ℕ} (hR0 : 0 < R₁) (hRS : R₁ ≤ S) (hR₁ : R₁ % 2 = S % 2) :
    ∃ C C₀ δ₀ : ℝ, 0 ≤ C ∧ 2 ≤ C₀ ∧ 0 < δ₀ ∧ ∀ x y z w : ℕ, HasPattern m dn lam x y z w → ∀ R : ℝ, C₀ ≤ R → C₀ * R ≤ scA x y z w → 5 * R ≤ secondSmallest x y z w + 1 →
      ∀ p ∈ Set.Icc (-1 : ℝ) 1, ∀ α β : ℂ, ‖α‖ = 1 → ‖β‖ ≤ 1 → ∀ (v : ℤ × ℤ → ℂ) (e δ : ℝ), (∀ q : gridSite S x y z w, act S x y z w v q = e * v q) → 0 ≤ δ → δ ≤ δ₀ →
        (∀ (k k' : ℝ → ℂ) (B : ℝ), (∀ x, HasDerivAt k (k' x) x) → (∀ x, ‖k x‖ ≤ B) → (∀ x, ‖k' x‖ ≤ B) → (∀ x, x ∉ Set.Icc (0 : ℝ) 1 → k x = 0) →
          ‖∑ q : gridSite S x y z w, (starRingEnd ℂ) (pk (lp (1 / 2) (pack k R p)) (col S R₁ 1) q) * (v q - wave S R₁ p α β q)‖ ≤ B * δ) →
        ∑ q ∈ (gridSite S x y z w).filter (fun q => R / 2 ≤ nu q ∧ nu q ≤ 3 * R), ‖v q - wave S R₁ p α β q‖ ^ 2 ≤ 1 →
          |e - ((R₁ / 2 : ℝ) ^ 2 - p ^ 2)| ≤ C * (err (scA x y z w) R + δ) := by
  obtain ⟨χ, χ₁, χ₂, χ₃, B, hB, hχ⟩ := exists_bump
  obtain ⟨K, C₁, hK, hC₁, hsplit⟩ := packet_split (m := m) (dn := dn) (lam := lam) hS hRS hR₁ hB hχ
  obtain ⟨C₂, C₃, hC₂, hC₃, hpair⟩ := pair (m := m) (lam := lam) hS hn hR0 hRS hR₁
  obtain ⟨C₄, hC₄, hwin⟩ := window_sum (m := m) (lam := lam) hS hn
  obtain ⟨W, hW, hcol⟩ := col_bound S R₁
  set T := √(8 * ((S : ℝ) + 1)) with hT
  have hT0 : 0 ≤ T := Real.sqrt_nonneg _
  have hT2 : T ^ 2 = 8 * ((S : ℝ) + 1) := Real.sq_sqrt (by positivity)
  set σ := ∑ n ∈ range (S + 1), colN S R₁ n ^ 2 with hσ
  have hσ1 : 1 ≤ σ := col_sq S R₁
  have hB0 : 0 ≤ B := by linarith
  refine ⟨2 * (3 * C₂ * B + 3 * B + K * T * (2 * W * T + 1)), C₁ + C₃ + C₄ + 4 * C₂ * B, 1 / (4 * B), by positivity, by nlinarith [mul_nonneg hC₂ hB0], by positivity, ?_⟩
  intro x y z w hp R hR hRA hRM p hp1 α β hα hβ v e δ hv hδ0 hδ hsee hclose
  have hCB := mul_nonneg hC₂ hB0
  have hR5 : 5 ≤ R := by linarith
  have hR0' : 0 < R := by linarith
  have hA0 : 0 < scA x y z w := by unfold scA; positivity
  have hE := err_nonneg hA0 hR0'
  have hp2 : |p| ≤ 1 := abs_le.2 hp1
  have hwT := (hwin x y z w hp R (by linarith) hRM).trans_eq hT2.symm
  set y₀ := (R₁ / 2 : ℝ) ^ 2 - p ^ 2
  set k : ℝ → ℂ := fun t => (χ₂ t : ℂ) - 2 * p * Complex.I * χ₁ t with hk
  set f := pk (lp (1 / 2) (pack (fun t => (χ t : ℂ)) R p)) (col S R₁ 1)
  set H := pk (lp (1 / 2) (pack k R p)) (col S R₁ 1)
  set V := wave S R₁ p α β with hV
  -- the profiles
  have z0 : ∀ t, t ∉ Set.Icc (0 : ℝ) 1 → ((χ t : ℝ) : ℂ) = 0 := fun t ht => by rw [hχ.z₀ t fun h => ht (Ioo_subset_Icc_self h), Complex.ofReal_zero]
  obtain ⟨z1, k0, k1, dk, i1⟩ := bump_two hχ hp2
  have c0 : ∀ t, ‖(χ t : ℂ)‖ ≤ B := fun t => by rw [Complex.norm_real]; exact hχ.b₀ t
  have c1 : ∀ t, ‖(χ₁ t : ℂ)‖ ≤ B := fun t => by rw [Complex.norm_real]; exact hχ.b₁ t
  have dc : ∀ t, HasDerivAt (fun t => (χ t : ℂ)) (χ₁ t : ℂ) t := fun t => (hχ.d₁ t).ofReal_comp
  have i0 : ∫ t in (0 : ℝ)..1, (χ t : ℂ) = 1 := by rw [intervalIntegral.integral_ofReal, hχ.one, Complex.ofReal_one]
  -- the scalar products with the wave
  have P1 := hpair x y z w hp R (by linarith) hRM (fun t => (χ t : ℂ)) (fun t => (χ₁ t : ℂ)) B dc c0 c1 z0 p hp1 α β hα.le hβ
  have P2 := hpair x y z w hp R (by linarith) hRM k _ (3 * B) dk k0 k1 z1 p hp1 α β hα.le hβ
  rw [i0, map_one, mul_one, ← sum_coe_sort (gridSite S x y z w) (fun q => (starRingEnd ℂ) (f q) * V q)] at P1
  rw [i1, map_zero, mul_zero, zero_mul, sub_zero, ← sum_coe_sort (gridSite S x y z w) (fun q => (starRingEnd ℂ) (H q) * V q)] at P2
  have Q1 := hsee _ _ B dc c0 c1 z0
  have Q2 := hsee k _ (3 * B) dk k0 k1 z1
  -- the error
  let E : gridSite S x y z w → ℂ := fun q => act S x y z w f q - (y₀ : ℂ) * f q - H q
  have hEq := hsplit x y z w hp R (by linarith) (by nlinarith) p hp1
  have NE := sum_window (a := E) hS hwT (fun q hq => (hEq q).1 hq) (fun q hq => (hEq q).2 hq)
  let V' : gridSite S x y z w → ℂ := fun q => if R / 2 ≤ nu q ∧ nu q ≤ 3 * R then V q else 0
  have NV := sum_window (a := V') (X := 2 * W) hS hwT (fun q hq => ite_eq_right hq) (fun q hq => by
    simp only [V']; rw [ite_eq_left hq]; exact wave_norm hS hcol hα.le hβ q.2)
  let D : gridSite S x y z w → ℂ := fun q => if R / 2 ≤ nu q ∧ nu q ≤ 3 * R then v q - V q else 0
  have ND : ∑ q, ‖D q‖ ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow]
    refine le_of_eq_of_le ?_ hclose
    rw [sum_filter, ← sum_coe_sort (gridSite S x y z w)]
    refine sum_congr rfl fun q _ => ?_
    simp only [D]; split_ifs <;> simp
  have cut : ∀ g : gridSite S x y z w → ℂ, ∑ q, (starRingEnd ℂ) (E q) * (if R / 2 ≤ nu q ∧ nu q ≤ 3 * R then g q else 0) = ∑ q, (starRingEnd ℂ) (E q) * g q := fun g =>
    sum_congr rfl fun q _ => by
      split_ifs with h
      · rfl
      · rw [show E q = 0 from (hEq q).1 h]; simp
  have Q4 := cs (a := E) (b := V') (by positivity) (by positivity) NE NV
  have Q3 := cs (a := E) (b := D) (by positivity) zero_le_one NE ND
  rw [cut fun q => V q] at Q4
  rw [cut fun q => v q - V q] at Q3
  -- the equation
  have split : ∀ a : gridSite S x y z w → ℂ, ∑ q, (starRingEnd ℂ) (a q) * v q = ∑ q, (starRingEnd ℂ) (a q) * V q + ∑ q, (starRingEnd ℂ) (a q) * (v q - V q) := fun a => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun q _ => by ring
  have eqn := test_eq (y₀ := y₀) f H v hv
  have h1R : 1 / R ≤ err (scA x y z w) R := by
    have : 0 ≤ R / scA x y z w := by positivity
    have : 0 ≤ R ^ 4 / scA x y z w ^ 2 := by positivity
    unfold err; linarith
  rw [split fun q => H q, split E] at eqn
  exact finish hα hσ1 hC₂ hB hW hT0 hK hE hR0' (by linarith) h1R hδ0 hδ (split fun q => f q) eqn P1 Q1 P2 Q2 Q4 Q3

end ConservedQuantity.Middle

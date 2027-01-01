/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.4, part 3: in one sector a vector that is close to an exact wave in a window satisfies the equation
`ψ(1 + l) + ψ(1 + k) = τ` on a smaller window (`sector_local`).
-/
import ConservedQuantity.DigamForm

namespace ConservedQuantity.Digam

open Finset PairingMeasurements PairingMeasurements.Radial PairingMeasurements.Wave SectorRow
open PairingMeasurements.Box (sg)

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ}

lemma nr_add (x y : ℕ → ℂ) : nr D (fun i => x i + y i) ≤ nr D x + nr D y := by
  have h : ∀ w : ℕ → ℂ, nr D w = ‖(WithLp.toLp 2 fun i : Fin D.n => w i : EuclideanSpace ℂ (Fin D.n))‖ := fun w => by
    rw [EuclideanSpace.norm_eq]; unfold nr; congr 1
    exact (Fin.sum_univ_eq_sum_range (fun i => ‖w i‖ ^ 2) D.n).symm
  rw [h, h, h]
  exact norm_add_le (WithLp.toLp 2 fun i : Fin D.n => x i : EuclideanSpace ℂ (Fin D.n)) (WithLp.toLp 2 fun i : Fin D.n => y i)

lemma nr_smul (c : ℂ) (x : ℕ → ℂ) : nr D (fun i => c * x i) = ‖c‖ * nr D x := by
  unfold nr
  simp only [norm_mul, mul_pow, ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

lemma nr_mono {x y : ℕ → ℂ} (h : ∀ i < D.n, ‖x i‖ ≤ ‖y i‖) : nr D x ≤ nr D y :=
  Real.sqrt_le_sqrt (sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h i (mem_range.1 hi)) 2)

/-- The norm of the wave. -/
lemma nr_ew (al be Δ Y : ℝ) (hbe : |be| ≤ al) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D, Par al be Δ D → ∀ y, |y| ≤ Y → nr D (ew D y) ≤ C * (2 + Real.log D.n) := by
  obtain ⟨_, C, _, hC, h⟩ := md_bounds al be Δ Y hbe
  refine ⟨√C, Real.sqrt_nonneg _, fun D hD y hy => ?_⟩
  have hl : 0 ≤ Real.log D.n := Real.log_nonneg (by exact_mod_cast D.hn)
  have h1 : ∑ i ∈ range D.n, ‖ew D y i‖ ^ 2 ≤ C * (2 + Real.log D.n) := by
    refine (sum_le_sum fun i hi => ?_).trans ((mul_sum _ _ C).symm.le.trans (mul_le_mul_of_nonneg_left (harm D.n D.hn) hC.le))
    rw [norm_ew]; exact ((h D hD y hy i (mem_range.1 hi)).1).trans (le_of_eq (by ring))
  refine (Real.sqrt_le_sqrt h1).trans ?_
  rw [Real.sqrt_mul hC.le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by linarith)]; nlinarith

/-- **The exact wave.** -/
theorem form_wave (al be Δ C₀ : ℝ) (hbe : |be| ≤ al) : ∃ C : ℝ, 0 ≤ C ∧ ∀ D D' P P', Par al be Δ D → Two D D' P P' → ∀ L, |L - Real.log D.n| ≤ C₀ / D.n → ∀ t, |t| ≤ 1 →
    ∀ (v : ℕ → ℂ) (m₀ s : ℝ), 0 < m₀ → 0 ≤ s → (∀ i < D.n, v i ≠ 0 → m₀ ≤ 1 + (i : ℝ)) → ∑ κ ∈ range D.n, ‖tv D P v κ‖ ^ 2 / (1 + (κ : ℝ)) ≤ s ^ 2 →
      ‖Bd D P (L + mm (ga D) (2 * t)) v (ew D t)‖ ≤ C * (2 + Real.log D.n) * ((1 / m₀ + 1 / D.n) * nr D v + s) := by
  obtain ⟨_, C₁, _, hC₁, h1⟩ := pot_bounds al be
  obtain ⟨_, C₂, _, hC₂, h2⟩ := pot_bounds ((al - be + Δ) / 2) ((be - al + Δ) / 2)
  obtain ⟨C₃, hC₃, h3⟩ := tau_near al be Δ C₀ (Y := 1) zero_le_one
  obtain ⟨C₄, hC₄, h4⟩ := nr_ew al be Δ 1 hbe
  set K : ℝ := C₁ + C₂ + C₃ + 7 with hK
  refine ⟨K * C₄, by positivity, fun D D' P P' hD h L hL t ht v m₀ s hm hs hv hsv => ?_⟩
  have pg : ∀ (E : Dat) (y : ℝ) (i : ℕ) (C : ℝ), 0 < pot E i → pot E i ≤ C / (1 + i) → |y| ≤ 1 → ‖potc E y i - ((Real.log (1 + E.ell i) - dg (1 + E.ell i) : ℝ) : ℂ)‖ ≤ (C + 7) / (1 + i) := fun E y i C h0 h5 hy => by
    have hi : (0 : ℝ) ≤ i := i.cast_nonneg
    have he : (i : ℝ) ≤ E.ell i := by unfold Dat.ell; linarith [E.al_nonneg]
    have a1 := potc_near E y i
    have a2 := gap_bounds (x := E.ell i) (by linarith)
    have a3 : 1 / (1 + E.ell i) ≤ 1 / (1 + (i : ℝ)) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have a4 : 6 * |y| / (1 + (i : ℝ)) ≤ 6 / (1 + i) := div_le_div_of_nonneg_right (by linarith) (by linarith)
    have a5 : ‖((pot E i : ℝ) : ℂ)‖ ≤ C / (1 + i) := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h5
    have a6 : ‖((Real.log (1 + E.ell i) - dg (1 + E.ell i) : ℝ) : ℂ)‖ ≤ 1 / (1 + E.ell i) := by rw [Complex.norm_real]; exact a2
    have e : potc E y i - ((Real.log (1 + E.ell i) - dg (1 + E.ell i) : ℝ) : ℂ) = (potc E y i - pot E i) + pot E i - ((Real.log (1 + E.ell i) - dg (1 + E.ell i) : ℝ) : ℂ) := by ring
    rw [e, show (C + 7) / (1 + (i : ℝ)) = 6 / (1 + i) + C / (1 + i) + 1 / (1 + i) by ring]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (a1.trans a4) a5)) (a6.trans a3))
  have key : Bd D P (L + mm (ga D) (2 * t)) v (ew D t) = ∑ i ∈ range D.n, (potc D t i - ((Real.log (1 + D.ell i) - dg (1 + D.ell i) : ℝ) : ℂ)) * (v i * ew D t i) +
      ∑ κ ∈ range D.n, ((1 + (κ : ℝ) : ℝ) : ℂ) * (potc D' (-t) κ - ((Real.log (1 + D'.ell κ) - dg (1 + D'.ell κ) : ℝ) : ℂ)) * ((tv D P v κ / ((1 + (κ : ℝ) : ℝ) : ℂ)) * tv D P (ew D t) κ) +
      (tauC D (sg D + Complex.I * t) - (L + mm (ga D) (2 * t) : ℝ)) * ∑ i ∈ range D.n, v i * ew D t i := by
    have hB := B_wave h L t v
    have e1 : ∑ κ ∈ range D.n, ((1 + (κ : ℝ) : ℝ) : ℂ) * (potc D' (-t) κ - ((Real.log (1 + D'.ell κ) - dg (1 + D'.ell κ) : ℝ) : ℂ)) * ((tv D P v κ / ((1 + (κ : ℝ) : ℝ) : ℂ)) * tv D P (ew D t) κ) =
        ∑ κ ∈ range D.n, potc D' (-t) κ * tv D P (ew D t) κ * tv D P v κ - (∑ κ ∈ range D.n, (Real.log (1 + D.kay κ) : ℂ) * (tv D P (ew D t) κ * tv D P v κ) -
          ∑ κ ∈ range D.n, (dg (1 + D.kay κ) : ℂ) * (tv D P v κ * tv D P (ew D t) κ)) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun κ _ => ?_
      have h0 : ((1 + (κ : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + (κ : ℝ) : ℝ) ≠ 0)
      rw [h.ell_eq κ]
      generalize ((1 + (κ : ℝ) : ℝ) : ℂ) = q at *
      field_simp
      push_cast; ring
    have e2 : ∑ i ∈ range D.n, (potc D t i - ((Real.log (1 + D.ell i) - dg (1 + D.ell i) : ℝ) : ℂ)) * (v i * ew D t i) =
        ∑ i ∈ range D.n, potc D t i * ew D t i * v i - (∑ i ∈ range D.n, (Real.log (1 + D.ell i) : ℂ) * (ew D t i * v i) - ∑ i ∈ range D.n, (dg (1 + D.ell i) : ℂ) * (v i * ew D t i)) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by push_cast; ring
    have e3 : ∑ i ∈ range D.n, v i * ew D t i = ∑ i ∈ range D.n, ew D t i * v i := sum_congr rfl fun i _ => mul_comm _ _
    rw [e1, e2]
    unfold B at hB
    unfold Bd
    rw [e3]
    push_cast
    linear_combination hB
  have hn0 : (0 : ℝ) < D.n := by exact_mod_cast D.hn
  have hl : 0 ≤ Real.log D.n := Real.log_nonneg (by exact_mod_cast D.hn)
  have hE := h4 D hD t ht
  have hE0 := nr_nonneg (D := D) (ew D t)
  have hV0 := nr_nonneg (D := D) v
  have hD' := hD.dual h
  have ppos : ∀ (E : Dat) (c : ℝ) (i : ℕ), 0 < c → c / (1 + (i : ℝ)) ≤ pot E i → 0 < pot E i := fun E c i hc h => lt_of_lt_of_le (by positivity) h
  have b1 : ‖∑ i ∈ range D.n, (potc D t i - ((Real.log (1 + D.ell i) - dg (1 + D.ell i) : ℝ) : ℂ)) * (v i * ew D t i)‖ ≤ (C₁ + 7) / m₀ * (nr D v * nr D (ew D t)) :=
    cs (by positivity) fun i hi h0 _ => by
      have := h1 D hD.al hD.be i
      exact (pg D t i C₁ (ppos D _ i ‹_› this.1) this.2 ht).trans (div_le_div_of_nonneg_left (by positivity) hm (hv i hi h0))
  have b2 : ‖∑ κ ∈ range D.n, ((1 + (κ : ℝ) : ℝ) : ℂ) * (potc D' (-t) κ - ((Real.log (1 + D'.ell κ) - dg (1 + D'.ell κ) : ℝ) : ℂ)) * ((tv D P v κ / ((1 + (κ : ℝ) : ℝ) : ℂ)) * tv D P (ew D t) κ)‖ ≤
      (C₂ + 7) * (nr D (fun κ => tv D P v κ / ((1 + (κ : ℝ) : ℝ) : ℂ)) * nr D (tv D P (ew D t))) :=
    cs (by positivity) fun κ hκ _ _ => by
      have := h2 D' hD'.al hD'.be κ
      have hp : (0 : ℝ) < 1 + κ := by positivity
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
      have a := mul_le_mul_of_nonneg_left (pg D' (-t) κ C₂ (ppos D' _ κ ‹_› this.1) this.2 (by rw [abs_neg]; exact ht)) hp.le
      rwa [mul_div_cancel₀ _ hp.ne'] at a
  have b3 : nr D (fun κ => tv D P v κ / ((1 + (κ : ℝ) : ℝ) : ℂ)) ≤ s := by
    refine Real.sqrt_le_iff.2 ⟨hs, (sum_le_sum fun κ _ => ?_).trans hsv⟩
    have hp : (1 : ℝ) ≤ 1 + κ := by linarith [(κ.cast_nonneg : (0 : ℝ) ≤ κ)]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by nlinarith)
  rw [nr_tv h.sys] at b2
  have b4 : ‖(tauC D (sg D + Complex.I * t) - (L + mm (ga D) (2 * t) : ℝ)) * ∑ i ∈ range D.n, v i * ew D t i‖ ≤ C₃ / D.n * (nr D v * nr D (ew D t)) := by
    rw [norm_mul]; exact mul_le_mul (h3 D hD L hL t ht) (cs_one _ _) (norm_nonneg _) (by positivity)
  rw [key]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1 (b2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b3 hE0) (by positivity))))) b4).trans ?_)
  have q1 : (C₁ + 7) / m₀ * (nr D v * nr D (ew D t)) ≤ K * (1 / m₀ * nr D v) * nr D (ew D t) := by
    rw [show (C₁ + 7) / m₀ * (nr D v * nr D (ew D t)) = (C₁ + 7) * (1 / m₀ * nr D v) * nr D (ew D t) by ring]
    gcongr; linarith
  have q2 : (C₂ + 7) * (s * nr D (ew D t)) ≤ K * s * nr D (ew D t) := by
    rw [← mul_assoc]; gcongr; linarith
  have q3 : C₃ / D.n * (nr D v * nr D (ew D t)) ≤ K * (1 / D.n * nr D v) * nr D (ew D t) := by
    rw [show C₃ / D.n * (nr D v * nr D (ew D t)) = C₃ * (1 / D.n * nr D v) * nr D (ew D t) by ring]
    gcongr; linarith
  calc _ ≤ K * ((1 / m₀ + 1 / D.n) * nr D v + s) * nr D (ew D t) := by linarith
    _ ≤ K * ((1 / m₀ + 1 / D.n) * nr D v + s) * (C₄ * (2 + Real.log D.n)) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = _ := by ring

end ConservedQuantity.Digam

/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the basis of a sector is fixed by its signs up to one phase (`frame_unique`), and a vector near a wave stays near a
wave under an isometry of the sectors (`near_carry`).
-/
import PairingMeasurements.StateMass
import PairingMeasurements.StateDual

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings SectorRow Radial SectorDat PairingMeasurements.State HalfStrip Form
open PairingMeasurements.Wave (ew Par)

variable {a : Fin 5 → ℕ} {y : ℕ} {D : Dat} {e E : ℕ → SpinIndex a → ℂ} {X Y : Op a}

/-- The link of two neighbours is negative. -/
lemma tri_neg (D : Dat) {i : ℕ} (hi : i + 1 < D.n) : tri D i (i + 1) < 0 := by
  unfold tri
  rw [ite_eq_right (by omega), ite_eq_left rfl, neg_lt_zero]
  exact Real.sqrt_pos.2 (mul_pos (D.cb_pos hi) (D.ca_pos hi))

lemma eq_one_of {z : ℂ} {r : ℝ} (h1 : ‖z‖ = 1) (h2 : z = (r : ℂ)) (h3 : 0 < r) : z = 1 := by
  rw [h2, Complex.norm_real, Real.norm_of_nonneg h3.le] at h1
  rw [h2, h1, Complex.ofReal_one]

/-- **The basis is fixed by the signs of the links, up to one phase.** -/
theorem frame_unique (hX : X.IsHermitian) (hF : Frame a y X Y D e) (h1 : ∀ i < D.n, star (E i) ⬝ᵥ E i = 1) (h2 : ∀ i < D.n, ∀ k, tot a k *ᵥ E i = 0) (h3 : ∀ i < D.n, pairCas a 0 4 *ᵥ E i = ((rcas y : ℝ) : ℂ) • E i)
    (h4 : ∀ i < D.n, X *ᵥ E i = ((D.ell i * (D.ell i + 1) : ℝ) : ℂ) • E i) (h5 : ∀ i, i + 1 < D.n → ∃ r : ℝ, r < 0 ∧ star (E i) ⬝ᵥ (Y *ᵥ E (i + 1)) = (r : ℂ)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i < D.n, E i = u • e i := by
  have key : ∀ i < D.n, E i = (star (e i) ⬝ᵥ E i) • e i := fun i hi => by
    conv_lhs => rw [hF.span (E i) (h2 i hi) (h3 i hi)]
    refine sum_eq_single_of_mem i (mem_range.2 hi) fun j hj hne => ?_
    have hj' := mem_range.1 hj
    rw [eigen_ortho hX (hF.diag j hj') (h4 i hi) fun h => hne ?_, zero_smul]
    have p1 := D.ell_nonneg j; have p2 := D.ell_nonneg i
    have h6 : (D.ell j - D.ell i) * (D.ell j + D.ell i + 1) = 0 := by linear_combination h
    have h7 : D.ell j - D.ell i = 0 := (mul_eq_zero.1 h6).resolve_right (by positivity)
    unfold Dat.ell at h7
    exact_mod_cast (by linarith : (j : ℝ) = i)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℂ, u = fun i => star (e i) ⬝ᵥ E i := ⟨_, rfl⟩
  have key : ∀ i < D.n, E i = u i • e i := fun i hi => by rw [hu]; exact key i hi
  have hu1 : ∀ i < D.n, star (u i) * u i = 1 := fun i hi => by
    have := h1 i hi
    rw [key i hi, star_smul, smul_dotProduct, dotProduct_smul, hF.orth i hi i hi, ite_eq_left rfl, smul_eq_mul, smul_eq_mul, mul_one] at this
    exact this
  have hstep : ∀ i, i + 1 < D.n → u (i + 1) = u i := fun i hi => by
    obtain ⟨r, hr, h6⟩ := h5 i hi
    have hi' : i < D.n := by omega
    rw [key i hi', key (i + 1) hi, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, hF.trid i hi', sum_eq_single_of_mem (i + 1) (mem_range.2 hi) fun j hj hne => by
      rw [hF.orth j (mem_range.1 hj) (i + 1) hi, ite_eq_right hne, mul_zero], hF.orth (i + 1) hi (i + 1) hi, ite_eq_left rfl, mul_one, smul_eq_mul, smul_eq_mul] at h6
    have ht := tri_neg D hi
    have h7 : star (u i) * u (i + 1) = ((r / tri D i (i + 1) : ℝ) : ℂ) := by
      have h8 : (tri D i (i + 1) : ℂ) ≠ 0 := by exact_mod_cast ht.ne
      push_cast
      rw [eq_div_iff h8, ← h6]; ring
    have h9 : ∀ i < D.n, ‖u i‖ = 1 := fun i hi => by
      have h0 := congrArg norm (hu1 i hi)
      rw [norm_mul, norm_star, norm_one] at h0
      nlinarith [norm_nonneg (u i)]
    have h10 := eq_one_of (by rw [norm_mul, norm_star, h9 i hi', h9 _ hi, one_mul]) h7 (div_pos_of_neg_of_neg hr ht)
    calc u (i + 1) = (star (u i) * u i) * u (i + 1) := by rw [hu1 i hi', one_mul]
      _ = u i * (star (u i) * u (i + 1)) := by ring
      _ = u i := by rw [h10, mul_one]
  have hall : ∀ i < D.n, u i = u 0 := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun hi => (hstep i hi).trans (ih (by omega))
  refine ⟨u 0, ?_, fun i hi => by rw [key i hi, hall i hi]⟩
  have h0 := congrArg norm (hu1 0 D.hn)
  rw [norm_mul, norm_star, norm_one] at h0
  nlinarith [norm_nonneg (u 0)]

/-- **A change of the order.** -/
theorem near_carry (al be be' Δ A C₀ : ℝ) (hbe : |be| ≤ al) (hbe' : |be'| ≤ al) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀) : ∃ (C : ℝ) (n₀ : ℕ), 1 ≤ C ∧
    ∀ (a a' : Fin 5 → ℕ) (y y' : ℕ) (I K J L : Fin 5) (D D' : Dat) (Y : Op a) (Y' : Op a') (e : ℕ → SpinIndex a → ℂ) (e' : ℕ → SpinIndex a' → ℂ) (U : EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex a')) (u : ℂ),
      Frame a y (pairCas a I K) Y D e → Frame a' y' (pairCas a' J L) Y' D' e' → Par al be Δ D → Par al be' Δ D' → D'.n = D.n → n₀ ≤ D.n → (∀ v, ‖U v‖ = ‖v‖) → (∀ f v, op a' J L f (U v) = U (op a I K f v)) → ‖u‖ = 1 →
        (∀ i < D.n, U (WithLp.toLp 2 (e i)) = u • WithLp.toLp 2 (e' i)) → ∀ θ X δ t c v, 0 ≤ θ → θ ≤ 1 / 4 → 0 ≤ X → 0 ≤ δ → Real.exp X ≤ C₀ * D.n → |t| ≤ A → Near a' J L D' e' θ X δ t c (U v) →
          ∃ c₂, Near a I K D e θ X (C * δ) t c₂ v := by
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  obtain ⟨c₁, C₁, n₁, hc₁, hC₁, h1⟩ := ew_near al be Δ A hbe hA
  obtain ⟨c₂, C₂, n₂, hc₂, hC₂, h2⟩ := ew_near al be' Δ A hbe' hA
  obtain ⟨C₃, hC₃, h3⟩ := band_coef al C₀ hal hC₀
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * C₂ + C₂ / c₁ * (2 * C₁) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨1 + C₂ / c₁ + C₃ * Q * Real.exp (4 * (1 / 4)), max 1 (max n₁ n₂), by linarith [mul_nonneg (mul_nonneg hC₃ hQ0) (Real.exp_pos (4 * (1 / 4))).le, div_nonneg hC₂ hc₁.le], ?_⟩
  intro a a' y y' I K J L D D' Y Y' e e' U u hF hF' hD hD' hn hn0 hU hUo hu hUe θ X δ t c v hθ0 hθ hX hδ hXn ht hN
  have hn1 : 1 ≤ D.n := (le_max_left _ _).trans hn0
  have hnp : (0 : ℝ) < D.n := by exact_mod_cast hn1
  obtain ⟨κ, g1, g2, g3⟩ := h1 D hD ((le_max_left _ _).trans ((le_max_right _ _).trans hn0)) t ht
  obtain ⟨κ', g1', g2', g3'⟩ := h2 D' hD' (by rw [hn]; exact (le_max_right _ _).trans ((le_max_right _ _).trans hn0)) t ht
  rw [hn] at g3'
  have hκ : 0 < ‖κ‖ := hc₁.trans_le g1
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 hκ
  have hu0 : u ≠ 0 := by rw [← norm_pos_iff, hu]; exact one_pos
  have hrat : ‖κ' / κ‖ ≤ C₂ / c₁ := by rw [norm_div]; exact div_le_div₀ hC₂ g2' hc₁ g1
  have hui : ‖u⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  -- the image of a combination of the basis
  have hvec : ∀ w : ℕ → ℂ, U (SectorRow.vec D e w) = u • SectorRow.vec D' e' w := fun w => by
    have e1 : ∀ (b : Fin 5 → ℕ) (D : Dat) (e : ℕ → SpinIndex b → ℂ), SectorRow.vec D e w = ∑ i ∈ range D.n, w i • WithLp.toLp 2 (e i) := fun b D e => by
      refine (WithLp.ofLp_injective 2) ?_
      rw [WithLp.ofLp_sum]; rfl
    rw [e1, e1, map_sum, smul_sum, hn]
    refine sum_congr rfl fun i hi => ?_
    rw [map_smul, hUe i (mem_range.1 hi), smul_comm]
  have hco : ∀ i < D.n, ‖(c * u⁻¹) * (ew D' t i - κ' / κ * ew D t i)‖ ≤ (δ * Q) * er D.n i + 0 := fun i hi => by
    have r1 := g3 i hi; have r2 := g3' i hi
    obtain ⟨g, hg⟩ : ∃ g : ℂ, g = ((√(1 + (i : ℝ)))⁻¹ : ℝ) * Complex.exp (Complex.I * ((-(2 * t * Real.log (1 + i)) : ℝ) : ℂ)) := ⟨_, rfl⟩
    rw [← hg] at r1 r2
    have r3 := ew_er hi
    have e1 : ew D' t i - κ' / κ * ew D t i = (ew D' t i - κ' * g) - κ' / κ * (ew D t i - κ * g) := by field_simp; ring
    have r4 : ‖ew D' t i - κ' * g‖ ≤ 2 * C₂ * er D.n i := r2.trans (by rw [mul_assoc]; linarith [mul_le_mul_of_nonneg_left r3 hC₂])
    have r5 : ‖ew D t i - κ * g‖ ≤ 2 * C₁ * er D.n i := r1.trans (by rw [mul_assoc]; linarith [mul_le_mul_of_nonneg_left r3 hC₁])
    have r6 : ‖ew D' t i - κ' / κ * ew D t i‖ ≤ Q * er D.n i := by
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have := mul_le_mul hrat r5 (norm_nonneg _) (by positivity)
      rw [hQ]; linarith
    rw [norm_mul, norm_mul, hui, mul_one, add_zero, mul_assoc]
    exact mul_le_mul hN.1 r6 (norm_nonneg _) hδ
  have hb := h3 a y D e Y I K hF hD.al X (δ * Q) D.n hX (by positivity) hXn hnp (fun i => (c * u⁻¹) * (ew D' t i - κ' / κ * ew D t i)) (fun _ => 0) hco (fun _ _ => le_rfl)
    (by simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]; positivity)
  refine ⟨c * u⁻¹ * (κ' / κ), ?_, fun k hk => ?_⟩
  · rw [norm_mul, norm_mul, hui, mul_one]
    have r1 := mul_le_mul hN.1 hrat (norm_nonneg _) hδ
    have r2 : 0 ≤ (1 + C₃ * Q * Real.exp (4 * (1 / 4))) * δ := by positivity
    linarith
  · have e1 : op a I K (hat k) (v - (c * u⁻¹ * (κ' / κ)) • SectorRow.vec D e (ew D t)) =
        op a I K (hat k) (v - (c * u⁻¹) • SectorRow.vec D e (ew D' t)) + op a I K (hat k) (SectorRow.vec D e fun i => (c * u⁻¹) * (ew D' t i - κ' / κ * ew D t i)) := by
      have e2 : (SectorRow.vec D e fun i => (c * u⁻¹) * (ew D' t i - κ' / κ * ew D t i)) = (c * u⁻¹) • SectorRow.vec D e (ew D' t) - (c * u⁻¹ * (κ' / κ)) • SectorRow.vec D e (ew D t) := by
        rw [← State.vec_smul, ← State.vec_smul, ← vec_sub]
        refine vec_congr fun i _ => by ring
      rw [e2]; unfold op; rw [← map_add]; congr 1; abel
    have r1 : ‖op a I K (hat k) (v - (c * u⁻¹) • SectorRow.vec D e (ew D' t))‖ ≤ δ * ep θ X k := by
      rw [← hU, ← hUo, map_sub, map_smul, hvec, smul_smul, inv_mul_cancel_right₀ hu0]
      exact hN.2 k hk
    have r2 := (hb k hk).trans (mul_le_mul_of_nonneg_left (ep_anti hθ0 hθ hX hk) (by positivity))
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add r1 r2).trans ?_)
    have r3 : 0 ≤ C₂ / c₁ * δ * ep θ X k := mul_nonneg (by positivity) (ep_pos _ _ _).le
    linarith

end PairingMeasurements.StateSite

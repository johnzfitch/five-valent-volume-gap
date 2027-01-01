/-
The two bases of a sector: their overlaps are the orthonormal polynomials of `Dat.Sys`, after a choice of the phases.
-/
import PairingMeasurements.SectorFrame
import PairingMeasurements.RadialKernel

namespace PairingMeasurements.SectorRow

open Matrix Finset VolumeGap Radial SectorDat ConservedQuantity

/-- The weight. -/
noncomputable def wgt (D : Dat) : ℕ → ℝ
  | 0 => 1
  | i + 1 => wgt D i * (D.cb (D.ell i) / D.ca (D.ell (i + 1)))

lemma wgt_weight (D : Dat) : D.Weight (wgt D) := by
  constructor
  · intro i
    induction i with
    | zero => intro _; exact one_pos
    | succ i ih => intro hi; exact mul_pos (ih (by omega)) (div_pos (D.cb_pos hi) (D.ca_pos hi))
  · intro i hi
    rw [wgt, mul_assoc, div_mul_cancel₀ _ (D.ca_pos hi).ne']

lemma tri_sum (D : Dat) (w : ℕ → ℂ) {i : ℕ} (hi : i < D.n) : ∑ j ∈ range D.n, (tri D i j : ℂ) * w j =
    D.vd (D.ell i) * w i - (if i = 0 then 0 else (√(D.cb (D.ell (i - 1)) * D.ca (D.ell i)) : ℂ) * w (i - 1)) -
      (if i + 1 < D.n then (√(D.cb (D.ell i) * D.ca (D.ell (i + 1))) : ℂ) * w (i + 1) else 0) := by
  have h : ∀ j ∈ range D.n, (tri D i j : ℂ) * w j = (if j = i then (D.vd (D.ell i) : ℂ) * w i else 0) -
      (if j = i - 1 then (if i = 0 then 0 else (√(D.cb (D.ell (i - 1)) * D.ca (D.ell i)) : ℂ) * w (i - 1)) else 0) -
      (if j = i + 1 then (√(D.cb (D.ell i) * D.ca (D.ell (i + 1))) : ℂ) * w (i + 1) else 0) := fun j _ => by
    unfold tri
    rcases lt_trichotomy i j with h1 | h1 | h1
    · rw [ite_eq_right h1.ne, ite_eq_right h1.ne', ite_eq_right (show ¬j = i - 1 by omega)]
      split_ifs with h2 h3
      · subst h2; push_cast; ring
      · omega
      · simp
    · subst h1
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (show ¬i = i + 1 by omega)]
      split_ifs with h2 h3 <;> first | omega | ring
    · rw [ite_eq_right h1.ne', ite_eq_right h1.ne, ite_eq_right (show ¬j = i + 1 by omega), ite_eq_right (show ¬j = i + 1 by omega)]
      split_ifs with h2 h3 h4 h5 <;> try omega
      · subst h2; rw [Nat.add_sub_cancel]; push_cast; ring
      · simp
  rw [sum_congr rfl h, sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq', ite_eq_left (mem_range.2 hi), ite_eq_left (mem_range.2 (by omega : i - 1 < D.n))]
  simp only [mem_range]

variable {a : Fin 5 → ℕ} {y : ℕ} {X Y : Op a} {D D' : Dat} {e f : ℕ → SpinIndex a → ℂ}

lemma star_dot {ι : Type*} [Fintype ι] (x z : ι → ℂ) : star (star x ⬝ᵥ z) = star z ⬝ᵥ x := by rw [← star_dotProduct_star, star_star]

lemma parseval (h : Frame a y X Y D e) {φ χ : SpinIndex a → ℂ} (h1 : ∀ k, tot a k *ᵥ φ = 0) (h2 : pairCas a 0 4 *ᵥ φ = ((rcas y : ℝ) : ℂ) • φ) :
    star χ ⬝ᵥ φ = ∑ i ∈ range D.n, star (star (e i) ⬝ᵥ χ) * (star (e i) ⬝ᵥ φ) := by
  conv_lhs => rw [h.span φ h1 h2]
  rw [dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]
  rw [star_dot]

/-- **The two bases of a sector.** The second basis is `θ κ • f κ`. -/
theorem join (he : Frame a y X Y D e) (hf : Frame a y Y X D' f) (hn : D'.n = D.n) (hk : ∀ κ, D'.ell κ = D.kay κ) :
    ∃ (P : ℕ → ℕ → ℝ) (θ : ℕ → ℂ), (∀ κ, star (θ κ) * θ κ = 1) ∧ D.Sys (wgt D) P ∧
      ∀ i < D.n, ∀ κ < D.n, star (e i) ⬝ᵥ (θ κ • f κ) = ((√(wgt D i) * P κ i : ℝ) : ℂ) := by
  have hW := wgt_weight D
  set W := wgt D with hWd
  let u : ℕ → ℕ → ℂ := fun κ i => star (e i) ⬝ᵥ f κ
  have eq0 : ∀ κ < D.n, ∀ i < D.n, ∑ j ∈ range D.n, (tri D i j : ℂ) * u κ j = ((D.kay κ * (D.kay κ + 1) : ℝ) : ℂ) * u κ i := fun κ hκ i hi => by
    rw [← he.trid i hi, hf.diag κ (by omega), dotProduct_smul, hk, smul_eq_mul]
  have hpos : ∀ i, i + 1 < D.n → 0 < √(D.cb (D.ell i) * D.ca (D.ell (i + 1))) := fun i hi => Real.sqrt_pos.2 (mul_pos (D.cb_pos hi) (D.ca_pos hi))
  have hun : ∀ κ < D.n, ∑ i ∈ range D.n, star (u κ i) * u κ i = 1 := fun κ hκ => by
    rw [← parseval he (hf.inv κ (by omega)) (hf.sec κ (by omega)), hf.orth κ (by omega) κ (by omega), ite_eq_left rfl]
  have h0 : ∀ κ < D.n, u κ 0 ≠ 0 := fun κ hκ h => by
    have : ∀ i, i < D.n → u κ i = 0 := fun i => by
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        rcases i with - | i
        · exact h
        have h1 := eq0 κ hκ i (by omega)
        rw [tri_sum D _ (by omega), ite_eq_left hi, ih i (by omega) (by omega)] at h1
        have h2 : (if i = 0 then 0 else (√(D.cb (D.ell (i - 1)) * D.ca (D.ell i)) : ℂ) * u κ (i - 1)) = 0 := by
          split_ifs with h3
          · rfl
          · rw [ih (i - 1) (by omega) (by omega), mul_zero]
        rw [h2] at h1
        have h3 : ((√(D.cb (D.ell i) * D.ca (D.ell (i + 1))) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos i hi).ne'
        refine (mul_eq_zero.1 ?_).resolve_left h3
        linear_combination -h1
    have h1 := hun κ hκ
    rw [sum_eq_zero fun i hi => by rw [this i (mem_range.1 hi), mul_zero]] at h1
    exact zero_ne_one h1
  let θ : ℕ → ℂ := fun κ => if κ < D.n then star (u κ 0) / ‖u κ 0‖ else 1
  have hθ : ∀ κ, star (θ κ) * θ κ = 1 := fun κ => by
    simp only [θ]
    split_ifs with h
    · have h1 : ((‖u κ 0‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 (h0 κ h))
      have h2 : u κ 0 * star (u κ 0) = (‖u κ 0‖ : ℂ) ^ 2 := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      simp only [star_div₀, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal] at h2 ⊢
      field_simp
      linear_combination h2
    · simp
  have hv : ∀ i κ, star (e i) ⬝ᵥ (θ κ • f κ) = θ κ * u κ i := fun i κ => by rw [dotProduct_smul, smul_eq_mul]
  have eq1 : ∀ κ < D.n, ∀ i < D.n, ∑ j ∈ range D.n, (tri D i j : ℂ) * (θ κ * u κ j) = ((D.kay κ * (D.kay κ + 1) : ℝ) : ℂ) * (θ κ * u κ i) := fun κ hκ i hi => by
    rw [mul_left_comm, ← eq0 κ hκ i hi, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have real : ∀ κ < D.n, ∀ i, i < D.n → (θ κ * u κ i).im = 0 := fun κ hκ i => by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases i with - | i
      · have h2 : star (u κ 0) * u κ 0 = ((‖u κ 0‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have : θ κ * u κ 0 = ((‖u κ 0‖ ^ 2 / ‖u κ 0‖ : ℝ) : ℂ) := by
          simp only [θ, ite_eq_left hκ]; rw [div_mul_eq_mul_div, h2]; push_cast; rfl
        rw [this, Complex.ofReal_im]
      have h1 := congrArg Complex.im (eq1 κ hκ i (by omega))
      rw [tri_sum D _ (by omega), ite_eq_left hi, Complex.sub_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul, ih i (by omega) (by omega)] at h1
      have h2 : (if i = 0 then 0 else (√(D.cb (D.ell (i - 1)) * D.ca (D.ell i)) : ℂ) * (θ κ * u κ (i - 1))).im = 0 := by
        split_ifs with h3
        · rfl
        · rw [Complex.im_ofReal_mul, ih (i - 1) (by omega) (by omega), mul_zero]
      rw [h2] at h1
      refine (mul_eq_zero.1 ?_).resolve_left (hpos i hi).ne'
      linarith
  let P : ℕ → ℕ → ℝ := fun κ i => (θ κ * u κ i).re / √(W i)
  have hs : ∀ i < D.n, 0 < √(W i) := fun i hi => Real.sqrt_pos.2 (hW.pos i hi)
  have hP : ∀ i < D.n, ∀ κ < D.n, θ κ * u κ i = ((√(W i) * P κ i : ℝ) : ℂ) := fun i hi κ hκ => by
    have : √(W i) * P κ i = (θ κ * u κ i).re := mul_div_cancel₀ _ (hs i hi).ne'
    rw [this]; exact Complex.ext rfl (real κ hκ i hi)
  have eigP : ∀ κ < D.n, ∀ i < D.n, D.opV (P κ) i = D.kay κ * (D.kay κ + 1) * P κ i := fun κ hκ i hi => by
    have h1 := eq1 κ hκ i hi
    rw [tri_sum D _ hi, hP i hi κ hκ] at h1
    have h2 : (if i = 0 then 0 else (√(D.cb (D.ell (i - 1)) * D.ca (D.ell i)) : ℂ) * (θ κ * u κ (i - 1))) = ((√(W i) * (D.ca (D.ell i) * P κ (i - 1)) : ℝ) : ℂ) := by
      split_ifs with h3
      · subst h3; rw [D.ca_zero]; simp
      · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [Nat.add_sub_cancel, hP i (by omega) κ hκ, ← Complex.ofReal_mul]
        congr 1
        have h4 : √(D.cb (D.ell i) * D.ca (D.ell (i + 1))) * √(W i) = √(W (i + 1)) * D.ca (D.ell (i + 1)) := by
          rw [← Real.sqrt_mul (mul_pos (D.cb_pos hi) (D.ca_pos hi)).le, show D.cb (D.ell i) * D.ca (D.ell (i + 1)) * W i = W (i + 1) * D.ca (D.ell (i + 1)) ^ 2 by
            linear_combination -(D.ca (D.ell (i + 1))) * hW.step i hi, Real.sqrt_mul (hW.pos _ hi).le, Real.sqrt_sq (D.ca_pos hi).le]
        linear_combination P κ i * h4
    have h3 : (if i + 1 < D.n then (√(D.cb (D.ell i) * D.ca (D.ell (i + 1))) : ℂ) * (θ κ * u κ (i + 1)) else 0) = ((√(W i) * (D.cb (D.ell i) * P κ (i + 1)) : ℝ) : ℂ) := by
      split_ifs with h3
      · rw [hP (i + 1) h3 κ hκ, ← Complex.ofReal_mul]
        congr 1
        have h4 : √(D.cb (D.ell i) * D.ca (D.ell (i + 1))) * √(W (i + 1)) = √(W i) * D.cb (D.ell i) := by
          rw [← Real.sqrt_mul (mul_pos (D.cb_pos h3) (D.ca_pos h3)).le, show D.cb (D.ell i) * D.ca (D.ell (i + 1)) * W (i + 1) = W i * D.cb (D.ell i) ^ 2 by
            linear_combination D.cb (D.ell i) * hW.step i h3, Real.sqrt_mul (hW.pos _ hi).le, Real.sqrt_sq (D.cb_pos h3).le]
        linear_combination P κ (i + 1) * h4
      · rw [D.cb_last (by omega)]; simp
    rw [h2, h3] at h1
    have h4 : √(W i) * D.opV (P κ) i = √(W i) * (D.kay κ * (D.kay κ + 1) * P κ i) := by
      have : D.vd (D.ell i) * (√(W i) * P κ i) - √(W i) * (D.ca (D.ell i) * P κ (i - 1)) - √(W i) * (D.cb (D.ell i) * P κ (i + 1)) = D.kay κ * (D.kay κ + 1) * (√(W i) * P κ i) := by
        exact_mod_cast h1
      unfold Dat.opV; linear_combination this
    exact mul_left_cancel₀ (hs i hi).ne' h4
  refine ⟨P, θ, hθ, ⟨hW, fun κ hκ => ⟨by omega, eigP κ hκ⟩, fun i j hi hj => ?_, fun κ κ' hκ hκ' => ?_⟩, fun i hi κ hκ => by rw [hv, hP i hi κ hκ]⟩
  · have h1 := parseval hf (φ := e j) (χ := e i) (he.inv j hj) (he.sec j hj)
    rw [he.orth i hi j hj, hn] at h1
    have h2 : ∀ κ ∈ range D.n, star (star (f κ) ⬝ᵥ e i) * (star (f κ) ⬝ᵥ e j) = ((√(W i) * P κ i * (√(W j) * P κ j) : ℝ) : ℂ) := fun κ hκ => by
      have e1 : ∀ i, star (star (f κ) ⬝ᵥ e i) = u κ i := fun i => star_dot _ _
      have e2 : star (f κ) ⬝ᵥ e j = star (u κ j) := by rw [← e1, star_star]
      have e3 : ((√(W j) * P κ j : ℝ) : ℂ) = star (θ κ * u κ j) := by rw [hP j hj κ (mem_range.1 hκ), Complex.star_def, Complex.conj_ofReal]
      rw [e1, e2, Complex.ofReal_mul, ← hP i hi κ (mem_range.1 hκ), e3, star_mul']
      linear_combination -(u κ i * star (u κ j)) * hθ κ
    rw [sum_congr rfl h2, ← Complex.ofReal_sum] at h1
    have h3 : √(W i) * √(W j) * ∑ κ ∈ range D.n, P κ i * P κ j = if i = j then 1 else 0 := by
      have : ∑ κ ∈ range D.n, √(W i) * P κ i * (√(W j) * P κ j) = if i = j then 1 else 0 := by
        split_ifs at h1 ⊢ <;> exact_mod_cast h1.symm
      rw [← this, mul_sum]; exact sum_congr rfl fun κ _ => by ring
    split_ifs with h4
    · subst h4; rw [ite_eq_left rfl, Real.mul_self_sqrt (hW.pos i hi).le] at h3; exact h3
    · rw [ite_eq_right h4] at h3
      rw [(mul_eq_zero.1 h3).resolve_left (mul_pos (hs i hi) (hs j hj)).ne', mul_zero]
  · have h1 := parseval he (φ := f κ') (χ := f κ) (hf.inv κ' (by omega)) (hf.sec κ' (by omega))
    rw [hf.orth κ (by omega) κ' (by omega)] at h1
    have h2 : ∀ i ∈ range D.n, star (star (e i) ⬝ᵥ f κ) * (star (e i) ⬝ᵥ f κ') = θ κ * star (θ κ') * ((W i * (P κ i * P κ' i) : ℝ) : ℂ) := fun i hi => by
      have e1 : W i * (P κ i * P κ' i) = √(W i) * P κ i * (√(W i) * P κ' i) := by linear_combination -(P κ i * P κ' i) * Real.mul_self_sqrt (hW.pos i (mem_range.1 hi)).le
      have e3 : ((√(W i) * P κ i : ℝ) : ℂ) = star (θ κ * u κ i) := by rw [hP i (mem_range.1 hi) κ hκ, Complex.star_def, Complex.conj_ofReal]
      rw [e1, Complex.ofReal_mul, ← hP i (mem_range.1 hi) κ' hκ', e3, star_mul']
      change star (u κ i) * u κ' i = _
      linear_combination -(star (u κ i) * u κ' i) * (star (θ κ) * θ κ * hθ κ' + hθ κ)
    rw [sum_congr rfl h2, ← mul_sum, ← Complex.ofReal_sum] at h1
    split_ifs with h3
    · subst h3
      rw [ite_eq_left rfl, mul_comm (θ κ), hθ, one_mul] at h1
      exact_mod_cast h1.symm
    · rw [ite_eq_right h3] at h1
      have h4 : θ κ * star (θ κ') ≠ 0 := fun h => by
        rcases mul_eq_zero.1 h with h | h
        · have := hθ κ; rw [h, mul_zero] at this; exact zero_ne_one this
        · have := hθ κ'; rw [h, zero_mul] at this; exact zero_ne_one this
      exact_mod_cast (mul_eq_zero.1 h1.symm).resolve_left h4

end PairingMeasurements.SectorRow

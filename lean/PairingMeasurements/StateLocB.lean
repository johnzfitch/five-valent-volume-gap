/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the energy of a vector in one band (`loc_energy`).
-/
import PairingMeasurements.StateLoc

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings SectorRow Radial SectorDat PairingMeasurements.State HalfStrip Form

variable {a : Fin 5 → ℕ} {y : ℕ} {D : Dat} {e : ℕ → SpinIndex a → ℂ} {I K K' L' : Fin 5} {v : EuclideanSpace ℂ (SpinIndex a)} {δ : ℝ}

/-- The mass near a band. -/
lemma near_sum (hIK : I ≠ K) (hF : Frame a y (pairCas a I K) (pairCas a K' L') D e) (hv : v ∈ secSp a y) (hδ : 0 ≤ δ) (h : ∀ k : ℕ, ‖op a I K (hat k) v‖ ≤ δ) (k : ℕ) :
    ∑ i ∈ range D.n, (if |Real.log (1 + D.ell i) - k| < 2 then ‖co e v i‖ ^ 2 else 0) ≤ 49 * δ ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun l => if |Real.log (1 + l) - k| < 2 then 1 else 0 := ⟨_, rfl⟩
  have hg1 : ∀ l, |g l| ≤ 1 := fun l => by rw [hg]; dsimp only; split_ifs <;> simp
  have e1 : ∑ i ∈ range D.n, (if |Real.log (1 + D.ell i) - k| < 2 then ‖co e v i‖ ^ 2 else 0) = ‖op a I K g v‖ ^ 2 := by
    have : op a I K g v = SectorRow.vec D e fun i => (g (D.ell i) : ℂ) * co e v i := by
      conv_lhs => rw [← vec_co hF hv]
      rw [← opc_real]; exact opA_vec hF _ _
    rw [this, norm_vec hF]
    refine sum_congr rfl fun i _ => ?_
    rw [hg]; dsimp only
    split_ifs <;> simp
  have e2 : op a I K g v = ∑ j ∈ range (k + 4), op a I K (fun l => g l * hat j l) v := by
    rw [← op_sum]
    refine op_congr hIK (fun l hl _ => ?_) v
    rw [← mul_sum]
    by_cases hc : |Real.log (1 + l) - k| < 2
    · rw [hat_sum hl (by push_cast; linarith [(abs_lt.1 hc).2]), mul_one]
    · rw [hg]; dsimp only; rw [ite_eq_right hc, zero_mul]
  have e3 : ∀ j ∈ range (k + 4), ‖op a I K (fun l => g l * hat j l) v‖ ≤ if j ∈ Icc (k - 3) (k + 3) then δ else 0 := fun j hj => by
    split_ifs with hc
    · refine (op_le hIK (g := hat j) (fun l _ => ?_) v).trans (h j)
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hg1 l)
    · refine le_of_eq ?_
      rw [op_congr hIK (g := fun _ => 0) (fun l _ _ => ?_), op_const, Complex.ofReal_zero, zero_smul, norm_zero]
      rw [hg]; dsimp only
      split_ifs with h1
      · rw [one_mul]
        by_contra h0
        have h2 := abs_lt.1 (hat_supp h0)
        have h3 := abs_lt.1 h1
        have h4 : j + 3 < k := by
          have := mem_range.1 hj
          rw [mem_Icc] at hc; omega
        have h5 : (j : ℝ) + 3 < k := by exact_mod_cast h4
        linarith
      · rw [zero_mul]
  have e4 : ‖op a I K g v‖ ≤ 7 * δ := by
    rw [e2]
    refine (norm_sum_le _ _).trans ((sum_le_sum e3).trans ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hδ
    have : ((range (k + 4)).filter fun j => j ∈ Icc (k - 3) (k + 3)).card ≤ 7 := by
      refine (card_le_card fun j hj => (mem_filter.1 hj).2).trans ?_
      rw [Nat.card_Icc]; omega
    exact_mod_cast this
  rw [e1]
  refine (pow_le_pow_left₀ (norm_nonneg _) e4 2).trans (le_of_eq (by ring))

/-- **The energy in one band.** -/
theorem loc_energy (hIK : I ≠ K) (hKL : K' ≠ L') (hF : Frame a y (pairCas a I K) (pairCas a K' L') D e) (hv : v ∈ secSp a y) (hδ : 0 ≤ δ) (h : ∀ k : ℕ, ‖op a I K (hat k) v‖ ≤ δ) (k : ℕ) :
    ‖op a K' L' (fun l => 1 + l) (op a I K (hat k) v)‖ ^ 2 ≤ 32 * Real.exp (4 - 4 * k) * ‖op a K' L' (fun l => √(l * (l + 1))) (op a I K gl v)‖ ^ 2 +
      106624 * (D.A * D.C) * Real.exp (4 - 2 * k) * δ ^ 2 + 2 * δ ^ 2 := by
  have hD0 : ∀ i, 0 ≤ D.ell i := D.ell_nonneg
  have hAC : 0 ≤ D.A * D.C := mul_nonneg (zero_le_one.trans (Wave.A_pos D)) ((zero_le_one.trans (Wave.A_pos D)).trans (le_trans (by unfold Dat.A; exact le_rfl) D.hC))
  set x := co e v with hx
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℂ, w = fun i => (gl (D.ell i) : ℂ) * x i := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun i => hat k (D.ell i) / gl (D.ell i) := ⟨_, rfl⟩
  have hvx : SectorRow.vec D e x = v := vec_co hF hv
  have o : ∀ g : ℝ → ℝ, op a I K g v = SectorRow.vec D e fun i => (g (D.ell i) : ℂ) * x i := fun g => by
    conv_lhs => rw [← hvx]
    rw [← opc_real]; exact opA_vec hF _ _
  have hgw : op a I K gl v = SectorRow.vec D e w := by rw [o, hw]
  have hhw : op a I K (hat k) v = SectorRow.vec D e fun i => (f i : ℂ) * w i := by
    rw [o]
    refine vec_congr fun i _ => ?_
    rw [hf, hw]; dsimp only
    have : (gl (D.ell i) : ℂ) ≠ 0 := by exact_mod_cast (gl_pos (hD0 i)).ne'
    push_cast; field_simp
  have q : ∀ u : ℕ → ℂ, ‖op a K' L' (fun l => √(l * (l + 1))) (SectorRow.vec D e u)‖ ^ 2 = (∑ i ∈ range D.n, star (u i) * ∑ j ∈ range D.n, (tri D i j : ℂ) * u j).re := fun u => by
    rw [← cas_form hKL]
    congr 1
    have e1 : (inner ℂ (SectorRow.vec D e u) (toEuclideanLin (pairCas a K' L') (SectorRow.vec D e u)) : ℂ) = ∑ i ∈ range D.n, star (u i) * co e (toEuclideanLin (pairCas a K' L') (SectorRow.vec D e u)) i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change star (∑ i ∈ range D.n, u i • e i) ⬝ᵥ _ = _
      rw [star_sum, sum_dotProduct]
      exact sum_congr rfl fun i _ => by rw [star_smul, smul_dotProduct]; rfl
    rw [e1]
    refine sum_congr rfl fun i hi => ?_
    congr 1
    refine (hF.trid i (mem_range.1 hi) _).trans (sum_congr rfl fun j hj => ?_)
    congr 1
    exact co_vec hF u (mem_range.1 hj)
  have hE := cut_form (n := D.n) (tri_symm D) (fun u => by rw [← q]; positivity) (f := f) (F := 4 * Real.exp (2 - 2 * k)) (fun i => by rw [hf]; exact div_nonneg (hat_nonneg _ _) (gl_pos (hD0 i)).le)
    (fun i => by
      have h1 : f i ≤ 2 * Real.exp (2 - 2 * k) := by
        rw [hf]; dsimp only
        by_cases h0 : hat k (D.ell i) = 0
        · rw [h0, zero_div]; positivity
        · have h2 := (abs_lt.1 (hat_supp h0)).1
          have h3 : Real.exp (k - 1) ≤ 1 + D.ell i := (Real.le_log_iff_exp_le (by linarith [hD0 i])).1 (by linarith)
          rw [div_le_iff₀ (gl_pos (hD0 i))]
          have h4 : Real.exp (2 - 2 * k) * Real.exp (k - 1) ^ 2 = 1 := by rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_one_iff]; push_cast; ring
          have h5 : Real.exp (k - 1) ^ 2 ≤ 2 * gl (D.ell i) := (pow_le_pow_left₀ (Real.exp_pos _).le h3 2).trans (by unfold gl; nlinarith [sq_nonneg (D.ell i)])
          have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (2 - 2 * (k : ℝ))).le
          linarith [hat_le_one k (D.ell i)]
      have h0 : 0 ≤ f i := by rw [hf]; exact div_nonneg (hat_nonneg _ _) (gl_pos (hD0 i)).le
      nlinarith [pow_le_pow_left₀ h0 h1 2, Real.exp_pos (2 - 2 * (k : ℝ))]) w
  rw [← q, ← q, ← hgw, ← hhw] at hE
  have hrow : ∀ i ∈ range D.n, ∑ j ∈ range D.n, |tri D i j| * (f i - f j) ^ 2 * ‖w i‖ ^ 2 ≤ 1088 * (D.A * D.C) * Real.exp (4 - 2 * k) * (if |Real.log (1 + D.ell i) - k| < 2 then ‖x i‖ ^ 2 else 0) := fun i hi => by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 544 * (D.A * D.C) * Real.exp (4 - 2 * k) * (if |Real.log (1 + D.ell i) - k| < 2 then ‖x i‖ ^ 2 else 0) := ⟨_, rfl⟩
    have hB0 : 0 ≤ B := by rw [hB]; refine mul_nonneg (by positivity) ?_; split_ifs <;> positivity
    have t : ∀ j ∈ range D.n, |tri D i j| * (f i - f j) ^ 2 * ‖w i‖ ^ 2 ≤ (if j = i + 1 then B else 0) + (if j = i - 1 then B else 0) := fun j hj => by
      have p1 : 0 ≤ (if j = i + 1 then B else 0) := by split_ifs <;> [exact hB0; exact le_rfl]
      have p2 : 0 ≤ (if j = i - 1 then B else 0) := by split_ifs <;> [exact hB0; exact le_rfl]
      by_cases hij : i = j
      · subst hij; rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_mul]; exact add_nonneg p1 p2
      obtain ⟨t1, t2⟩ := tri_off D hij (mem_range.1 hi) (mem_range.1 hj)
      have main : (D.ell j = D.ell i + 1 ∨ D.ell i = D.ell j + 1) → |tri D i j| * (f i - f j) ^ 2 * ‖w i‖ ^ 2 ≤ B := fun hl => by
        have s1 := cut_step k (hD0 i) (hD0 j) hl
        have s2 : (f i - f j) ^ 2 * ‖w i‖ ^ 2 = ((hat k (D.ell i) / gl (D.ell i) - hat k (D.ell j) / gl (D.ell j)) * gl (D.ell i)) ^ 2 * ‖x i‖ ^ 2 := by
          have s3 : ‖w i‖ = gl (D.ell i) * ‖x i‖ := by rw [hw]; dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gl_pos (hD0 i)).le]
          rw [s3, mul_pow, mul_pow, hf]; exact (mul_assoc _ _ _).symm
        rw [mul_assoc, s2, hB]
        split_ifs at s1 ⊢ with hc
        · have h3 : Real.exp (k - 2) ≤ 1 + D.ell i := (Real.le_log_iff_exp_le (by linarith [hD0 i])).1 (by linarith [(abs_lt.1 hc).1])
          have h4 : 136 / (1 + D.ell i) ^ 2 ≤ 136 * Real.exp (4 - 2 * k) := by
            rw [div_le_iff₀ (by have := hD0 i; positivity)]
            have h4 : Real.exp (4 - 2 * k) * Real.exp (k - 2) ^ 2 = 1 := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
            have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h3 2) (Real.exp_pos (4 - 2 * (k : ℝ))).le
            linarith
          have h5 := mul_le_mul t1 (mul_le_mul_of_nonneg_right (s1.trans h4) (sq_nonneg ‖x i‖)) (by positivity) (by positivity)
          refine h5.trans (le_of_eq (by ring))
        · have h6 := le_antisymm s1 (sq_nonneg _)
          rw [h6]; simp
      by_cases h1 : i + 1 = j
      · have := main (Or.inl (by rw [← h1]; unfold Dat.ell; push_cast; ring))
        rw [ite_eq_left h1.symm]; linarith
      · by_cases h2 : j + 1 = i
        · have := main (Or.inr (by rw [← h2]; unfold Dat.ell; push_cast; ring))
          rw [ite_eq_left (by omega : j = i - 1)]; linarith
        · rw [t2 h1 h2, abs_zero, zero_mul, zero_mul]; exact add_nonneg p1 p2
    refine (sum_le_sum t).trans ?_
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
    have hBB : 1088 * (D.A * D.C) * Real.exp (4 - 2 * k) * (if |Real.log (1 + D.ell i) - k| < 2 then ‖x i‖ ^ 2 else 0) = B + B := by rw [hB]; ring
    rw [hBB]
    refine add_le_add ?_ ?_ <;> split_ifs <;> first | exact le_rfl | exact hB0
  have hsum := (sum_le_sum hrow).trans (le_of_eq (mul_sum _ _ _).symm)
  have hns := mul_le_mul_of_nonneg_left (near_sum hIK hF hv hδ h k) (by positivity : 0 ≤ 1088 * (D.A * D.C) * Real.exp (4 - 2 * k))
  rw [← hx] at hns
  set u := op a I K (hat k) v with hu
  have h1 : ‖op a K' L' (fun l => 1 + l) u‖ ^ 2 ≤ 2 * ‖op a K' L' (fun l => √(l * (l + 1))) u‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    unfold op
    rw [← form_sq, ← form_sq]
    have e1 : 2 * form a K' L' (fun l => √(l * (l + 1)) * √(l * (l + 1))) u + 2 * ‖u‖ ^ 2 - form a K' L' (fun l => (1 + l) * (1 + l)) u =
        form a K' L' (fun l => (√(l * (l + 1)) * √(l * (l + 1)) + √(l * (l + 1)) * √(l * (l + 1))) + (2 + -((1 + l) * (1 + l)))) u := by
      rw [form_add, form_add, form_add, form_const]
      have : form a K' L' (fun l => -((1 + l) * (1 + l))) u = -form a K' L' (fun l => (1 + l) * (1 + l)) u := by
        have h2 := form_add (a := a) (I := K') (K := L') (fun l => (1 + l) * (1 + l)) (fun l => -((1 + l) * (1 + l))) u
        simp only [add_neg_cancel] at h2
        rw [form_const, zero_mul] at h2; linarith
      rw [this]; ring
    have h2 := form_nonneg hKL (f := fun l => (√(l * (l + 1)) * √(l * (l + 1)) + √(l * (l + 1)) * √(l * (l + 1))) + (2 + -((1 + l) * (1 + l)))) (fun z _ _ _ => by
      have hz : (0 : ℝ) ≤ (z : ℝ) / 2 := by positivity
      rw [Real.mul_self_sqrt (by positivity)]; nlinarith [sq_nonneg ((z : ℝ) / 2)]) u
    linarith
  have h2 : ‖u‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h k) 2
  have h3 : (4 * Real.exp (2 - 2 * k)) ^ 2 = 16 * Real.exp (4 - 4 * k) := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring
  rw [h3] at hE
  linarith

end PairingMeasurements.StateSite

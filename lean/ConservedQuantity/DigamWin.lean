/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.4, part 7: the local equation of a sector for a test vector in a window of the first pair spin, with explicit powers
(`sector_win`).
-/
import PairingMeasurements.StateStartB
import PairingMeasurements.StateColF
import PairingMeasurements.StateBand
import PairingMeasurements.StateResid
import PairingMeasurements.StateCoefB
import ConservedQuantity.DigamLoc

namespace ConservedQuantity.Digam

open Matrix Finset VolumeGap PairingMeasurements PairingMeasurements.Radial PairingMeasurements.Wave PairingMeasurements.State PairingMeasurements.StateSite SectorRow

/-- The window `x ≤ 1 + l ≤ y`. -/
noncomputable def win (x y l : ℝ) : ℝ := if x ≤ 1 + l ∧ 1 + l ≤ y then 1 else 0

lemma win_abs (x y l : ℝ) : |win x y l| ≤ 1 := by unfold win; split_ifs <;> simp

lemma win_supp {x y l : ℝ} (h : win x y l ≠ 0) : x ≤ 1 + l ∧ 1 + l ≤ y := by
  by_contra h0; exact h (by unfold win; rw [ite_eq_right h0])

variable {a : Fin 5 → ℕ} {y : ℕ} {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {e : ℕ → SpinIndex a → ℂ}

/-- The coordinates of a function of the first pair spin. -/
lemma co_op {Y : Op a} (h : Frame a y (pairCas a 1 2) Y D e) (f : ℝ → ℝ) (φ : EuclideanSpace ℂ (SpinIndex a)) {i : ℕ} (hi : i < D.n) :
    co e (op a 1 2 f φ) i = f (D.ell i) * co e φ i := by
  have h1 : op a 1 2 f (eb e i) = (f (D.ell i) : ℂ) • eb e i := by
    refine WithLp.ofLp_injective 2 ?_
    exact pairFun_mulVec_of_spin a 1 2 (D.ell_nonneg i) (h.diag i hi) fun l => (f l : ℂ)
  rw [co_inner, inner_op, h1, inner_smul_left, Complex.conj_ofReal, co_inner]

lemma nr_co {Y : Op a} (h : Frame a y (pairCas a 1 2) Y D e) {φ : EuclideanSpace ℂ (SpinIndex a)} (hφ : φ ∈ invariantSpace a) : nr D (co e φ) ≤ ‖φ‖ := by
  have h1 := norm_co h (pr_mem (y := (y : ℝ)) hφ)
  have h2 : ∑ i ∈ range D.n, ‖co e φ i‖ ^ 2 = ‖pr a y φ‖ ^ 2 := by
    rw [h1]; exact sum_congr rfl fun i hi => by rw [co_pr h _ (mem_range.1 hi)]
  unfold nr
  rw [h2, Real.sqrt_sq (norm_nonneg _)]
  have := op_le_const (a := a) (I := 0) (K := 4) (by decide) zero_le_one (f := fun l => if 2 * l = (y : ℝ) then 1 else 0) (fun l _ => by split_ifs <;> simp) φ
  rwa [one_mul] at this

lemma pr_vec {Y : Op a} (h : Frame a y (pairCas a 1 2) Y D e) {φ : EuclideanSpace ℂ (SpinIndex a)} (hφ : φ ∈ invariantSpace a) : pr a y φ = SectorRow.vec D e (co e φ) := by
  rw [← vec_co h (pr_mem (y := (y : ℝ)) hφ)]
  exact vec_congr fun i hi => co_pr h _ hi

lemma tv_star (v : ℕ → ℂ) (κ : ℕ) : tv D P (fun i => star (v i)) κ = star (tv D P v κ) := by
  unfold tv
  rw [star_sum]
  exact sum_congr rfl fun i _ => by rw [star_mul', Complex.star_def, Complex.conj_ofReal]

/-- The low part of a window in the second basis. -/
lemma low_part (h : Pair a y 1 2 2 3 D D' P P' e) {M A u : ℝ} (hM : M ^ 2 ≤ (a 1 + 1 : ℝ) * (a 3 + 1)) (hA : 1 ≤ A) (hu : 1 ≤ u) (huM : u ^ 4 ≤ M) {x : ℝ} {φ : EuclideanSpace ℂ (SpinIndex a)} (hφ : φ ∈ invariantSpace a)
    (hφ1 : ‖φ‖ ≤ 1) (hw : op a 1 2 (win x (A * M / u ^ 4)) φ = φ) : ∑ κ ∈ range D.n, ‖((if 1 + D.kay κ ≤ u ^ 2 then 1 else 0 : ℝ) : ℂ) * tv D P (co e φ) κ‖ ^ 2 ≤ (4 * A / u ^ 2) ^ 2 := by
  have hu4 : 0 < u ^ 4 := by positivity
  have hM0 : 0 < M := by linarith
  have hy1 : 1 ≤ A * M / u ^ 4 := by rw [one_le_div hu4]; nlinarith
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have e1 : op a 1 2 (win x (A * M / u ^ 4)) (SectorRow.vec D e (co e φ)) = SectorRow.vec D e (co e φ) := by
    rw [← opc_real, opA_vec h.frame]
    refine vec_congr fun i hi => ?_
    conv_rhs => rw [← hw]
    rw [co_op h.frame _ _ hi]
  have e2 := opB_vec h.frame h.pres h.two.sys (fun κ _ => h.kay_nonneg κ) (fun l => ((if 1 + l ≤ u ^ 2 then 1 else 0 : ℝ) : ℂ)) (co e φ)
  rw [opc_real] at e2
  rw [← norm_back h, ← e2, ← e1]
  have e3 : Real.exp (Real.log M) ^ 2 ≤ (a 1 + 1 : ℝ) * (a 3 + 1) := by rw [Real.exp_log hM0]; exact hM
  have e4 := step_low (a := a) (I := 1) (K := 2) (L := 3) (by decide) (by decide) (by decide) (Real.log_nonneg hy1) (Real.log_nonneg hu2) e3 (f := win x (A * M / u ^ 4)) (g := fun l => if 1 + l ≤ u ^ 2 then 1 else 0)
    (win_abs _ _) (fun l => by split_ifs <;> simp) (fun l _ hl => by rw [Real.exp_log (by linarith)]; exact (win_supp hl).2)
    (fun l _ hl => by
      rw [Real.exp_log (by linarith)]
      by_contra h0; exact hl (ite_eq_right h0)) (SectorRow.vec D e (co e φ))
  refine pow_le_pow_left₀ (norm_nonneg _) (e4.trans ?_) 2
  rw [Real.exp_sub, Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by linarith), Real.exp_log hM0, ← pr_vec h.frame hφ]
  refine (mul_le_of_le_one_right (by positivity) ((norm_pr _ _ _).trans hφ1)).trans (le_of_eq ?_)
  field_simp

/-- The error in the window. -/
lemma err_win {K x y' : ℝ} (hK : 0 ≤ K) (hx : 0 < x) (hy : 0 ≤ y') {g : ℕ → ℂ} {ρ : ℕ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (hg : ∀ i < D.n, ‖g i‖ ≤ K * er D.n i + ρ i) :
    nr D (fun i => if x < 1 + (i : ℝ) ∧ 1 + (i : ℝ) < y' then g i else 0) ≤ K * √((2 / x + 2 * (y' / D.n)) * (2 + Real.log D.n)) + √(∑ i ∈ range D.n, ρ i ^ 2) := by
  have hn : (0 : ℝ) < D.n := by exact_mod_cast D.hn
  have h1 : nr D (fun i => if x < 1 + (i : ℝ) ∧ 1 + (i : ℝ) < y' then g i else 0) ≤
      nr D (fun i => (K : ℂ) * ((√(2 / x + 2 * (y' / D.n)) * √(1 / (1 + (i : ℝ))) : ℝ) : ℂ) + (ρ i : ℂ)) := nr_mono fun i hi => by
    have hp : (0 : ℝ) < 1 + i := by positivity
    have e0 : (K : ℂ) * ((√(2 / x + 2 * (y' / D.n)) * √(1 / (1 + (i : ℝ))) : ℝ) : ℂ) + (ρ i : ℂ) = ((K * (√(2 / x + 2 * (y' / D.n)) * √(1 / (1 + (i : ℝ)))) + ρ i : ℝ) : ℂ) := by push_cast; ring
    rw [e0, Complex.norm_real, Real.norm_of_nonneg (by have := hρ i; positivity)]
    split_ifs with hw
    · refine (hg i hi).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hK) _)
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      have a1 : er D.n i ^ 2 ≤ 2 * (1 / (1 + (i : ℝ))) ^ 2 + 2 * (1 / D.n) := by
        have : (1 / √(D.n : ℝ)) ^ 2 = 1 / D.n := by rw [div_pow, one_pow, Real.sq_sqrt hn.le]
        unfold er; rw [← this]; nlinarith [sq_nonneg (1 / (1 + (i : ℝ)) - 1 / √(D.n : ℝ))]
      have a2 : (1 / (1 + (i : ℝ))) ^ 2 ≤ 1 / x * (1 / (1 + i)) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hx hw.1.le) (by positivity)
      have a3 : 1 / (D.n : ℝ) ≤ y' / D.n * (1 / (1 + i)) := by
        rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hn (by positivity)]; nlinarith [hw.2]
      calc _ ≤ 2 * (1 / x * (1 / (1 + (i : ℝ)))) + 2 * (y' / D.n * (1 / (1 + i))) := by linarith
        _ = _ := by ring
    · rw [norm_zero]; have := hρ i; positivity
  refine h1.trans ((nr_add _ _).trans (add_le_add ?_ (le_of_eq ?_)))
  · rw [nr_smul, Complex.norm_real, Real.norm_of_nonneg hK]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hK
    have e1 : ∀ i ∈ range D.n, ‖((√(2 / x + 2 * (y' / D.n)) * √(1 / (1 + (i : ℝ))) : ℝ) : ℂ)‖ ^ 2 = (2 / x + 2 * (y' / D.n)) * (1 / (1 + (i : ℝ))) := fun i _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [sum_congr rfl e1, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (harm _ D.hn) (by positivity)
  · unfold nr; congr 1
    exact sum_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

end ConservedQuantity.Digam

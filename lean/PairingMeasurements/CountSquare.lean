/-
The two moving cuts for the logarithms of the spins of two overlapping pairs, and the uniform lower bound of `log (1 + l₂₃) + log (1 + l₃₄) - log M`.
-/
import PairingMeasurements.SectorForm
import HalfStrip.OperatorScale
import ThreePairings.Defs

namespace PairingMeasurements.Square

open Matrix Finset VolumeGap ConservedQuantity ThreePairings PairingMeasurements.Form

variable {n : ℕ} {a : Fin n → ℕ} {I K J : Fin n}

/-- The doubled spins of a band. -/
noncomputable def bandSet (s t i : ℕ) : Finset ℕ := (range (s + t + 1)).filter fun x : ℕ => band ((x : ℝ) / 2) = i

open Classical in
lemma bandProj_eq (hIK : I ≠ K) (i : ℕ) : bandProj a I K i = pairProj a I K (bandSet (a I) (a K) i) := by
  unfold bandProj pairProj fn
  refine matFun_congr (pairCas_isHermitian a I K) (f := fun c => (((if band (spinOf c) = i then 1 else 0 : ℝ)) : ℂ))
    (g := fun c => if spinOf c ∈ (fun x : ℕ => (x : ℝ) / 2) '' (bandSet (a I) (a K) i : Set ℕ) then 1 else 0) fun j => ?_
  obtain ⟨x, h1, h2, h3, -, h4⟩ := spin_eigenvalue a hIK j
  rw [h4]
  have h5 : (x : ℝ) / 2 ∈ (fun x : ℕ => (x : ℝ) / 2) '' (bandSet (a I) (a K) i : Set ℕ) ↔ band ((x : ℝ) / 2) = i := by
    constructor
    · rintro ⟨y, hy, h⟩
      simp only [bandSet, coe_filter] at hy
      have h' : (y : ℝ) / 2 = x / 2 := h
      rw [← h']; exact hy.2
    · intro h
      refine ⟨x, ?_, rfl⟩
      simp only [bandSet, coe_filter]
      exact ⟨mem_range.2 (by omega), h⟩
  by_cases h : band ((x : ℝ) / 2) = i
  · rw [ite_eq_left h, ite_eq_left (h5.2 h)]; simp
  · rw [ite_eq_right h, ite_eq_right fun h' => h (h5.1 h')]; simp

lemma rank_le (s t i : ℕ) : (pairRank s t (bandSet s t i) : ℝ) ≤ (2 * Real.exp (i + 1)) ^ 2 := by
  have h1 : ∀ x ∈ bandSet s t i, (x : ℝ) + 2 < 2 * Real.exp (i + 1) := fun x hx => by
    simp only [bandSet, mem_filter] at hx
    have h0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have h2 := Nat.lt_floor_add_one (Real.log (1 + (x : ℝ) / 2))
    rw [show ⌊Real.log (1 + (x : ℝ) / 2)⌋₊ = i from hx.2, Real.log_lt_iff_lt_exp (by linarith)] at h2
    linarith
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊2 * Real.exp (i + 1)⌋₊ := ⟨_, rfl⟩
  have hm' : (m : ℝ) ≤ 2 * Real.exp (i + 1) := hm ▸ Nat.floor_le (by positivity)
  have h2 : pairRank s t (bandSet s t i) ≤ ∑ x ∈ range m, (x + 1) := by
    unfold pairRank
    refine (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_le_sum_of_subset fun x hx => ?_)
    have h3 := h1 x hx
    have h4 : x + 2 ≤ m := by rw [hm]; exact Nat.le_floor (by push_cast; linarith)
    exact mem_range.2 (by omega)
  have h3 : ∑ x ∈ range m, (x + 1) ≤ m * m := by
    calc _ ≤ ∑ _x ∈ range m, m := sum_le_sum fun x hx => mem_range.1 hx
      _ = m * m := by simp
  calc (pairRank s t (bandSet s t i) : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast h2.trans h3
    _ ≤ _ := by rw [sq]; exact mul_self_le_mul_self m.cast_nonneg hm'

/-- Two bands are almost orthogonal. -/
lemma band_overlap (hIK : I ≠ K) (hKJ : K ≠ J) (hIJ : I ≠ J) {P : ℝ} (hP : 0 < P) (h1 : P ≤ a I + 1) (h2 : P ≤ a J + 1) (v : EuclideanSpace ℂ (SpinIndex a)) (i j : ℕ) :
    ‖inner ℂ (part a I K v i) (part a K J v j)‖ ≤ 4 * Real.exp (i + j + 2) / P * (‖part a I K v i‖ * ‖part a K J v j‖) := by
  have h3 := overlap_le a hIK hKJ hIJ (bandSet (a I) (a K) i) (bandSet (a K) (a J) j)
  rw [← bandProj_eq hIK, ← bandProj_eq hKJ] at h3
  have h4 : √((pairRank (a I) (a K) (bandSet (a I) (a K) i) : ℝ) * pairRank (a K) (a J) (bandSet (a K) (a J) j) / ((a I + 1) * (a J + 1))) ≤ 4 * Real.exp (i + j + 2) / P := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h5 : (4 * Real.exp (i + j + 2) / P) ^ 2 = (2 * Real.exp (i + 1)) ^ 2 * (2 * Real.exp (j + 1)) ^ 2 / (P * P) := by
      have : (i : ℝ) + j + 2 = (i + 1) + (j + 1) := by ring
      rw [this, Real.exp_add]; ring
    rw [h5]
    gcongr
    · exact rank_le _ _ _
    · exact rank_le _ _ _
  have e1 : ∀ (I K : Fin n) (i : ℕ), part a I K v i = toEuclideanLin (bandProj a I K i) (part a I K v i) := fun I K i => by
    unfold part; rw [← act_mul, bandProj_mul, ite_eq_left rfl]
  have e2 : inner ℂ (part a K J v j) (part a I K v i) = inner ℂ (part a K J v j) (toEuclideanLin (bandProj a K J j * bandProj a I K i) (part a I K v i)) := by
    rw [act_mul, inner_act, bandProj_conj, ← e1, ← e1]
  rw [norm_inner_symm, e2]
  refine (norm_inner_le_norm _ _).trans ?_
  have h6 : ‖toEuclideanLin (bandProj a K J j * bandProj a I K i) (part a I K v i)‖ ≤ 4 * Real.exp (i + j + 2) / P * ‖part a I K v i‖ :=
    ((toEuclideanCLM (n := SpinIndex a) (𝕜 := ℂ) (bandProj a K J j * bandProj a I K i)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h3.trans h4) (norm_nonneg _))
  calc _ ≤ ‖part a K J v j‖ * (4 * Real.exp (i + j + 2) / P * ‖part a I K v i‖) := mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
    _ = _ := by ring

/-- **The square formula**, as an upper bound, for three edges with the outer dimensions at least `M / c`. -/
theorem square (hIK : I ≠ K) (hKJ : K ≠ J) (hIJ : I ≠ J) {M c : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (h1 : M ≤ c * (a I + 1)) (h2 : M ≤ c * (a J + 1))
    (v : EuclideanSpace ℂ (SpinIndex a)) (R : ℕ) (hR : a I + a K + a J + 1 ≤ R) (hN : ⌊Real.log M⌋₊ ≤ R) :
    ∑ k ∈ range R, ‖Cuts.defect v (part a I K v) (part a K J v) ⌊Real.log M⌋₊ k‖ ^ 2 ≤
      form a I K (fun l => Real.log (1 + l)) v + form a K J (fun l => Real.log (1 + l)) v - Real.log M * ‖v‖ ^ 2 + (3 + 8 * c * Real.exp 2) * ‖v‖ ^ 2 := by
  set N := ⌊Real.log M⌋₊ with hNdef
  have hL : 0 ≤ Real.log M := Real.log_nonneg hM
  have hN1 : (N : ℝ) ≤ Real.log M := Nat.floor_le hL
  have hN2 : Real.log M < N + 1 := Nat.lt_floor_add_one _
  have p1 := pieces hIK v (X := a I + a K + a J) (by omega)
  have p2 := pieces hKJ v (X := a I + a K + a J) (by omega)
  have hcut := Cuts.cuts p1 p2 (C := 4 * c * Real.exp 2) (by positivity) N (fun i j hij => ?_) R hR hN
  · refine hcut.trans ?_
    have s1 := sum_part_le hIK v (a I + a K + a J + 1)
    have s2 := sum_part_le hKJ v (a I + a K + a J + 1)
    simp_rw [add_mul, one_mul]
    rw [sum_add_distrib, sum_add_distrib, ← p1.norm_eq, ← p2.norm_eq]
    nlinarith [sq_nonneg ‖v‖, mul_le_mul_of_nonneg_right hN2.le (sq_nonneg ‖v‖)]
  · refine (band_overlap hIK hKJ hIJ (P := M / c) (by positivity) ((div_le_iff₀' hc).2 h1) ((div_le_iff₀' hc).2 h2) v i j).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h3 : Real.exp (i + j) / M ≤ (1 / 2) ^ (N - (i + j)) := by
      have e1 : Real.exp (i + j) / M = Real.exp (i + j - Real.log M) := by rw [Real.exp_sub, Real.exp_log (by linarith)]
      have e2 : Real.exp (i + j - Real.log M) ≤ Real.exp (-((N - (i + j) : ℕ) : ℝ)) := by
        refine Real.exp_le_exp.2 ?_
        rw [Nat.cast_sub hij.le]; push_cast; linarith
      rw [e1]
      refine e2.trans ?_
      rw [Real.exp_neg, ← mul_one ((N - (i + j) : ℕ) : ℝ), Real.exp_nat_mul, one_div, inv_pow]
      refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) ?_ _)
      have := Real.add_one_le_exp (1 : ℝ); linarith
    calc 4 * Real.exp (i + j + 2) / (M / c) = 4 * c * Real.exp 2 * (Real.exp (i + j) / M) := by rw [Real.exp_add]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The lower bound. -/
theorem lower (hIK : I ≠ K) (hKJ : K ≠ J) (hIJ : I ≠ J) {M c : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (h1 : M ≤ c * (a I + 1)) (h2 : M ≤ c * (a J + 1))
    (v : EuclideanSpace ℂ (SpinIndex a)) :
    -(3 + 8 * c * Real.exp 2) * ‖v‖ ^ 2 ≤ form a I K (fun l => Real.log (1 + l)) v + form a K J (fun l => Real.log (1 + l)) v - Real.log M * ‖v‖ ^ 2 := by
  have h := square hIK hKJ hIJ hM hc h1 h2 v (max (a I + a K + a J + 1) ⌊Real.log M⌋₊) (le_max_left _ _) (le_max_right _ _)
  have h0 := (sum_nonneg fun k _ => by positivity : 0 ≤ ∑ k ∈ range (max (a I + a K + a J + 1) ⌊Real.log M⌋₊), ‖Cuts.defect v (part a I K v) (part a K J v) ⌊Real.log M⌋₊ k‖ ^ 2)
  linarith

/-! ### The five spins -/

lemma bigM_bounds (d : Fin 4 → ℕ) (b : ℕ) (k : Fin 4) : 1 ≤ bigM d b ∧ bigM d b ≤ (1 + d 0 + d 1 + d 2 + d 3 : ℝ) * ((b + d k : ℕ) + 1) := by
  have h := HalfStrip.Op.secondSmallest_mem (b + d 0) (b + d 1) (b + d 2) (b + d 3)
  have h0 : ∀ i, (0 : ℝ) ≤ d i := fun i => (d i).cast_nonneg
  have hb : (0 : ℝ) ≤ b := b.cast_nonneg
  have h1 : (HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) : ℝ) ≤ b + (d 0 + d 1 + d 2 + d 3) := by
    exact_mod_cast (show HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) ≤ b + (d 0 + d 1 + d 2 + d 3) by omega)
  unfold bigM
  refine ⟨by linarith [(HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3)).cast_nonneg (α := ℝ)], ?_⟩
  push_cast
  nlinarith [h0 0, h0 1, h0 2, h0 3, h0 k, mul_nonneg hb (add_nonneg (add_nonneg (add_nonneg (h0 0) (h0 1)) (h0 2)) (h0 3)),
    mul_nonneg (h0 k) (add_nonneg (add_nonneg (add_nonneg (h0 0) (h0 1)) (h0 2)) (h0 3))]

/-- **The operator `D` is bounded below, uniformly in the spins**, on the whole space. -/
theorem lower_spins (S : ℕ) (d : Fin 4 → ℕ) : ∃ C : ℝ, ∀ (b : ℕ) (v : EuclideanSpace ℂ (SpinIndex (spins S d b))),
    -C * ‖v‖ ^ 2 ≤ form (spins S d b) 1 2 (fun l => Real.log (1 + l)) v + form (spins S d b) 2 3 (fun l => Real.log (1 + l)) v - Real.log (bigM d b) * ‖v‖ ^ 2 := by
  have h0 : ∀ i, (0 : ℝ) ≤ d i := fun i => (d i).cast_nonneg
  refine ⟨_, fun b v => lower (by decide) (by decide) (by decide) (bigM_bounds d b 0).1 (c := 1 + d 0 + d 1 + d 2 + d 3) ?_ ?_ ?_ v⟩
  · linarith [h0 0, h0 1, h0 2, h0 3]
  · exact (bigM_bounds d b 0).2
  · exact (bigM_bounds d b 2).2

/-- The form of `D`. -/
lemma lower_eq (a : Fin 5 → ℕ) (L : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) :
    form a 1 2 (fun l => Real.log (1 + l)) v + form a 2 3 (fun l => Real.log (1 + l)) v - L * ‖v‖ ^ 2 =
      (inner ℂ v (toEuclideanLin (pairFun a 1 2 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) + pairFun a 2 3 (fun l => ((Real.log (1 + l) - L : ℝ) : ℂ))) v)).re := by
  have h : pairFun a 2 3 (fun l => ((Real.log (1 + l) - L : ℝ) : ℂ)) = fn a 2 3 fun l => Real.log (1 + l) + -L := by
    unfold fn; congr 1
  rw [h, act_add, inner_add_right, Complex.add_re]
  change _ = form a 1 2 (fun l => Real.log (1 + l)) v + form a 2 3 (fun l => Real.log (1 + l) + -L) v
  rw [form_add, form_const]; ring

end PairingMeasurements.Square

/-
Quadratic forms of functions of a pair spin, and the bands of its logarithm.
-/
import ConservedQuantity.PairSpec
import PairingMeasurements.CountCuts
import ThreePairings.Overlap

namespace PairingMeasurements.Form

open Matrix Finset VolumeGap ConservedQuantity ThreePairings

section Op

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma act_mul (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : toEuclideanLin (A * B) v = toEuclideanLin A (toEuclideanLin B v) := by
  apply (WithLp.linearEquiv 2 ℂ (ι → ℂ)).injective
  simp [toLpLin_apply, mulVec_mulVec]

lemma act_add (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : toEuclideanLin (A + B) v = toEuclideanLin A v + toEuclideanLin B v := by
  rw [map_add]; rfl

lemma act_one (v : EuclideanSpace ℂ ι) : toEuclideanLin (1 : Matrix ι ι ℂ) v = v := by
  apply (WithLp.linearEquiv 2 ℂ (ι → ℂ)).injective
  simp

lemma inner_act (A : Matrix ι ι ℂ) (v w : EuclideanSpace ℂ ι) : inner ℂ v (toEuclideanLin A w) = inner ℂ (toEuclideanLin Aᴴ v) w := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

end Op

variable {n : ℕ} (a : Fin n → ℕ) (I K : Fin n)

/-- `f(l)` for a real function `f` of the pair spin. -/
noncomputable def fn (f : ℝ → ℝ) : Op a := pairFun a I K fun l => (f l : ℂ)

lemma fn_conj (f : ℝ → ℝ) : (fn a I K f)ᴴ = fn a I K f := by
  rw [fn, pairFun_conjTranspose]; simp

lemma fn_mul (f g : ℝ → ℝ) : fn a I K f * fn a I K g = fn a I K fun l => f l * g l := by
  rw [fn, fn, pairFun_mul]; simp [fn]

lemma fn_add (f g : ℝ → ℝ) : fn a I K f + fn a I K g = fn a I K fun l => f l + g l := by
  rw [fn, fn, pairFun_add]; simp [fn]

lemma fn_const (c : ℝ) : fn a I K (fun _ => c) = (c : ℂ) • 1 := pairFun_const _ _ _ _

variable {a I K}

/-- Only the values at the possible spins count. -/
lemma fn_congr (hIK : I ≠ K) {f g : ℝ → ℝ} (h : ∀ x : ℕ, |(a I : ℤ) - a K| ≤ x → x ≤ a I + a K → (x + a I + a K) % 2 = 0 → f (x / 2) = g (x / 2)) :
    fn a I K f = fn a I K g := by
  refine matFun_congr (pairCas_isHermitian a I K) (f := fun c => (f (spinOf c) : ℂ)) (g := fun c => (g (spinOf c) : ℂ)) fun i => ?_
  obtain ⟨x, h1, h2, h3, -, h4⟩ := spin_eigenvalue a hIK i
  rw [h4]
  exact congrArg _ (h x h1 h2 h3)

variable (a I K) in
/-- The quadratic form. -/
noncomputable def form (f : ℝ → ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : ℝ := (inner ℂ v (toEuclideanLin (fn a I K f) v)).re

lemma form_add (f g : ℝ → ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : form a I K (fun l => f l + g l) v = form a I K f v + form a I K g v := by
  unfold form; rw [← fn_add, act_add, inner_add_right, Complex.add_re]

lemma form_const (c : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : form a I K (fun _ => c) v = c * ‖v‖ ^ 2 := by
  unfold form
  rw [fn_const, map_smul, LinearMap.smul_apply, act_one, inner_smul_right, inner_self_eq_norm_sq_to_K]
  norm_cast
  rw [Complex.re_ofReal_mul]
  exact congrArg _ (Complex.ofReal_re _)

lemma form_sq (f : ℝ → ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : form a I K (fun l => f l * f l) v = ‖toEuclideanLin (fn a I K f) v‖ ^ 2 := by
  unfold form
  rw [← fn_mul, act_mul, inner_act, fn_conj, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma form_nonneg (hIK : I ≠ K) {f : ℝ → ℝ} (h : ∀ x : ℕ, |(a I : ℤ) - a K| ≤ x → x ≤ a I + a K → (x + a I + a K) % 2 = 0 → 0 ≤ f (x / 2))
    (v : EuclideanSpace ℂ (SpinIndex a)) : 0 ≤ form a I K f v := by
  have : form a I K f v = form a I K (fun l => √(f l) * √(f l)) v := by
    unfold form
    rw [fn_congr hIK (f := f) (g := fun l => √(f l) * √(f l)) fun x h1 h2 h3 => (Real.mul_self_sqrt (h x h1 h2 h3)).symm]
  rw [this, form_sq]; positivity

lemma form_mono (hIK : I ≠ K) {f g : ℝ → ℝ} (h : ∀ x : ℕ, |(a I : ℤ) - a K| ≤ x → x ≤ a I + a K → (x + a I + a K) % 2 = 0 → f (x / 2) ≤ g (x / 2))
    (v : EuclideanSpace ℂ (SpinIndex a)) : form a I K f v ≤ form a I K g v := by
  have h1 := form_nonneg hIK (f := fun l => g l + -f l) (fun x h1 h2 h3 => by linarith [h x h1 h2 h3]) v
  have h2 := form_add (a := a) (I := I) (K := K) (fun l => g l + -f l) f v
  have h3 : (fun l => (g l + -f l) + f l) = g := by funext l; ring
  rw [h3] at h2
  linarith

/-! ### The bands `i ≤ log (1 + l) < i + 1` -/

/-- The number of the band. -/
noncomputable def band (l : ℝ) : ℕ := ⌊Real.log (1 + l)⌋₊

variable (a I K) in
/-- The projection onto a band. -/
noncomputable def bandProj (i : ℕ) : Op a := fn a I K fun l => if band l = i then 1 else 0

variable (a I K) in
/-- The part of a vector in a band. -/
noncomputable def part (v : EuclideanSpace ℂ (SpinIndex a)) (i : ℕ) : EuclideanSpace ℂ (SpinIndex a) := toEuclideanLin (bandProj a I K i) v

lemma bandProj_mul (i j : ℕ) : bandProj a I K i * bandProj a I K j = if i = j then bandProj a I K i else 0 := by
  unfold bandProj
  rw [fn_mul]
  split_ifs with h
  · subst h; congr 1; funext l; split_ifs <;> simp
  · have : (fun l => (if band l = i then (1 : ℝ) else 0) * if band l = j then 1 else 0) = fun _ => 0 := by
      funext l; split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) h
      all_goals simp
    rw [this, fn_const]; simp

lemma bandProj_conj (i : ℕ) : (bandProj a I K i)ᴴ = bandProj a I K i := fn_conj _ _ _ _

lemma band_lt {l : ℝ} {X : ℕ} (hl : 0 ≤ l) (hX : l ≤ X) : band l < X + 1 := by
  unfold band
  rw [Nat.floor_lt (Real.log_nonneg (by linarith))]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + l by linarith)
  push_cast; linarith

lemma pieces (hIK : I ≠ K) (v : EuclideanSpace ℂ (SpinIndex a)) {X : ℕ} (hX : a I + a K ≤ X) : Cuts.Pieces v (X + 1) (part a I K v) where
  orth i j hij := by
    unfold part
    rw [inner_act, bandProj_conj, ← act_mul, bandProj_mul, ite_eq_right (Ne.symm hij)]; simp
  total := by
    unfold part
    rw [← LinearMap.sum_apply, ← map_sum]
    have h : ∑ i ∈ range (X + 1), bandProj a I K i = 1 := by
      have h1 : ∀ m : ℕ, ∑ i ∈ range m, bandProj a I K i = fn a I K fun l => if band l < m then 1 else 0 := fun m => by
        induction m with
        | zero => simp [fn_const]
        | succ m ih =>
          rw [sum_range_succ, ih, bandProj, fn_add]
          congr 1; funext l
          by_cases h1 : band l < m
          · simp [h1, h1.ne, Nat.lt_succ_of_lt h1]
          · by_cases h2 : band l = m
            · simp [h2]
            · simp [h1, h2, show ¬band l < m + 1 by omega]
      rw [h1, fn_congr hIK (g := fun _ => 1), fn_const]
      · simp
      · intro x _ h2 _
        refine ite_eq_left (band_lt (by positivity) ?_)
        have : (x : ℝ) ≤ X := by exact_mod_cast h2.trans hX
        have h0 : (0 : ℝ) ≤ x := x.cast_nonneg
        linarith
    rw [h, act_one]
  zero i hi := by
    unfold part
    have : bandProj a I K i = 0 := by
      rw [bandProj, fn_congr hIK (g := fun _ => 0), fn_const]
      · simp
      · intro x _ h2 _
        refine ite_eq_right fun h => ?_
        have h3 : (x : ℝ) ≤ X := by exact_mod_cast h2.trans hX
        have h0 : (0 : ℝ) ≤ x := x.cast_nonneg
        have := band_lt (l := (x : ℝ) / 2) (X := X) (by positivity) (by linarith)
        omega
    rw [this]; simp

/-- The bands and the logarithm. -/
lemma sum_part_le (hIK : I ≠ K) (v : EuclideanSpace ℂ (SpinIndex a)) (m : ℕ) :
    ∑ i ∈ range m, (i : ℝ) * ‖part a I K v i‖ ^ 2 ≤ form a I K (fun l => Real.log (1 + l)) v := by
  have h1 : ∀ i, ‖part a I K v i‖ ^ 2 = form a I K (fun l => if band l = i then 1 else 0) v := fun i => by
    rw [part, bandProj, ← form_sq]; congr 1; funext l; split_ifs <;> simp
  have h2 : ∑ i ∈ range m, (i : ℝ) * ‖part a I K v i‖ ^ 2 = form a I K (fun l => if band l < m then (band l : ℝ) else 0) v := by
    induction m with
    | zero => simp [form_const]
    | succ m ih =>
      have h3 : ∀ c : ℝ, c * form a I K (fun l => if band l = m then 1 else 0) v = form a I K (fun l => if band l = m then c else 0) v := fun c => by
        have : fn a I K (fun l => if band l = m then c else 0) = (c : ℂ) • fn a I K (fun l => if band l = m then 1 else 0) := by
          rw [← one_mul (fn a I K fun l => if band l = m then 1 else 0), ← smul_mul_assoc, ← fn_const a I K, fn_mul]
          congr 1; funext l; split_ifs <;> simp
        unfold form
        rw [this, map_smul, LinearMap.smul_apply, inner_smul_right, Complex.re_ofReal_mul]
      rw [sum_range_succ, ih, h1, h3, ← form_add]
      congr 1; funext l
      by_cases h1 : band l < m
      · simp [h1, h1.ne, Nat.lt_succ_of_lt h1]
      · by_cases h2 : band l = m
        · simp [h2]
        · simp [h1, h2, show ¬band l < m + 1 by omega]
  rw [h2]
  refine form_mono hIK (fun x _ _ _ => ?_) v
  have h0 : 0 ≤ Real.log (1 + (x : ℝ) / 2) := Real.log_nonneg (by have : (0 : ℝ) ≤ x := x.cast_nonneg; linarith)
  split_ifs
  · exact Nat.floor_le h0
  · exact h0

end PairingMeasurements.Form

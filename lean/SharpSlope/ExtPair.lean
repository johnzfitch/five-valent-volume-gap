/-
Section 3.1: one quadratic factor. The monic identities, the norm formula, and the pair (3.1) of
relations between the orthonormal polynomials before and after the multiplication by `s² - x²`.
-/
import SharpSlope.ExtVertical

namespace SharpSlope

open Finset Polynomial ThreeSpin

section
variable {N : Finset ℤ} {W W' : ℤ → ℚ}

/-- The change of the weight by `s² - x²`, with `s` to the right of the nodes. -/
structure QuadStep (N : Finset ℤ) (W W' : ℤ → ℚ) (s : ℚ) : Prop where
  old : EvenW N W
  new : EvenW N W'
  spos : 0 < s
  lt : ∀ y ∈ N, (y : ℚ) < s
  mul : ∀ y ∈ N, W' y = (s ^ 2 - (y : ℚ) ^ 2) * W y

namespace QuadStep
variable {s : ℚ}

theorem M_pos (h : QuadStep N W W' s) (j : ℕ) : 0 < (opPoly N W j).eval s :=
  h.old.eval_pos' h.spos h.lt j

theorem rat_pos (h : QuadStep N W W' s) (j : ℕ) : 0 < rat N W s j := div_pos (h.M_pos _) (h.M_pos _)

theorem rat_le (h : QuadStep N W W' s) (j : ℕ) : rat N W s j ≤ s :=
  (div_le_iff₀ (h.M_pos j)).2 (h.old.eval_le j (h.M_pos _).le)

/-- `u_{j+1} = R_j (s - R_{j+1})`. -/
theorem link (h : QuadStep N W W' s) (j : ℕ) :
    normOP N W (j + 1) / normOP N W j = rat N W s j * (s - rat N W s (j + 1)) := by
  rw [rat_succ (h.M_pos _).ne']
  have := (h.rat_pos j).ne'
  field_simp; ring

theorem diff_pos (h : QuadStep N W W' s) {y : ℤ} (hy : y ∈ N) : 0 < s ^ 2 - (y : ℚ) ^ 2 := by
  have h1 := h.lt y hy
  have h2 := h.lt (-y) (h.old.neg_mem y hy)
  push_cast at h2; nlinarith

/-- `(x² - s²) M̃_j = M_{j+2} - R_j R_{j+1} M_j`. -/
theorem poly (h : QuadStep N W W' s) {j : ℕ} (hj : j ≤ N.card) :
    (X + C s) * (X - C s) * opPoly N W' j =
      opPoly N W (j + 2) - C (rat N W s j * rat N W s (j + 1)) * opPoly N W j := by
  have e : (opPoly N W (j + 2)).eval s =
      rat N W s j * rat N W s (j + 1) * (opPoly N W j).eval s := by
    unfold rat
    have a := (h.M_pos j).ne'
    have b := (h.M_pos (j + 1)).ne'
    field_simp
  obtain ⟨q, hq, hop, -⟩ := h.old.quadratic j (d := s) (e := s) (κ := 0)
    (b := -(rat N W s j * rat N W s (j + 1))) (by linarith [h.spos])
    (by rw [e]; ring) (by rw [e]; ring)
  have : opPoly N W' j = q := (h.new.isOP j).unique h.new.pos hj
    (hop.congr (c := 1) fun r => by
      rw [one_mul]; exact ip_congr (fun y hy => by rw [h.mul y hy]; ring) _ _)
  rw [this, hq]; simp; ring

theorem eval (h : QuadStep N W W' s) {j : ℕ} (hj : j ≤ N.card) (x : ℚ) :
    (s ^ 2 - x ^ 2) * (opPoly N W' j).eval x =
      s * rat N W s j * (opPoly N W j).eval x - x * (opPoly N W (j + 1)).eval x := by
  have h1 := congrArg (Polynomial.eval x) (h.poly hj)
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, EvenW.eval_succ, h.link] at h1
  linear_combination -h1

/-- `h̃_j = R_j R_{j+1} h_j`. -/
theorem norm (h : QuadStep N W W' s) {j : ℕ} (hj : j ≤ N.card) :
    normOP N W' j = rat N W s j * rat N W s (j + 1) * normOP N W j := by
  have hop := h.new.isOP j
  have e : ip N W' (opPoly N W' j) (opPoly N W' j) =
      -ip N W ((X + C s) * (X - C s) * opPoly N W' j) (opPoly N W' j) := by
    unfold ip; rw [← sum_neg_distrib]
    exact sum_congr rfl fun y hy => by
      simp only [h.mul y hy, eval_mul, eval_add, eval_sub, eval_X, eval_C]; ring
  rw [normOP_eq_ip, e, h.poly hj, ip_comm, ip_sub, ip_C, ip_comm _ (opPoly N W j),
    (h.old.isOP j).ip_monic hop.monic hop.deg, ip_comm _ (opPoly N W (j + 2)),
    (h.old.isOP (j + 2)).orth _ (by rw [opPoly_degree]; exact_mod_cast (by omega : j < j + 2)),
    ← normOP_eq_ip]
  ring

theorem monic_one (h : QuadStep N W W' s) {j : ℕ} (hj : j < N.card) {y : ℤ} (hy : y ∈ N) :
    s * (opPoly N W' (j + 1)).eval (y : ℚ) -
      y * (s - rat N W s (j + 1)) * (opPoly N W' j).eval (y : ℚ) =
        rat N W s (j + 1) * (opPoly N W (j + 1)).eval (y : ℚ) := by
  have e1 := h.eval (j := j + 1) hj y
  have e0 := h.eval (j := j) hj.le y
  rw [EvenW.eval_succ, h.link] at e1
  refine mul_left_cancel₀ (h.diff_pos hy).ne' ?_
  linear_combination s * e1 - y * (s - rat N W s (j + 1)) * e0

theorem monic_two (h : QuadStep N W W' s) {j : ℕ} (hj : j < N.card) {y : ℤ} (hy : y ∈ N) :
    y * (opPoly N W' (j + 1)).eval (y : ℚ) -
      s * (s - rat N W s (j + 1)) * (opPoly N W' j).eval (y : ℚ) =
        (opPoly N W (j + 2)).eval (y : ℚ) := by
  have e1 := h.eval (j := j + 1) hj y
  have e0 := h.eval (j := j) hj.le y
  have e2 := EvenW.eval_succ N W j y
  rw [h.link] at e2
  refine mul_left_cancel₀ (h.diff_pos hy).ne' ?_
  linear_combination y * e1 - s * (s - rat N W s (j + 1)) * e0 - s ^ 2 * e2

end QuadStep

/-- The orthonormal polynomials on the nodes. -/
noncomputable def onP (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) (y : ℤ) : ℝ :=
  ((monicOP N W i y : ℚ) : ℝ) / √((normOP N W i : ℚ) : ℝ)

/-- The orthonormal polynomials with the index moved by one, `0` at the index `0`. -/
noncomputable def onS (N : Finset ℤ) (W : ℤ → ℚ) : ℕ → ℤ → ℝ
  | 0, _ => 0
  | i + 1, y => onP N W i y

theorem root_one {s a a' h M Mt : ℝ} (hs : 0 < s) (ha : 0 < a) (ha' : 0 < a') (hh : 0 < h) :
    √a' * (Mt / √(s * a * (s * a') * h)) = Mt / (s * √(a * h)) ∧
    √a * (M / √h) / s = a * M / (s * √(a * h)) ∧ True := by
  have e1 : √(s * a * (s * a') * h) = s * √(a * h) * √a' := by
    rw [show s * a * (s * a') * h = s ^ 2 * (a * h) * a' by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have r1 : 0 < √a' := Real.sqrt_pos.2 ha'
  have r2 : 0 < √(a * h) := Real.sqrt_pos.2 (by positivity)
  have r3 : 0 < √h := Real.sqrt_pos.2 hh
  have r4 : 0 < √a := Real.sqrt_pos.2 ha
  refine ⟨by rw [e1]; field_simp, ?_, trivial⟩
  rw [Real.sqrt_mul ha.le]
  have := Real.mul_self_sqrt ha.le
  field_simp
  linear_combination M * this

/-- The two factors that contain `1 - a`: here `h = s²(1 - a) a₀ h₀`. -/
theorem root_two {s a a₀ h₀ h M : ℝ} (hs : 0 < s) (ha : 0 < a) (ha1 : a ≤ 1) (ha₀ : 0 < a₀)
    (hh : 0 < h₀) (e : h = s ^ 2 * (1 - a) * a₀ * h₀) (h0 : 0 < h) :
    √(1 - a) * (M / √(s * a₀ * (s * a) * h₀)) = (1 - a) * M / √(a * h) := by
  have ha2 : 0 ≤ 1 - a := by linarith
  have e1 : √(s * a₀ * (s * a) * h₀) = s * √(a₀ * h₀) * √a := by
    rw [show s * a₀ * (s * a) * h₀ = s ^ 2 * (a₀ * h₀) * a by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have e2 : √(a * h) = √a * (s * √(1 - a) * √(a₀ * h₀)) := by
    rw [e, Real.sqrt_mul ha.le, show s ^ 2 * (1 - a) * a₀ * h₀ = s ^ 2 * (1 - a) * (a₀ * h₀) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have h1 : 0 < 1 - a := by
    refine ha2.lt_of_ne fun h1 => h0.ne' ?_
    rw [e, ← h1]; ring
  have r1 : 0 < √a := Real.sqrt_pos.2 ha
  have r2 : 0 < √(a₀ * h₀) := Real.sqrt_pos.2 (by positivity)
  have r3 : 0 < √(1 - a) := Real.sqrt_pos.2 h1
  rw [e1, e2]
  have := Real.mul_self_sqrt ha2
  field_simp
  linear_combination M * this

theorem root_three {s a a' h h₁ M : ℝ} (hs : 0 < s) (ha : 0 < a) (ha1 : a' ≤ 1) (hh : 0 < h)
    (e : h₁ = s ^ 2 * (1 - a') * a * h) (hM : h₁ = 0 → M = 0) :
    √(1 - a') * (M / √h₁) / s = M / (s ^ 2 * √(a * h)) := by
  have ha2 : 0 ≤ 1 - a' := by linarith
  rcases ha2.eq_or_lt with h0 | h1
  · rw [hM (by rw [e, ← h0]; ring)]; simp
  · have e2 : √h₁ = s * √(1 - a') * √(a * h) := by
      rw [e, show s ^ 2 * (1 - a') * a * h = s ^ 2 * (1 - a') * (a * h) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
    have r2 : 0 < √(a * h) := Real.sqrt_pos.2 (by positivity)
    have r3 : 0 < √(1 - a') := Real.sqrt_pos.2 h1
    rw [e2]; field_simp

/-- **The pair (3.1).** `a_i = R_i(s)/s`, and the new weight is not divided by `s²`. -/
theorem QuadStep.pair {s : ℚ} (h : QuadStep N W W' s) {i : ℕ} (hi : i < N.card) {y : ℤ}
    (hy : y ∈ N) (A : ℕ → ℝ) (hA : ∀ i, A i = ((rat N W s i / s : ℚ) : ℝ)) :
    √(A (i + 1)) * onS N W' (i + 1) y - y / s * (√(1 - A i) * onS N W' i y) =
        √(A i) * onP N W i y / s ∧
      y / s * (√(A (i + 1)) * onS N W' (i + 1) y) - √(1 - A i) * onS N W' i y =
        √(1 - A (i + 1)) * onP N W (i + 1) y / s := by
  have hs : (0 : ℝ) < s := by exact_mod_cast h.spos
  have A0 : ∀ i, 0 < A i := fun i => by
    rw [hA]; exact_mod_cast div_pos (h.rat_pos i) h.spos
  have A1 : ∀ i, A i ≤ 1 := fun i => by
    rw [hA]; exact_mod_cast (div_le_one h.spos).2 (h.rat_le i)
  have hR : ∀ i, ((rat N W s i : ℚ) : ℝ) = s * A i := fun i => by
    rw [hA]; push_cast; field_simp
  have hn : ∀ {i}, i < N.card → (0 : ℝ) < ((normOP N W i : ℚ) : ℝ) := fun hi => by
    exact_mod_cast h.old.norm_pos hi
  have hN : ∀ {i}, i ≤ N.card → ((normOP N W' i : ℚ) : ℝ) =
      s * A i * (s * A (i + 1)) * ((normOP N W i : ℚ) : ℝ) := fun hi => by
    rw [h.norm hi]; push_cast [hR]; ring
  have hL : ∀ {i}, i < N.card → ((normOP N W (i + 1) : ℚ) : ℝ) =
      (s : ℝ) ^ 2 * (1 - A (i + 1)) * A i * ((normOP N W i : ℚ) : ℝ) := fun {i} hi => by
    have := (div_eq_iff (h.old.norm_pos hi).ne').1 (h.link i)
    rw [this]; push_cast [hR]; ring
  have r1 := root_one (M := ((monicOP N W i y : ℚ) : ℝ)) (Mt := ((monicOP N W' i y : ℚ) : ℝ)) hs
    (A0 i) (A0 (i + 1)) (hn hi)
  have r3 := root_three (M := ((monicOP N W (i + 1) y : ℚ) : ℝ)) hs (A0 i) (A1 (i + 1)) (hn hi)
    (hL hi) (fun h0 => by
      have : N.card ≤ i + 1 := by
        by_contra hc
        exact (hn (not_le.1 hc)).ne' h0
      rw [monicOP_eq_eval, h.old.eval_zero this hy]; simp)
  have hq : (0 : ℝ) < √(A i * ((normOP N W i : ℚ) : ℝ)) :=
    Real.sqrt_pos.2 (mul_pos (A0 i) (hn hi))
  simp only [onS, onP]
  rw [hN hi.le, r1.1, r1.2.1, r3]
  cases i with
  | zero =>
    have a0 : A 0 = 1 := by rw [hA, rat_zero, div_self h.spos.ne']; simp
    rw [a0]
    simp only [monicOP]
    constructor
    · push_cast; field_simp; ring
    · push_cast; field_simp; ring
  | succ j =>
    have hj : j < N.card := by omega
    have r2 := root_two (M := ((monicOP N W' j y : ℚ) : ℝ)) hs (A0 (j + 1)) (A1 (j + 1)) (A0 j)
      (hn hj) (hL hj) (hn hi)
    have m1 := congrArg (Rat.cast (K := ℝ)) (h.monic_one hj hy)
    have m2 := congrArg (Rat.cast (K := ℝ)) (h.monic_two hj hy)
    simp only [← monicOP_eq_eval] at m1 m2
    push_cast [hR] at m1 m2
    dsimp only
    rw [hN hj.le, r2]
    constructor
    · field_simp
      refine mul_left_cancel₀ hs.ne' ?_
      linear_combination m1
    · field_simp
      linear_combination m2

end

end SharpSlope

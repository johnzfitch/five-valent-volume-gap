/-
"Two Reflections at Fixed Common Spin", the high end: a sequence of functions with the equation (D) of `CAP.md` gives a solution `IsCap`, and `cosh t · phi` is one.
-/
import TwoReflections.RightSolve
import TwoReflections.RightDefs

namespace TwoReflections.Right.Sph

open Complex MeasureTheory Set Filter Topology Polynomial Alg Matrix

/-- `q_n = (k - (n - S / 2) / cosh t) / sinh t`. -/
noncomputable def qq (S : ℕ) (k t : ℝ) (n : ℕ) : ℝ := (k - (n - S / 2) / Real.cosh t) / Real.sinh t

/-- The equation (D). -/
def EqD (S : ℕ) (k t : ℝ) (σ : ℝ) (a a' : ℕ → ℂ) : Prop :=
  ∀ n, sh (fun m => (S - m) * (a' m + qq S k t m * a m)) n + (n + 1) * (a' (n + 1) - qq S k t (n + 1) * a (n + 1)) = I * σ * a n

noncomputable def ww (S n : ℕ) : ℝ := (√(S.choose n : ℝ))⁻¹
noncomputable def rr (S n : ℕ) : ℝ := √((n + 1) * (S - n))

theorem rr_nonneg (S n : ℕ) : 0 ≤ rr S n := Real.sqrt_nonneg _

theorem rr_up {S n : ℕ} (h : n ≤ S) : rr S n * ww S n = (S - n) * ww S (n + 1) := by
  rcases h.lt_or_eq with h | rfl
  · have h1 : (0 : ℝ) < S.choose n := by exact_mod_cast Nat.choose_pos h.le
    have h2 : (0 : ℝ) < S.choose (n + 1) := by exact_mod_cast Nat.choose_pos h
    have h3 : (S.choose (n + 1) : ℝ) * (n + 1) = S.choose n * (S - n) := by
      have := Nat.choose_succ_right_eq S n
      rw [← Nat.cast_sub h.le]; exact_mod_cast this
    have h4 : (0 : ℝ) < S - n := sub_pos.2 (by exact_mod_cast h)
    have h5 : (n + 1 : ℝ) * (S - n) * S.choose (n + 1) = (S - n) ^ 2 * S.choose n := by linear_combination (S - n : ℝ) * h3
    have h6 : rr S n * √(S.choose (n + 1) : ℝ) = (S - n) * √(S.choose n : ℝ) := by
      rw [rr, ← Real.sqrt_mul (by positivity), h5, Real.sqrt_mul (by positivity), Real.sqrt_sq h4.le]
    rw [ww, ww, ← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity), h6]
  · simp [rr]

theorem rr_down {S n : ℕ} (h : n < S) : rr S n * ww S (n + 1) = (n + 1) * ww S n := by
  have h1 := rr_up h.le
  have h4 : (0 : ℝ) < S - n := sub_pos.2 (by exact_mod_cast h)
  have h2 : rr S n * rr S n = (n + 1) * (S - n) := Real.mul_self_sqrt (by positivity)
  have h3 : (S - n : ℝ) * (rr S n * ww S (n + 1)) = (S - n) * ((n + 1) * ww S n) := by linear_combination -rr S n * h1 + ww S n * h2
  exact mul_left_cancel₀ h4.ne' h3

/-- A row of a bidiagonal matrix. -/
theorem row_sum {n : ℕ} (u : ℕ → ℂ) (x y : ℕ → ℂ) (j : ℕ) (hx : n ≤ j → x j = 0) (hj : j ≤ n) :
    ∑ l : Fin n, (if j = l.1 then x l else if j = l.1 + 1 then y l else 0) * u l = x j * u j + sh (fun l => y l * u l) j := by
  rw [Fin.sum_univ_eq_sum_range (fun l => (if j = l then x l else if j = l + 1 then y l else 0) * u l) n]
  have e : ∀ l ∈ Finset.range n, (if j = l then x l else if j = l + 1 then y l else 0) * u l =
      (if j = l then x j * u j else 0) + (if j = l + 1 then sh (fun l => y l * u l) j else 0) := fun l _ => by
    split_ifs with h1 h2 h2
    · omega
    · subst h1; simp
    · subst h2; simp [sh]
    · simp
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [hx (by simpa using h), zero_mul]
  · rcases j with _ | j
    · simp [sh]
    · simp only [Nat.add_right_cancel_iff]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 hj)]

/-- A column of a bidiagonal matrix. -/
theorem col_sum {n : ℕ} (v : ℕ → ℂ) (x y : ℕ → ℂ) (l : ℕ) (hl : l < n) (hy : n ≤ l + 1 → y l = 0) :
    ∑ j : Fin n, (if j.1 = l then x l else if j.1 = l + 1 then y l else 0) * v j = x l * v l + y l * v (l + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (if j = l then x l else if j = l + 1 then y l else 0) * v j) n]
  have e : ∀ j ∈ Finset.range n, (if j = l then x l else if j = l + 1 then y l else 0) * v j =
      (if j = l then x l * v l else 0) + (if j = l + 1 then y l * v (l + 1) else 0) := fun j _ => by
    split_ifs with h1 h2 h2
    · omega
    · subst h1; simp
    · subst h2; simp
    · simp
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 hl)]
  split_ifs with h
  · rfl
  · rw [hy (by simpa using h), zero_mul]

variable {S : ℕ}

theorem capC_eq (j : Out S) (l : Src S) : capC S j l = if j.1 = l.1 then rr S (2 * l) else if j.1 = l.1 + 1 then -rr S (2 * l + 1) else 0 := by
  simp only [capC, rr]; congr 3 <;> push_cast <;> ring_nf

theorem capPot_eq (lam : ℤ) (t : ℝ) (j : Out S) (l : Src S) :
    capPot S lam t j l = if j.1 = l.1 then rr S (2 * l) * qq S (lam / 2) t (2 * l + 1) else if j.1 = l.1 + 1 then rr S (2 * l + 1) * qq S (lam / 2) t (2 * l + 1) else 0 := by
  rw [capPot, capC_eq]
  have e : ((lam : ℝ) / 2 - (2 * (l : ℕ) + 1 - S / 2) / Real.cosh t) / Real.sinh t = qq S (lam / 2) t (2 * l + 1) := by rw [qq]; push_cast; rfl
  rw [e]
  split_ifs
  · rw [abs_of_nonneg (rr_nonneg _ _)]
  · rw [abs_neg, abs_of_nonneg (rr_nonneg _ _)]
  · simp

noncomputable def capF (S : ℕ) (a : ℕ → ℂ) (l : ℕ) : ℂ := (-1) ^ l * ww S (2 * l + 1) * a (2 * l + 1)
noncomputable def capG (S : ℕ) (σ : ℝ) (a : ℕ → ℂ) (j : ℕ) : ℂ := -I * σ * ((-1) ^ j * ww S (2 * j) * a (2 * j))

theorem mul_src (x y : ℕ → ℝ) (u : ℕ → ℂ) (j : Out S) (hx : S = 2 * j.1 → x j.1 = 0) (M : Matrix (Out S) (Src S) ℝ)
    (hM : ∀ l, M j l = if j.1 = l.1 then x l else if j.1 = l.1 + 1 then y l else 0) :
    (M.map ofReal *ᵥ fun l => u l) j = x j * u j + sh (fun l => (y l : ℂ) * u l) j := by
  have hj := j.2
  rw [← row_sum (n := (S + 1) / 2) u (fun l => (x l : ℂ)) (fun l => (y l : ℂ)) j (fun h => by rw [hx (by omega)]; simp) (by omega), mulVec, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_apply, hM]; split_ifs <;> simp

theorem mul_out (x y : ℕ → ℝ) (v : ℕ → ℂ) (l : Src S) (hy : S = 2 * l.1 + 1 → y l.1 = 0) (M : Matrix (Out S) (Src S) ℝ)
    (hM : ∀ j, M j l = if j.1 = l.1 then x l else if j.1 = l.1 + 1 then y l else 0) :
    ((M.map ofReal)ᵀ *ᵥ fun j => v j) l = x l * v l + y l * v (l + 1) := by
  have hl := l.2
  rw [← col_sum (n := S / 2 + 1) v (fun l => (x l : ℂ)) (fun l => (y l : ℂ)) l (by omega) (fun h => by rw [hy (by omega)]; simp), mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transpose_apply, map_apply, hM]; split_ifs <;> simp

theorem rr_end (n : ℕ) : rr n n = 0 := by simp [rr]

/-- A sequence with (D) gives a solution of the cap problem. -/
theorem isCap_of (lam : ℤ) (σ : ℝ) {a a' : ℝ → ℕ → ℂ} (hd : ∀ n t, HasDerivAt (fun t => a t n) (a' t n) t) (h0 : ∀ t n, S < n → a t n = 0)
    (hD : ∀ t > 0, EqD S (lam / 2) t σ (a t) (a' t)) : IsCap S lam σ (fun t l => capF S (a t) l) (fun t j => capG S σ (a t) j) := by
  have h0' : ∀ t n, S < n → a' t n = 0 := fun t n hn => by
    have h1 := hd n t
    rw [show (fun t => a t n) = fun _ => 0 from funext fun t => h0 t n hn] at h1
    exact h1.unique (hasDerivAt_const t 0)
  have hc : ∀ n, Continuous fun t => a t n := fun n => continuous_iff_continuousAt.2 fun t => (hd n t).continuousAt
  -- the products with the roots
  have down : ∀ (n : ℕ) (b : ℕ → ℂ), (∀ m, S < m → b m = 0) → (rr S n : ℂ) * (ww S (n + 1) * b (n + 1)) = (n + 1) * ww S n * b (n + 1) := fun n b hb => by
    rcases lt_or_ge n S with h | h
    · rw [← mul_assoc, ← ofReal_mul, rr_down h]; push_cast; ring
    · rw [hb _ (by omega)]; simp
  have up : ∀ (n : ℕ) (b : ℕ → ℂ), (∀ m, S < m → b m = 0) → (rr S n : ℂ) * (ww S n * b n) = (S - n) * ww S (n + 1) * b n := fun n b hb => by
    rcases le_or_gt n S with h | h
    · rw [← mul_assoc, ← ofReal_mul, rr_up h]; push_cast; ring
    · rw [hb _ h]; simp
  refine ⟨fun t ht => ⟨fun l => capF S (a' t) l, ?_, ?_⟩, fun t ht => ?_, ?_⟩
  · exact hasDerivAt_pi.2 fun l => (hd _ t).const_mul _
  · funext j
    have hD' := hD t ht (2 * j)
    rw [Pi.add_apply, Pi.neg_apply, mul_src (fun l => rr S (2 * l)) (fun l => -rr S (2 * l + 1)) (capF S (a' t)) j (fun h => by rw [← h, rr_end]) _ (capC_eq j),
      mul_src (fun l => rr S (2 * l) * qq S (lam / 2) t (2 * l + 1)) (fun l => rr S (2 * l + 1) * qq S (lam / 2) t (2 * l + 1)) (capF S (a t)) j
        (fun h => by rw [← h, rr_end, zero_mul]) _ (capPot_eq lam t j)]
    obtain ⟨j, hj⟩ := j
    have e1 := down (2 * j) (a t) (h0 t)
    have e2 := down (2 * j) (a' t) (h0' t)
    have key : capG S σ (a t) j = -((-1) ^ j * ww S (2 * j)) * (I * σ * a t (2 * j)) := by rw [capG]; ring
    dsimp only at hD' ⊢
    rw [key, ← hD']
    rcases j with _ | j
    · simp only [sh, capF]
      simp only [Nat.mul_zero, zero_add, pow_zero, one_mul, Nat.cast_zero, ofReal_mul] at e1 e2 ⊢
      linear_combination e2 - (qq S (lam / 2) t 1 : ℂ) * e1
    · have e3 := up (2 * j + 1) (a t) (h0 t)
      have e4 := up (2 * j + 1) (a' t) (h0' t)
      simp only [sh, capF, show 2 * (j + 1) = 2 * j + 1 + 1 by ring] at e1 e2 e3 e4 ⊢
      push_cast at e1 e2 e3 e4 ⊢
      rw [pow_succ]
      linear_combination (-1) ^ (j + 1) * (e2 - (qq S (lam / 2) t (2 * j + 1 + 1 + 1) : ℂ) * e1) - (-1) ^ j * (e4 + (qq S (lam / 2) t (2 * j + 1) : ℂ) * e3)
  · refine hasDerivAt_pi.2 fun l => ?_
    have hl := l.2
    have hx : ∀ v : ℕ → ℂ, (((capC S).map ofReal)ᵀ *ᵥ fun j => v j) l = rr S (2 * l) * v l + (-rr S (2 * l + 1) : ℝ) * v (l + 1) := fun v =>
      mul_out (fun l => rr S (2 * l)) (fun l => -rr S (2 * l + 1)) v l (fun h => by rw [← h, rr_end, neg_zero]) _ (fun j => capC_eq j l)
    have hy := mul_out (fun l => rr S (2 * l) * qq S (lam / 2) t (2 * l + 1)) (fun l => rr S (2 * l + 1) * qq S (lam / 2) t (2 * l + 1)) (capG S σ (a t)) l
        (fun h => by rw [← h, rr_end, zero_mul]) _ (fun j => capPot_eq lam t j l)
    have hT : HasDerivAt (fun t => (Real.tanh t : ℂ)) ((1 / Real.cosh t ^ 2 : ℝ) : ℂ) t := by
      have h1 : HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := by
        have h2 := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
        rw [show (fun y => Real.sinh y / Real.cosh y) = Real.tanh from funext fun y => (Real.tanh_eq_sinh_div_cosh y).symm] at h2
        refine h2.congr_deriv ?_
        rw [← Real.cosh_sq_sub_sinh_sq t]; ring
      exact h1.ofReal_comp
    have hG : ∀ j, HasDerivAt (fun t => capG S σ (a t) j) (capG S σ (a' t) j) t := fun j => ((hd _ t).const_mul _).const_mul _
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hy]
    simp only [hx]
    refine (hT.mul (((hG l).const_mul _).add ((hG (l + 1)).const_mul _))).congr_deriv ?_
    have hD' := hD t ht (2 * l + 1)
    have e1 := up (2 * l) (a t) (h0 t)
    have e2 := up (2 * l) (a' t) (h0' t)
    have e3 := down (2 * l + 1) (a t) (h0 t)
    have e4 := down (2 * l + 1) (a' t) (h0' t)
    have hs : (Real.sinh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sinh_pos_iff.2 ht).ne'
    have hc : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos t).ne'
    have key : (σ : ℂ) ^ 2 * capF S (a t) l = -I * σ * ((-1) ^ (l : ℕ) * ww S (2 * l + 1)) * (I * σ * a t (2 * l + 1)) := by
      rw [capF]; linear_combination ((σ : ℂ) ^ 2 * (-1) ^ (l : ℕ) * ww S (2 * l + 1) * a t (2 * l + 1)) * I_sq
    rw [key, ← hD']
    have q1 : (qq S (lam / 2) t (2 * l) : ℂ) = qq S (lam / 2) t (2 * l + 1) + 1 / (Real.sinh t * Real.cosh t) := by
      simp only [qq]; push_cast at hs hc ⊢; field_simp; ring
    have q2 : (qq S (lam / 2) t (2 * l + 1 + 1) : ℂ) = qq S (lam / 2) t (2 * l + 1) - 1 / (Real.sinh t * Real.cosh t) := by
      simp only [qq]; push_cast at hs hc ⊢; field_simp; ring
    have q3 : (Real.tanh t : ℂ) = Real.sinh t / Real.cosh t := by rw [Real.tanh_eq_sinh_div_cosh]; push_cast; ring
    have q4 : ((1 / Real.cosh t ^ 2 : ℝ) : ℂ) = Real.sinh t / Real.cosh t * (1 / (Real.sinh t * Real.cosh t)) := by push_cast at hs hc ⊢; field_simp
    simp only [sh, capG, show 2 * ((l : ℕ) + 1) = 2 * l + 1 + 1 by ring]
    rw [q1, q2, q3, q4]
    simp only [Pi.add_apply, ofReal_mul, ofReal_neg]
    generalize (1 / ((Real.sinh t : ℂ) * Real.cosh t)) = Q
    generalize ((Real.sinh t : ℂ) / Real.cosh t) = T
    generalize (qq S (lam / 2) t (2 * l + 1) : ℂ) = q
    push_cast at e1 e2 e3 e4 ⊢
    rw [pow_succ]
    linear_combination (-I * σ * (-1) ^ (l : ℕ) * T) * (e2 + (q + Q) * e1 + e4 - (q - Q) * e3)
  · refine Continuous.integrableOn_Ioc ?_
    have hf : Continuous fun t => Real.tanh t := by
      simp only [Real.tanh_eq_sinh_div_cosh]; exact Real.continuous_sinh.div Real.continuous_cosh fun t => (Real.cosh_pos t).ne'
    refine hf.mul ((continuous_finsetSum _ fun l _ => ?_).add (continuous_finsetSum _ fun j _ => ?_))
    · exact ((continuous_const.mul (hc _)).norm.pow 2)
    · exact ((continuous_const.mul (continuous_const.mul (hc _))).norm.pow 2)

end TwoReflections.Right.Sph

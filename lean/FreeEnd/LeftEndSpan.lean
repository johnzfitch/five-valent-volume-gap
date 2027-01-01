/-
The left end, part 14: the trace of the product number `j` at `s = ∞` is a combination of the sines with the frequencies `r, r + 2, …`, `r = n - m + 1`,
`m` of them. The raising steps of the factor in `y` shift the lowest frequency up, because one coefficient vanishes; the factor in `x` is a
polynomial in `cos t` with a parity.
-/
import FreeEnd.LeftEndPhi

namespace FreeEnd.LeftEnd

open Polynomial Set

/-- The span of `sin ((r + 2 i) t)`, `i ≤ k`. -/
noncomputable def Sp (r : ℝ) (k : ℕ) : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (range fun i : Fin (k + 1) => fun t => Real.sin ((r + 2 * (i : ℕ)) * t))

theorem sin_mem {r : ℝ} {k i : ℕ} (h : i ≤ k) : (fun t => Real.sin ((r + 2 * (i : ℕ)) * t)) ∈ Sp r k :=
  Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩

theorem sin_mem' {r u : ℝ} {k : ℕ} (i : ℕ) (h : i ≤ k) (e : u = r + 2 * i) : (fun t => Real.sin (u * t)) ∈ Sp r k := by rw [e]; exact sin_mem h

/-- The product with `cos t` widens the range on both sides. -/
theorem cos_mem {r : ℝ} {k : ℕ} {f : ℝ → ℝ} (hf : f ∈ Sp r k) : (fun t => Real.cos t * f t) ∈ Sp (r - 1) (k + 1) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨i, hi⟩, rfl⟩ := hf
    have h1 := sin_mem' (r := r - 1) (k := k + 1) (u := r + 2 * i + 1) (i + 1) (by omega) (by push_cast; ring)
    have h2 := sin_mem' (r := r - 1) (k := k + 1) (u := r + 2 * i - 1) i (by omega) (by ring)
    convert (Sp (r - 1) (k + 1)).add_mem ((Sp (r - 1) (k + 1)).smul_mem (1 / 2) h1) ((Sp (r - 1) (k + 1)).smul_mem (1 / 2) h2) using 1
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_mul (r + 2 * i) 1 t, sub_mul (r + 2 * i) 1 t, one_mul, Real.sin_add, Real.sin_sub]; ring
  | zero => convert (Sp (r - 1) (k + 1)).zero_mem using 1; funext t; simp
  | add f g _ _ hf hg => convert (Sp (r - 1) (k + 1)).add_mem hf hg using 1; funext t; simp only [Pi.add_apply]; ring
  | smul c f _ hf => convert (Sp (r - 1) (k + 1)).smul_mem c hf using 1; funext t; simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- The raising step on the trace. -/
theorem step_mem {r : ℝ} {k : ℕ} {f : ℝ → ℝ} (hf : f ∈ Sp r k) :
    Differentiable ℝ f ∧ (fun t => Real.sin t * deriv f t + r * Real.cos t * f t) ∈ Sp (r + 1) k := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨i, hi⟩, rfl⟩ := hf
    have hd : ∀ t, HasDerivAt (fun t => Real.sin ((r + 2 * i) * t)) ((r + 2 * i) * Real.cos ((r + 2 * i) * t)) t := fun t => by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (r + 2 * i)).sin
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    have h1 := sin_mem' (r := r + 1) (k := k) (u := r + 2 * i + 1) i (by omega) (by ring)
    have h2 : (fun t => (i : ℝ) * Real.sin ((r + 2 * i - 1) * t)) ∈ Sp (r + 1) k := by
      cases i with
      | zero => convert (Sp (r + 1) k).zero_mem using 1; funext t; simp
      | succ i => exact (Sp (r + 1) k).smul_mem _ (sin_mem' (r := r + 1) (k := k) i (by omega) (by push_cast; ring))
    convert (Sp (r + 1) k).add_mem ((Sp (r + 1) k).smul_mem (r + i) h1) ((Sp (r + 1) k).smul_mem (-1) h2) using 1
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [(hd t).deriv, add_mul (r + 2 * i) 1 t, sub_mul (r + 2 * i) 1 t, one_mul, Real.sin_add, Real.sin_sub]; ring
  | zero => refine ⟨differentiable_const 0, ?_⟩; convert (Sp (r + 1) k).zero_mem using 1; funext t; simp
  | add f g _ _ hf hg =>
    refine ⟨hf.1.add hg.1, ?_⟩
    convert (Sp (r + 1) k).add_mem hf.2 hg.2 using 1; funext t
    rw [deriv_add (hf.1 t) (hg.1 t)]; simp only [Pi.add_apply]; ring
  | smul c f _ hf =>
    refine ⟨hf.1.const_smul c, ?_⟩
    convert (Sp (r + 1) k).smul_mem c hf.2 using 1; funext t
    rw [deriv_const_smul c (hf.1 t)]; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem sp_mono {r : ℝ} {k : ℕ} (i l : ℕ) {f : ℝ → ℝ} (hf : f ∈ Sp (r + 2 * i) k) (h : k + i ≤ l) : f ∈ Sp r l := by
  refine Submodule.span_le.2 ?_ hf
  rintro _ ⟨⟨a, ha⟩, rfl⟩
  exact sin_mem' (a + i) (by omega) (by push_cast; ring)

/-- The combinations of `X^k, X^{k-2}, …`. -/
noncomputable def Wk (k : ℕ) : Submodule ℝ ℝ[X] := Submodule.span ℝ {p | ∃ e i, e + 2 * i = k ∧ p = X ^ e}

theorem wk_mem {k : ℕ} (e i : ℕ) (h : e + 2 * i = k) : (X ^ e : ℝ[X]) ∈ Wk k := Submodule.subset_span ⟨e, i, h, rfl⟩

theorem wk_rr {k : ℕ} {p : ℝ[X]} (κ d : ℝ) (hp : p ∈ Wk k) : rr (-(C κ * X)) d p ∈ Wk (k + 1) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨e, i, h, rfl⟩ := hp
    have h1 : (X ^ (e + 1) : ℝ[X]) ∈ Wk (k + 1) := wk_mem (e + 1) i (by omega)
    have h2 : (C (e : ℝ) * X ^ (e - 1) : ℝ[X]) ∈ Wk (k + 1) := by
      cases e with
      | zero => simp
      | succ e => rw [← smul_eq_C_mul]; exact (Wk _).smul_mem _ (wk_mem e (i + 1) (by omega))
    have h3 : (C (e : ℝ) * X ^ (e - 1) * X ^ 2 : ℝ[X]) = C (e : ℝ) * X ^ (e + 1) := by
      cases e with
      | zero => simp
      | succ e => rw [mul_assoc, ← pow_add]; rfl
    have h4 : rr (-(C κ * X)) d (X ^ e) = (-1 : ℝ) • (C (e : ℝ) * X ^ (e - 1)) + (e + κ + (d + 1 / 2)) • X ^ (e + 1) := by
      have : rr (-(C κ * X)) d (X ^ e) = -(C (e : ℝ) * X ^ (e - 1)) + C (e : ℝ) * X ^ (e - 1) * X ^ 2 + C κ * X ^ (e + 1) + C (d + 1 / 2) * X ^ (e + 1) := by
        simp only [rr, dd, derivative_X_pow, map_natCast]; ring
      rw [this, h3, smul_eq_C_mul, smul_eq_C_mul]; simp only [map_add, map_neg, map_one]; ring
    rw [h4]
    exact (Wk _).add_mem ((Wk _).smul_mem _ h2) ((Wk _).smul_mem _ h1)
  | zero => convert (Wk (k + 1)).zero_mem using 1; simp [rr, dd]
  | add p q _ _ hp hq => convert (Wk (k + 1)).add_mem hp hq using 1; simp only [rr, dd_add]; ring
  | smul c p _ hp =>
    convert (Wk (k + 1)).smul_mem c hp using 1
    simp only [rr, dd, smul_eq_C_mul, derivative_mul, derivative_C]; ring

theorem xp_wk (j k : ℕ) : xp j k ∈ Wk k := by
  induction k with
  | zero => simpa [xp] using wk_mem 0 0 rfl
  | succ k ih => rw [xp]; exact wk_rr _ _ ih

theorem pow_mem {r : ℝ} {l : ℕ} {f : ℝ → ℝ} (hf : f ∈ Sp r l) (e : ℕ) : (fun t => (-Real.cos t) ^ e * f t) ∈ Sp (r - e) (l + e) := by
  induction e with
  | zero => simpa using hf
  | succ e ih =>
    have := (Sp (r - e - 1) (l + e + 1)).smul_mem (-1) (cos_mem ih)
    convert this using 1
    · push_cast; ring_nf
    · funext t; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem poly_mem {r : ℝ} {k l : ℕ} {f : ℝ → ℝ} {p : ℝ[X]} (hf : f ∈ Sp r l) (hp : p ∈ Wk k) : (fun t => p.eval (-Real.cos t) * f t) ∈ Sp (r - k) (l + k) := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨e, i, h, rfl⟩ := hp
    simp only [eval_pow, eval_X]
    refine sp_mono i (l + k) (k := l + e) ?_ (by omega)
    convert pow_mem hf e using 2
    rw [← h]; push_cast; ring
  | zero => convert (Sp (r - k) (l + k)).zero_mem using 1; funext t; simp
  | add p q _ _ hp hq => convert (Sp (r - k) (l + k)).add_mem hp hq using 1; funext t; simp only [Pi.add_apply, eval_add]; ring
  | smul c p _ hp => convert (Sp (r - k) (l + k)).smul_mem c hp using 1; funext t; simp only [Pi.smul_apply, eval_smul, smul_eq_mul]; ring

/-- The factor in `y` and its first parameter. -/
noncomputable def qp (cl : Bool) (j k : ℕ) : ℝ[X] := if cl then xp j k else yp j k

noncomputable def d0 (cl : Bool) (j : ℕ) : ℝ := if cl then j + 1 else 1 / 2

theorem qp_succ (cl : Bool) (j k : ℕ) : qp cl j (k + 1) = rr (ay cl j) (d0 cl j + k) (qp cl j k) := by cases cl <;> simp [qp, ay, d0, xp, yp]

theorem qp_eig (cl : Bool) (j k : ℕ) : Eig (ay cl j) (j + 1 / 2) (d0 cl j + k) (qp cl j k) := by
  cases cl
  · simpa [qp, ay, d0] using yp_eig j k
  · simpa [qp, ay, d0] using xp_eig j k

theorem qp_one (cl : Bool) (j k : ℕ) : (qp cl j k).eval 1 ≠ 0 := by
  cases cl
  · simpa [qp] using yp_one j k
  · simpa [qp] using xp_one j k

theorem qp_zero (cl : Bool) (j : ℕ) : qp cl j 0 = 1 := by cases cl <;> simp [qp, xp, yp]

/-- The trace of the factor in `y`. -/
theorem tr_rr (cl : Bool) (j : ℕ) (d : ℝ) (q : ℝ[X]) (t : ℝ) :
    tr cl j 1 (rr (ay cl j) d q) t = Real.sin t * deriv (tr cl j 1 q) t + (d - j) * Real.cos t * tr cl j 1 q t := by
  have h0 : (q.eval (Real.cos t)) = q.eval (Real.cos t) := rfl
  have h1 : HasDerivAt (fun t => q.eval (Real.cos t)) (q.derivative.eval (Real.cos t) * -Real.sin t) t := (q.hasDerivAt _).comp t (Real.hasDerivAt_cos t)
  cases cl
  · have h2 : HasDerivAt (fun t => √2 * Real.sin (t / 2)) (√2 * (Real.cos (t / 2) * (1 / 2))) t :=
      ((((hasDerivAt_id t).div_const 2)).sin).const_mul _
    have e : tr false j 1 q = fun t => (√2 * Real.sin (t / 2)) ^ (2 * j + 1) * q.eval (Real.cos t) := by funext t; simp [tr_eq]
    have h3 := ((h2.pow (2 * j + 1)).mul h1).deriv
    change deriv (fun t => (√2 * Real.sin (t / 2)) ^ (2 * j + 1) * q.eval (Real.cos t)) t = _ at h3
    rw [← e] at h3
    rw [h3, e, tr_eq]
    have e1 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by rw [← Real.sin_two_mul]; ring_nf
    have e2 : 1 + Real.cos t = 2 * Real.cos (t / 2) ^ 2 := by rw [Real.cos_sq]; ring_nf
    have e3 : Real.sin t * ((((2 * j + 1 : ℕ) : ℝ) * (√2 * Real.sin (t / 2)) ^ (2 * j + 1 - 1) * (√2 * (Real.cos (t / 2) * (1 / 2)))) * q.eval (Real.cos t)) =
        ((j : ℝ) + 1 / 2) * (1 + Real.cos t) * (√2 * Real.sin (t / 2)) ^ (2 * j + 1) * q.eval (Real.cos t) := by
      rw [e1, e2, Nat.add_sub_cancel, pow_succ]; push_cast; ring
    simp only [Bool.false_eq_true, ite_false, ay, rr, dd, eval_add, eval_mul, eval_neg, eval_sub, eval_one, eval_pow, eval_X, eval_C, Pi.pow_apply]
    linear_combination -e3 + ((√2 * Real.sin (t / 2)) ^ (2 * j + 1) * q.derivative.eval (Real.cos t)) * Real.sin_sq_add_cos_sq t
  · have h2 := Real.hasDerivAt_sin t
    have e : tr true j 1 q = fun t => Real.sin t ^ (2 * j + 1) * q.eval (Real.cos t) := by funext t; simp [tr_eq]
    have h3 := ((h2.pow (2 * j + 1)).mul h1).deriv
    change deriv (fun t => Real.sin t ^ (2 * j + 1) * q.eval (Real.cos t)) t = _ at h3
    rw [← e] at h3
    rw [h3, e, tr_eq]
    simp only [ite_true, ay, rr, dd, eval_add, eval_mul, eval_neg, eval_sub, eval_one, eval_pow, eval_X, eval_C, Pi.pow_apply, Nat.add_sub_cancel]
    push_cast
    linear_combination ((Real.sin t) ^ (2 * j + 1) * q.derivative.eval (Real.cos t)) * Real.sin_sq_add_cos_sq t

/-- The trace of the lowest product. -/
theorem tr_base (cl : Bool) (j : ℕ) : tr cl j 1 1 ∈ Sp (d0 cl j - j) j := by
  cases cl
  · have e : tr false j 1 1 = fun t => (√2 * Real.sin (t / 2)) ^ (2 * j + 1) := by funext t; simp [tr_eq]
    rw [e]; clear e
    simp only [d0, Bool.false_eq_true, ite_false]
    induction j with
    | zero =>
      convert (Sp (1 / 2 - ((0 : ℕ) : ℝ)) 0).smul_mem √2 (sin_mem' (u := 1 / 2) 0 le_rfl (by push_cast; ring)) using 1
      funext t; simp only [Pi.smul_apply, smul_eq_mul]; ring_nf
    | succ j ih =>
      have h1 := cos_mem ih
      have h2 : ∀ f ∈ Sp (1 / 2 - (j : ℝ)) j, f ∈ Sp (1 / 2 - (j : ℝ) - 1) (j + 1) := fun f hf => by
        refine Submodule.span_le.2 ?_ hf
        rintro _ ⟨⟨a, ha⟩, rfl⟩
        rw [SetLike.mem_coe]
        have := (Sp (1 / 2 - (j : ℝ) - 1) (j + 1)).smul_mem (-1) (sin_mem' (u := -(1 / 2 - (j : ℝ) + 2 * a)) (j - a) (by omega) (by push_cast [Nat.cast_sub (show a ≤ j by omega)]; ring))
        convert this using 1
        funext t; simp only [Pi.smul_apply, smul_eq_mul]; rw [neg_mul (1 / 2 - (j : ℝ) + 2 * a) t, Real.sin_neg]; ring
      convert (Sp (1 / 2 - (j : ℝ) - 1) (j + 1)).sub_mem (h2 _ ih) h1 using 1
      · push_cast; ring_nf
      · funext t
        simp only [Pi.sub_apply]
        have e1 : (√2 * Real.sin (t / 2)) ^ 2 = 1 - Real.cos t := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sin_sq_eq_half_sub]; ring_nf
        rw [show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by ring, pow_add, e1]; ring
  · have e : tr true j 1 1 = fun t => Real.sin t ^ (2 * j + 1) := by funext t; simp [tr_eq]
    rw [e]; clear e
    simp only [d0, ite_true, add_sub_cancel_left]
    induction j with
    | zero => convert sin_mem' (r := 1) (k := 0) (u := 1) 0 le_rfl (by push_cast; ring) using 1; funext t; simp
    | succ j ih =>
      have h1 := cos_mem (cos_mem ih)
      have h2 : ∀ f ∈ Sp ((1 : ℝ) - 1 - 1) (j + 1 + 1), f ∈ Sp 1 (j + 1) := fun f hf => by
        refine Submodule.span_le.2 ?_ hf
        rintro _ ⟨⟨a, ha⟩, rfl⟩
        rcases a with _ | a
        · rw [SetLike.mem_coe]
          have := (Sp 1 (j + 1)).smul_mem (-1) (sin_mem' (r := 1) (k := j + 1) (u := 1) 0 (by omega) (by push_cast; ring))
          convert this using 1
          funext t; simp
        · exact sin_mem' a (by omega) (by push_cast; ring)
      convert (Sp 1 (j + 1)).sub_mem (sp_mono 0 (j + 1) (r := 1) (by simpa using ih) (by omega)) (h2 _ h1) using 1
      funext t
      simp only [Pi.sub_apply]
      rw [show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by ring, pow_add, Real.sin_sq]; ring

theorem tr_y (cl : Bool) (j k : ℕ) : tr cl j 1 (qp cl j k) ∈ Sp (d0 cl j + k - j) j := by
  induction k with
  | zero => rw [qp_zero]; simpa using tr_base cl j
  | succ k ih =>
    have := (step_mem ih).2
    convert this using 1
    · push_cast; ring_nf
    · funext t; rw [qp_succ, tr_rr]

/-- **The trace of the product.** -/
theorem tr_mem (cl : Bool) (j k k' : ℕ) : tr cl j (xp j k') (qp cl j k) ∈ Sp (d0 cl j + k - j - k') (j + k') := by
  convert poly_mem (tr_y cl j k) (xp_wk j k') using 1
  funext t; rw [tr_eq, tr_eq]; simp; ring

end FreeEnd.LeftEnd

/-
Section 9: the functional `T_i = ∫ H_i(s²) (1 - s²)^(m-1) ds`: the bounds (9.3), (9.4) with an explicit
error, and its invariance on representations.
-/
import SharpSlope.TailRatio

namespace SharpSlope

open Finset ThreeSpin Polynomial

section
variable {m e K₀ a r : ℕ} {L θ : ℝ}

/-- `T_i`. -/
noncomputable def TT (h v : ℕ → ℝ) (K r i : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, HH h v r i (s ^ 2) * (1 - s ^ 2) ^ K

theorem nq_cont {h : ℕ → ℝ} {n : ℕ} (hh : ∀ k, 1 ≤ k → k ≤ n → 0 ≤ h k ∧ h k ≤ 1) :
    ContinuousOn (fun θ => nq h θ n) (Set.Ici 0) := by
  unfold nq cp
  refine ContinuousOn.div_const (continuousOn_finsetProd _ fun k hk => ?_) _
  rw [mem_range] at hk
  exact cf_cont fun k' h1 h2 => hh k' h1 (by omega)

namespace Par

theorem HH_cont (P : Par m e K₀ a r L) {i : ℕ} (hi : i ≤ r) :
    ContinuousOn (HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r i) (Set.Ici 0) := by
  have hv : ∀ n ≤ r, ContinuousOn (fun θ => nq (vL ((a + 1 : ℕ) : ℝ) L) θ n) (Set.Ici 0) :=
    fun n hn => nq_cont fun k _ h2 => P.vb (h2.trans hn)
  refine ((nq_cont fun k h1 h2 => ?_).mul (hv _ (Nat.sub_le r i))).div (hv r le_rfl)
    fun θ hθ => (P.vnq hθ le_rfl).ne'
  have := P.hb h1 (h2.trans hi)
  exact ⟨this.1.le, this.2.2⟩

theorem TT_int (P : Par m e K₀ a r L) (K : ℕ) {i : ℕ} (hi : i ≤ r) : IntervalIntegrable
    (fun s : ℝ => HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r i (s ^ 2) * (1 - s ^ 2) ^ K)
    MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ (by fun_prop))
  exact (P.HH_cont hi).comp (by fun_prop) fun s _ => sq_nonneg s

theorem HM_int {m : ℕ} (hm : 1 ≤ m) (K i : ℕ) : IntervalIntegrable
    (fun s : ℝ => nq (hM m) (s ^ 2) i * (1 - s ^ 2) ^ K) MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.mul ?_ (by fun_prop))
  exact (nq_cont fun k h1 _ => ⟨(hM_bounds hm h1).1.le, (hM_bounds hm h1).2⟩).comp
    (by fun_prop) fun s _ => sq_nonneg s

theorem w_nonneg {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (K : ℕ) :
    0 ≤ (1 - s ^ 2) ^ K ∧ s ^ 2 ≤ 1 := by
  have : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  exact ⟨pow_nonneg (by linarith) _, this⟩

theorem TT_nonneg (P : Par m e K₀ a r L) (K : ℕ) {i : ℕ} (hi : i ≤ r) :
    0 ≤ TT (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) K r i :=
  intervalIntegral.integral_nonneg zero_le_one fun s hs =>
    mul_nonneg (P.HH_pos (sq_nonneg s) hi).le (w_nonneg hs K).1

theorem TT_mono (P : Par m e K₀ a r L) (K : ℕ) {i : ℕ} (hi : i + 1 ≤ r)
    (c1 : 5 * m * L ≤ ((i : ℝ) + 1) ^ 2) (c2 : 2 * K₀ + 10 ≤ i + 1) :
    TT (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) K r (i + 1) ≤
      TT (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) K r i :=
  intervalIntegral.integral_mono_on zero_le_one (P.TT_int K hi) (P.TT_int K (by omega)) fun s hs =>
    mul_le_mul_of_nonneg_right (P.HH_mono (sq_nonneg s) (w_nonneg hs K).2 hi c1 c2) (w_nonneg hs K).1

theorem hMnq_pos {m : ℕ} (hm : 1 ≤ m) (h0 : 0 ≤ θ) (i : ℕ) : 0 < nq (hM m) θ i :=
  div_pos (prod_pos fun k _ => by
    have := (cf_bounds (h := hM m) h0 (n := k) fun k hk _ =>
      ⟨(hM_bounds hm hk).1.le, (hM_bounds hm hk).2⟩).1
    linarith) (Real.sqrt_pos.2 (prod_pos fun k _ => (hM_bounds hm (by omega)).1))

/-- The products in the window. -/
theorem HH_window (P : Par m e K₀ a r L) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    {D C C' q : ℝ} (hD : 1 ≤ D) (hC : C = 4 * D + 4 * e + 2 * m)
    (hC' : C' = D ^ 2 + 2 * D + 2 * D ^ 3 + 3 * C) (q2 : q ^ 2 = L) (q1 : 3 * C ≤ q) :
    ∀ i ≤ r, ((i : ℝ) + 1 + m + K₀) ^ 2 ≤ D * L →
      (1 - i * (C' / q)) * nq (hM m) θ i ≤ HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r i θ ∧
      HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r i θ ≤ Real.exp (i * (C' / q)) * nq (hM m) θ i := by
  have he0 : (0 : ℝ) ≤ e := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hK : (0 : ℝ) ≤ K₀ := by positivity
  have hC4 : 4 ≤ C := by rw [hC]; linarith
  have q0 : 0 < q := by linarith
  have hD3 : 0 ≤ D ^ 2 + 2 * D + 2 * D ^ 3 := by positivity
  have c1 : 3 * (C / q) ≤ C' / q := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by rw [hC']; linarith) q0.le
  have c2 : (D ^ 2 + 2 * D + 2 * D ^ 3) / q ≤ C' / q :=
    div_le_div_of_nonneg_right (by rw [hC']; linarith) q0.le
  have c3 : 3 * (C / q) ≤ 1 := by rw [← mul_div_assoc, div_le_one q0]; exact q1
  have c4 : 0 ≤ C / q := by positivity
  intro i
  induction i with
  | zero =>
    intro _ _
    have : HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r 0 θ = 1 := by
      unfold HH
      rw [Nat.sub_zero, mul_div_assoc, div_self (P.vnq h0 le_rfl).ne']; simp [nq, cp]
    rw [this]; simp [nq, cp]
  | succ i ih =>
    intro hi hw
    have hi0 : (0 : ℝ) ≤ i := by positivity
    push_cast at hw
    obtain ⟨i1, i2⟩ := ih (by omega) ((pow_le_pow_left₀ (by positivity) (by linarith) 2).trans hw)
    obtain ⟨j, hj⟩ : ∃ j, i + j + 1 = r := ⟨r - i - 1, by omega⟩
    obtain ⟨f1, f2⟩ := P.factor h0 h1 hj hD hC q2 q1
      ((pow_le_pow_left₀ (by positivity) (by linarith) 2).trans hw)
    rw [P.HH_succ h0 hj, nq_succ _ _ i (prod_pos fun k _ => (hM_bounds P.hm (by omega)).1).le]
    have n0 := hMnq_pos P.hm h0 i
    have H0 := P.HH_pos h0 (i := i) (by omega)
    have R0 := (cf_bounds (h := hM m) h0 (n := i) fun k hk _ =>
      ⟨(hM_bounds P.hm hk).1.le, (hM_bounds P.hm hk).2⟩).1
    have F0 : 0 < cf (hM m) θ i / √(hM m (i + 1)) :=
      div_pos (by linarith) (Real.sqrt_pos.2 (hM_bounds P.hm (by omega)).1)
    set H := HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r i θ
    set n := nq (hM m) θ i
    set F := cf (hM m) θ i / √(hM m (i + 1))
    set G := cf (hL m L) θ i / √(hL m L (i + 1)) *
      (√(vL ((a + 1 : ℕ) : ℝ) L (j + 1)) / cf (vL ((a + 1 : ℕ) : ℝ) L) θ j)
    set c := C / q
    set c' := C' / q
    have G0 : 0 ≤ G := le_trans (mul_nonneg (by linarith) F0.le) f1
    have nF : 0 < n * F := mul_pos n0 F0
    push_cast
    constructor
    · rcases le_total 0 (1 - (i : ℝ) * c') with h | h
      · have a1 : (1 - (i : ℝ) * c') * n * ((1 - 3 * c) * F) ≤ H * G :=
          mul_le_mul i1 f1 (mul_nonneg (by linarith) F0.le) H0.le
        refine le_trans ?_ a1
        rw [show (1 - (i : ℝ) * c') * n * ((1 - 3 * c) * F) =
          ((1 - (i : ℝ) * c') * (1 - 3 * c)) * (n * F) by ring]
        refine mul_le_mul_of_nonneg_right ?_ nF.le
        have : 0 ≤ (i : ℝ) * c' * (3 * c) := by
          have : 0 ≤ c' := by linarith
          positivity
        linarith
      · refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ nF.le) (mul_nonneg H0.le G0)
        linarith
    · have a1 : H * G ≤ (Real.exp (i * c') * n) * ((1 + (D ^ 2 + 2 * D + 2 * D ^ 3) / q) * F) :=
        mul_le_mul i2 f2 G0 (by positivity)
      refine a1.trans ?_
      rw [show ((i : ℝ) + 1) * c' = i * c' + c' by ring, Real.exp_add,
        show Real.exp (i * c') * n * ((1 + (D ^ 2 + 2 * D + 2 * D ^ 3) / q) * F) =
          Real.exp (i * c') * (1 + (D ^ 2 + 2 * D + 2 * D ^ 3) / q) * (n * F) by ring]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) nF.le
      linarith [Real.add_one_le_exp c']

theorem TM_eq (K i : ℕ) :
    ∫ s in (0 : ℝ)..1, nq (hM (K + 1)) (s ^ 2) i * (1 - s ^ 2) ^ K = TM K i := by
  unfold TM nq
  rw [← intervalIntegral.integral_div]
  congr 1; funext s; ring

theorem TT_window {K : ℕ} (P : Par (K + 1) e K₀ a r L)
    {D C C' q : ℝ} (hD : 1 ≤ D) (hC : C = 4 * D + 4 * e + 2 * (K + 1 : ℕ))
    (hC' : C' = D ^ 2 + 2 * D + 2 * D ^ 3 + 3 * C) (q2 : q ^ 2 = L) (q1 : 3 * C ≤ q)
    {i : ℕ} (hi : i ≤ r) (hw : ((i : ℝ) + 1 + (K + 1 : ℕ) + K₀) ^ 2 ≤ D * L) :
      (1 - i * (C' / q)) * TM K i ≤ TT (hL (K + 1) L) (vL ((a + 1 : ℕ) : ℝ) L) K r i ∧
      TT (hL (K + 1) L) (vL ((a + 1 : ℕ) : ℝ) L) K r i ≤ Real.exp (i * (C' / q)) * TM K i := by
  have w := fun s (hs : s ∈ Set.Icc (0 : ℝ) 1) =>
    P.HH_window (sq_nonneg s) (w_nonneg hs K).2 hD hC hC' q2 q1 i hi hw
  rw [← TM_eq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  constructor
  · refine intervalIntegral.integral_mono_on zero_le_one ((HM_int P.hm K i).const_mul _)
      (P.TT_int K hi) fun s hs => ?_
    have := mul_le_mul_of_nonneg_right (w s hs).1 (w_nonneg hs K).1
    rwa [mul_assoc] at this
  · refine intervalIntegral.integral_mono_on zero_le_one (P.TT_int K hi)
      ((HM_int P.hm K i).const_mul _) fun s hs => ?_
    have := mul_le_mul_of_nonneg_right (w s hs).2 (w_nonneg hs K).1
    rwa [mul_assoc] at this

/-! ### Invariance -/

theorem hlink (P : Par m e K₀ a r L) {b : ℕ} (hb : b = a + 2 * e) : ∀ k < r,
    ((normOP (nodes b) (rayW b m) (k + 1) / normOP (nodes b) (rayW b m) k : ℚ) : ℝ) =
      hL m L (k + 1) * (L / 2) ^ 2 := by
  intro k hk
  have he := P.he
  have hr := P.hr
  rw [linkAt (by omega : 1 ≤ b) m k (by omega), linkU]
  have L0 := P.Lpos.2
  have e1 : L = b + 1 + m := by rw [P.eL, hb]; push_cast; ring
  have h3 : (4 * (((k + 1 : ℕ) : ℝ) + m) ^ 2 - 1) = (2 * k + 2 * m + 1) * (2 * k + 2 * m + 3) := by
    push_cast; ring
  unfold hL hM
  rw [h3]
  push_cast
  field_simp
  rw [e1]; ring

theorem vlink (P : Par m e K₀ a r L) : ∀ k < r,
    ((normOP (nodes a) (rayZ a) (k + 1) / normOP (nodes a) (rayZ a) k : ℚ) : ℝ) =
      vL ((a + 1 : ℕ) : ℝ) L (k + 1) * (L / 2) ^ 2 := by
  intro k hk
  have hr := P.hr
  rw [link_rayZ a (by omega : k ≤ a)]
  have L0 := P.Lpos.2
  unfold vL
  push_cast
  field_simp; ring

/-- An orthonormal polynomial beyond the grid. -/
theorem ortho_value {N : Finset ℤ} {W : ℤ → ℚ} {h : ℕ → ℝ} {s : ℝ} (L0 : 0 < L) (hs : 0 < s) {M : ℕ}
    (hN : ∀ k < M, 0 < normOP N W k) (hn0 : 0 < normOP N W 0)
    (hh : ∀ k, 1 ≤ k → k ≤ M → 0 ≤ h k ∧ h k ≤ 1)
    (hl : ∀ k < M, ((normOP N W (k + 1) / normOP N W k : ℚ) : ℝ) = h (k + 1) * (L / 2) ^ 2) {n : ℕ}
    (hn : n ≤ M) : aeval (L / 2 * (s + 1 / s)) (opPoly N W n) / √((normOP N W n : ℚ) : ℝ) =
      nq h (s ^ 2) n / √((normOP N W 0 : ℚ) : ℝ) / s ^ n := by
  have e1 := cp_eval L0 hs hh hl n (by omega)
  have e2 := norm_prod (fun k hk => (hN k hk).ne') hl n hn
  have h0 : (0 : ℝ) < ((normOP N W 0 : ℚ) : ℝ) := by exact_mod_cast hn0
  have hp : 0 ≤ ∏ k ∈ range n, h (k + 1) := prod_nonneg fun k hk => by
    rw [mem_range] at hk; exact (hh _ (by omega) (by omega)).1
  rw [e2, Real.sqrt_mul (by positivity), Real.sqrt_mul h0.le, Real.sqrt_sq (by positivity), nq, ← e1]
  have q0 := (Real.sqrt_pos.2 h0).ne'
  generalize √(∏ k ∈ range n, h (k + 1)) = S
  generalize √((normOP N W 0 : ℚ) : ℝ) = S0 at *
  rw [div_pow L 2 n, div_pow (2 * s) L n, mul_pow]
  field_simp

/-- **The functional has the same value on all representations.** -/
theorem invariant (P : Par m e K₀ a r L) (K : ℕ) {x y : ℕ → ℝ}
    (hx : Represents (a + 2 * e) m a r x) (hy : Represents (a + 2 * e) m a r y) :
    ∑ i ∈ range (r + 1), x i * TT (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) K r i =
      ∑ i ∈ range (r + 1), y i * TT (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) K r i := by
  have hr := P.hr
  have he := P.he
  have L0 := P.Lpos.2
  have hE := evenW_rayW (a + 2 * e) m
  have hF : EvenW (nodes a) (rayZ a) := by
    have := evenW_restWeight (a := a) (b := a + 2 * e) (by omega) m m
    have h : restWeight (a + 2 * e) m a m = rayZ a := by funext y; exact restWeight_self ..
    rwa [h] at this
  have hEp : ∀ k ≤ r, 0 < normOP (nodes (a + 2 * e)) (rayW (a + 2 * e) m) k := fun k hk =>
    hE.norm_pos (by rw [card_nodes]; omega)
  have hFp : ∀ k ≤ r, 0 < normOP (nodes a) (rayZ a) k := fun k hk =>
    hF.norm_pos (by rw [card_nodes]; omega)
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have e1 : ∀ i ∈ range (r + 1), x i * TT (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) K r i -
      y i * TT (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) K r i =
      ∫ s in (0 : ℝ)..1, (x i - y i) *
        (HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r i (s ^ 2) * (1 - s ^ 2) ^ K) := fun i _ => by
    rw [intervalIntegral.integral_const_mul]; unfold TT; ring
  rw [sum_congr rfl e1, ← intervalIntegral.integral_finsetSum fun i hi =>
    (P.TT_int K (by rw [mem_range] at hi; omega)).const_mul _]
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_).trans
    (MeasureTheory.integral_zero _ _)
  have hs0 : 0 < s := hs.1
  have key := represents_values hr hx hy (L / 2 * (s + 1 / s))
  have e2 : ∑ i ∈ range (r + 1), (x i - y i) *
      (HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r i (s ^ 2) * (1 - s ^ 2) ^ K) =
      (∑ i ∈ range (r + 1), (x i - y i) *
      (aeval (L / 2 * (s + 1 / s)) (opPoly (nodes (a + 2 * e)) (rayW (a + 2 * e) m) i) /
        √((normOP (nodes (a + 2 * e)) (rayW (a + 2 * e) m) i : ℚ) : ℝ)) *
      (aeval (L / 2 * (s + 1 / s)) (opPoly (nodes a) (rayZ a) (r - i)) /
        √((normOP (nodes a) (rayZ a) (r - i) : ℚ) : ℝ))) *
      (√((normOP (nodes (a + 2 * e)) (rayW (a + 2 * e) m) 0 : ℚ) : ℝ) *
        √((normOP (nodes a) (rayZ a) 0 : ℚ) : ℝ) * s ^ r /
          nq (vL ((a + 1 : ℕ) : ℝ) L) (s ^ 2) r * (1 - s ^ 2) ^ K) := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ r := by rw [mem_range] at hi; omega
    rw [ortho_value L0 hs0 (M := r) (fun k hk => hEp k hk.le) (hEp 0 (by omega))
      (fun k h1 h2 => ⟨(P.hb h1 h2).1.le, (P.hb h1 h2).2.2⟩) (P.hlink rfl) hi',
      ortho_value L0 hs0 (M := r) (fun k hk => hFp k hk.le) (hFp 0 (by omega))
      (fun k _ h2 => P.vb h2) P.vlink (Nat.sub_le r i)]
    have q1 := (Real.sqrt_pos.2 (by exact_mod_cast hEp 0 (by omega) :
      (0 : ℝ) < ((normOP (nodes (a + 2 * e)) (rayW (a + 2 * e) m) 0 : ℚ) : ℝ))).ne'
    have q2 := (Real.sqrt_pos.2 (by exact_mod_cast hFp 0 (by omega) :
      (0 : ℝ) < ((normOP (nodes a) (rayZ a) 0 : ℚ) : ℝ))).ne'
    have q3 := (P.vnq (sq_nonneg s) (i := r) le_rfl).ne'
    have e3 : s ^ r = s ^ i * s ^ (r - i) := by rw [← pow_add]; congr 1; omega
    unfold HH
    rw [e3]
    field_simp
  rw [e2, key, zero_mul]

end Par

end

end SharpSlope

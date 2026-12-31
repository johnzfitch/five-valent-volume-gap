/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 5: every weak limit of bounded weighted arrays that
solve the trace equation up to `o(1)` at each exterior point is feasible on the disk.
-/
import LowerDegrees.LimitTarget
import LowerDegrees.FirstOutside
import LowerDegrees.FirstLocal

namespace LowerDegrees

open Finset Filter Topology

/-- A sequence of parameters with `N → ∞`. -/
structure LimitSeq (m : ℕ) (b a r : ℕ → ℕ) : Prop where
  hab : ∀ n, a n + 2 ≤ b n
  hpar : ∀ n, a n % 2 = b n % 2
  hr : ∀ n, r n ≤ a n
  hN : Tendsto (fun n => layerScale (b n) m (a n) (r n)) atTop atTop

section
variable {m : ℕ} {b a r : ℕ → ℕ}

theorem LimitSeq.comp (h : LimitSeq m b a r) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    LimitSeq m (b ∘ φ) (a ∘ φ) (r ∘ φ) :=
  ⟨fun _ => h.hab _, fun _ => h.hpar _, fun _ => h.hr _, h.hN.comp hφ.tendsto_atTop⟩

/-- `1/N`. -/
noncomputable def limitρ (m : ℕ) (b a r : ℕ → ℕ) (n : ℕ) : ℝ := firstDen (b n) m (a n) (r n) / b n

theorem LimitSeq.ρ_eq (_h : LimitSeq m b a r) (n : ℕ) :
    limitρ m b a r n = (layerScale (b n) m (a n) (r n))⁻¹ := by
  rw [firstScale_eq, inv_div]; rfl

theorem LimitSeq.ρ_pos (h : LimitSeq m b a r) (n : ℕ) : 0 < limitρ m b a r n := by
  rw [h.ρ_eq]; exact inv_pos.2 (firstScale_pos (h.hab n) _)

theorem LimitSeq.ρ_lim (h : LimitSeq m b a r) : Tendsto (limitρ m b a r) atTop (𝓝 0) := by
  have := tendsto_inv_atTop_zero.comp h.hN
  exact this.congr fun n => (h.ρ_eq n).symm

theorem LimitSeq.b_inv (h : LimitSeq m b a r) (n : ℕ) : 1 / (b n : ℝ) ≤ limitρ m b a r n ^ 2 := by
  have N0 := firstScale_pos (m := m) (h.hab n) (r n)
  rw [h.ρ_eq, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (firstScale_sq (h.hab n) _)

theorem LimitSeq.r_lim (h : LimitSeq m b a r) : Tendsto r atTop atTop := by
  rw [tendsto_atTop]
  intro K
  filter_upwards [h.hN.eventually_ge_atTop (2 * ((K : ℝ) + 1))] with n hn
  have := hn.trans (firstScale_succ (m := m) (h.hab n) (r n))
  have : (K : ℝ) ≤ r n := by linarith
  exact_mod_cast this

/-- One step down in the vertical degree. -/
theorem limit_Qstep (hm : 1 ≤ m) (h : LimitSeq m b a r) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (t : ℕ) :
    Tendsto (fun n => fstQo (b n) m (a n) s (r n - (t + 1)) / fstQo (b n) m (a n) s (r n - t)) atTop (𝓝 s) := by
  have hρ := h.ρ_lim
  have U0 : Tendsto (fun n => fstU (b n) m (a n) (r n - t)) atTop (𝓝 0) := by
    have up : Tendsto (fun n => 3 * limitρ m b a r n ^ 2 + 8 * (t : ℝ) ^ 2 * (limitρ m b a r n ^ 2) ^ 2) atTop (𝓝 0) := by
      have := ((hρ.pow 2).const_mul 3).add (((hρ.pow 2).pow 2).const_mul (8 * (t : ℝ) ^ 2))
      simpa using this
    refine squeeze_zero' ?_ ?_ up
    · exact Eventually.of_forall fun n => (fstU_bounds (h.hab n) (by have := h.hr n; omega)).1
    · filter_upwards [h.r_lim.eventually_ge_atTop t] with n hn
      refine (fstU_near hm (h.hab n) hn).trans ?_
      have q := h.b_inv n
      have q0 : 0 ≤ 1 / (b n : ℝ) := by positivity
      have e : 8 * (t : ℝ) ^ 2 / (b n : ℝ) ^ 2 = 8 * (t : ℝ) ^ 2 * (1 / (b n : ℝ)) ^ 2 := by rw [one_div_pow]; ring
      rw [e]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0 q 2) (by positivity))
  have Y0 : Tendsto (fun n => fstY (b n) m (a n) s (r n - (t + 1))) atTop (𝓝 (1 / s)) := by
    have up : Tendsto (fun n => 1 / s + (3 * limitρ m b a r n + 16 * limitρ m b a r n *
        ((t + 1 : ℕ) * limitρ m b a r n + 4) ^ 2)) atTop (𝓝 (1 / s)) := by
      have := ((hρ.const_mul 3).add ((hρ.const_mul 16).mul (((hρ.const_mul ((t + 1 : ℕ) : ℝ)).add_const 4).pow 2))).const_add (1 / s)
      simpa using this
    have lt : ∀ᶠ n in atTop, limitρ m b a r n ≤ 1 - s ^ 2 := hρ.eventually_le_const (by nlinarith)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
    · exact Eventually.of_forall fun n => fstY_low (h.hab n) h0 h1.le (by have := h.hr n; omega)
    · filter_upwards [h.r_lim.eventually_ge_atTop (t + 1), lt] with n hn hl
      refine (fstY_near hm (h.hab n) (h.hr n) h0 h1 hl (by omega)).trans ?_
      rw [show r n - (r n - (t + 1)) = t + 1 by omega]
      have q := h.b_inv n
      have p := h.ρ_pos n
      unfold fstΦ
      change 1 / s + (3 * limitρ m b a r n + 16 * (1 / limitρ m b a r n) * (((t + 1 : ℕ) : ℝ) + 4 / limitρ m b a r n) ^ 2 /
        (b n : ℝ) ^ 2) ≤ _
      have e : 16 * (1 / limitρ m b a r n) * (((t + 1 : ℕ) : ℝ) + 4 / limitρ m b a r n) ^ 2 / (b n : ℝ) ^ 2 =
          16 * (1 / limitρ m b a r n) * (((t + 1 : ℕ) : ℝ) + 4 / limitρ m b a r n) ^ 2 * (1 / (b n : ℝ)) ^ 2 := by
        rw [one_div_pow]; ring
      rw [e]
      have : 16 * limitρ m b a r n * (((t + 1 : ℕ) : ℝ) * limitρ m b a r n + 4) ^ 2 =
          16 * (1 / limitρ m b a r n) * (((t + 1 : ℕ) : ℝ) + 4 / limitρ m b a r n) ^ 2 * (limitρ m b a r n ^ 2) ^ 2 := by
        field_simp
      rw [this]
      gcongr
  have lim : Tendsto (fun n => √(1 - fstU (b n) m (a n) (r n - t)) / fstY (b n) m (a n) s (r n - (t + 1))) atTop (𝓝 s) := by
    have := ((U0.const_sub 1).sqrt).div Y0 (by positivity)
    rw [sub_zero, Real.sqrt_one, one_div_one_div] at this
    exact this
  refine lim.congr' ?_
  filter_upwards [h.r_lim.eventually_ge_atTop (t + 1)] with n hn
  have hr := h.hr n
  have e := (fstQo_step (m := m) (h.hab n) h0 h1.le (r n - (t + 1))).2 (by omega)
  have q := (fstQo_step (m := m) (h.hab n) h0 h1.le (r n - (t + 1))).1 (by omega)
  have q' := (fstQo_step (m := m) (h.hab n) h0 h1.le (r n - t)).1 (by omega)
  rw [show r n - (t + 1) + 1 = r n - t by omega] at e
  rw [e] at q' ⊢
  have y := lt_of_lt_of_le (by positivity) (fstY_low (m := m) (h.hab n) h0 h1.le (by omega : r n - (t + 1) ≤ a n + 1))
  have z : √(1 - fstU (b n) m (a n) (r n - t)) ≠ 0 := by
    intro hz; rw [hz, div_zero, mul_zero] at q'; exact lt_irrefl _ q'
  field_simp

theorem limit_Qratio (hm : 1 ≤ m) (h : LimitSeq m b a r) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (t k : ℕ) :
    Tendsto (fun n => fstQo (b n) m (a n) s (r n - (t + k)) / fstQo (b n) m (a n) s (r n - t)) atTop (𝓝 (s ^ k)) := by
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr fun n => ?_
    have q := (fstQo_step (m := m) (h.hab n) h0 h1.le (r n - t)).1 (by have := h.hr n; omega)
    rw [add_zero, pow_zero, div_self q.ne']
  | succ k ih =>
    rw [pow_succ]
    refine (ih.mul (limit_Qstep hm h h0 h1 (t + k))).congr fun n => ?_
    have q := (fstQo_step (m := m) (h.hab n) h0 h1.le (r n - (t + k))).1 (by have := h.hr n; omega)
    rw [← add_assoc, div_mul_div_comm, mul_comm (fstQo _ _ _ _ (r n - t)), mul_div_mul_left _ _ q.ne']

theorem limit_Ho {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (i : ℕ) : fstHo m s i = limitP m i (s ^ 2) := by
  rw [fstHo_eq hm h0 h1, ← limit_diskC_fst hm, limitP, fstG, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [limitH, ite_eq_left (by have := mem_range.1 hj; omega), limit_diskD_fst, limit_diskD_fst, pow_mul]; ring

theorem limit_split (h : LimitSeq m b a r) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (n i l : ℕ) :
    fstHl (b n) m (a n) (r n) s i l = fstHl (b n) m (a n) (r n) s i 0 *
      (fstQo (b n) m (a n) s (r n - (i + 2 * l)) / fstQo (b n) m (a n) s (r n - i)) := by
  have q := (fstQo_step (m := m) (h.hab n) h0 h1 (r n - i)).1 (by have := h.hr n; omega)
  unfold fstHl
  rw [mul_zero, Nat.sub_zero, Nat.sub_sub]
  field_simp

/-- `H_{i,l} → ℋ_i(z) z^l`, `z = s²`. -/
theorem limit_H (hm : 1 ≤ m) (h : LimitSeq m b a r) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (i l : ℕ) :
    Tendsto (fun n => fstHl (b n) m (a n) (r n) s i l) atTop (𝓝 (limitP m i (s ^ 2) * (s ^ 2) ^ l)) := by
  have hρ := h.ρ_lim
  have T0 : Tendsto (fun n => fstHl (b n) m (a n) (r n) s i 0) atTop (𝓝 (limitP m i (s ^ 2))) := by
    obtain ⟨C, hC, H⟩ := fst_local hm
    have e1 : Tendsto (fun n => (1 - C * (limitρ m b a r n * i)) * fstHo m s i) atTop (𝓝 (fstHo m s i)) := by
      have := (((hρ.mul_const (i : ℝ)).const_mul C).const_sub 1).mul_const (fstHo m s i)
      simpa using this
    have e2 : Tendsto (fun n => (1 + C * (limitρ m b a r n * i)) * fstHo m s i) atTop (𝓝 (fstHo m s i)) := by
      have := (((hρ.mul_const (i : ℝ)).const_mul C).const_add 1).mul_const (fstHo m s i)
      simpa using this
    rw [← limit_Ho hm h0 h1.le]
    have c1 : ∀ᶠ n in atTop, C * limitρ m b a r n ≤ 1 := by
      have := hρ.const_mul C; rw [mul_zero] at this; exact this.eventually_le_const zero_lt_one
    have c2 : ∀ᶠ n in atTop, limitρ m b a r n * i ≤ 1 := by
      have := hρ.mul_const (i : ℝ); rw [zero_mul] at this; exact this.eventually_le_const zero_lt_one
    have c3 : ∀ᶠ n in atTop, limitρ m b a r n ≤ 1 - s ^ 2 := hρ.eventually_le_const (by nlinarith)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' e1 e2 ?_ ?_
    · filter_upwards [c1, c2, c3, h.r_lim.eventually_ge_atTop i] with n h2 h3 h4 h5
      rw [fstHl_zero hm (h.hab n) (h.hr n) h0 h1.le h5]
      exact (H _ _ _ i s (h.hab n) (h.hr n) h0 h1 h2 h4 h5 h3).1
    · filter_upwards [c1, c2, c3, h.r_lim.eventually_ge_atTop i] with n h2 h3 h4 h5
      rw [fstHl_zero hm (h.hab n) (h.hr n) h0 h1.le h5]
      exact (H _ _ _ i s (h.hab n) (h.hr n) h0 h1 h2 h4 h5 h3).2
  rw [← pow_mul]
  exact (T0.mul (limit_Qratio hm h h0 h1 i (2 * l))).congr fun n => (limit_split h h0 h1.le n i l).symm

/-- The majorant `H_{i,l} ≤ C_s z^l`. -/
theorem limit_H_bound (hm : 1 ≤ m) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ b a r : ℕ → ℕ, LimitSeq m b a r → ∀ n, limitρ m b a r n ≤ 1 - s ^ 2 → ∀ i l, i + 2 * l ≤ r n →
      0 ≤ fstHl (b n) m (a n) (r n) s i l ∧ fstHl (b n) m (a n) (r n) s i l ≤ C * (s ^ 2) ^ l := by
  obtain ⟨C, hC, HP⟩ := limitP_bound hm (sq_nonneg s) (by nlinarith : s ^ 2 < 1)
  refine ⟨Real.exp 1 * C, by positivity, fun b a r h n hn i l hi => ?_⟩
  have hr := h.hr n
  refine ⟨(fstHl_bounds hm (h.hab n) hr h0 h1.le hi).1, ?_⟩
  have dn : ∀ k, i + k ≤ r n → fstQo (b n) m (a n) s (r n - (i + k)) ≤ s ^ k * fstQo (b n) m (a n) s (r n - i) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have e := (fstQo_step (m := m) (h.hab n) h0 h1.le (r n - (i + (k + 1)))).2 (by omega)
      have q := (fstQo_step (m := m) (h.hab n) h0 h1.le (r n - (i + (k + 1)))).1 (by omega)
      have q' := (fstQo_step (m := m) (h.hab n) h0 h1.le (r n - (i + (k + 1)) + 1)).1 (by omega)
      have y := fstY_low (m := m) (h.hab n) h0 h1.le (by omega : r n - (i + (k + 1)) ≤ a n + 1)
      have U := fstU_bounds (m := m) (h.hab n) (by omega : r n - (i + (k + 1)) + 1 ≤ a n + 1)
      have z1 : √(1 - fstU (b n) m (a n) (r n - (i + (k + 1)) + 1)) ≤ 1 := Real.sqrt_le_one.2 (by linarith [U.1])
      have z0 : 0 < √(1 - fstU (b n) m (a n) (r n - (i + (k + 1)) + 1)) := by
        refine (Real.sqrt_nonneg _).lt_of_ne fun hz => ?_
        rw [e, ← hz, div_zero, mul_zero] at q'; exact lt_irrefl _ q'
      have st : fstQo (b n) m (a n) s (r n - (i + (k + 1))) ≤ s * fstQo (b n) m (a n) s (r n - (i + k)) := by
        rw [show r n - (i + k) = r n - (i + (k + 1)) + 1 by omega, e]
        have : 1 / s ≤ fstY (b n) m (a n) s (r n - (i + (k + 1))) /
            √(1 - fstU (b n) m (a n) (r n - (i + (k + 1)) + 1)) := by
          refine y.trans ?_
          rw [le_div_iff₀ z0]
          exact mul_le_of_le_one_right (le_trans (by positivity) y) z1
        calc _ = s * (fstQo (b n) m (a n) s (r n - (i + (k + 1))) * (1 / s)) := by field_simp
          _ ≤ _ := by gcongr
      calc _ ≤ s * (s ^ k * fstQo (b n) m (a n) s (r n - i)) := st.trans (mul_le_mul_of_nonneg_left (ih (by omega)) h0.le)
        _ = _ := by rw [pow_succ]; ring
  rw [limit_split h h0 h1.le]
  have q := (fstQo_step (m := m) (h.hab n) h0 h1.le (r n - i)).1 (by omega)
  have b1 : fstHl (b n) m (a n) (r n) s i 0 ≤ Real.exp 1 * C := by
    rw [fstHl_zero hm (h.hab n) hr h0 h1.le (by omega)]
    refine (fst_compare hm (h.hab n) hr h0 h1 hn (by omega)).trans ?_
    rw [limit_Ho hm h0 h1.le]
    exact mul_le_mul_of_nonneg_left (HP i (i + 1)) (Real.exp_pos 1).le
  have q2 := (fstQo_step (m := m) (h.hab n) h0 h1.le (r n - (i + 2 * l))).1 (by omega)
  refine mul_le_mul b1 ?_ (div_nonneg q2.le q.le) (by positivity)
  rw [div_le_iff₀ q, ← pow_mul]
  exact dn (2 * l) hi

/-- **(5.3)**, the limit of the target. -/
theorem limit_rhs (hm : 1 ≤ m) (h : LimitSeq m b a r) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    Tendsto (fun n => ∑ i ∈ range (r n + 1), SharpSlope.transfer (b n) m (a n) (r n) m i *
      fstHl (b n) m (a n) (r n) s i 0) atTop (𝓝 (2 ^ m * √(diskM m) / (1 - s ^ 2) ^ m)) := by
  obtain ⟨M, ε, hM, hε, -, H⟩ := first_transfer m m le_rfl
  obtain ⟨C, hC, HB⟩ := limit_H_bound hm h0 h1
  have s2 : s ^ 2 < 1 := by nlinarith
  rw [← (limit_target hm (sq_nonneg s) s2).tsum_eq]
  have T := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun n i => if i ≤ r n then SharpSlope.transfer (b n) m (a n) (r n) m i * fstHl (b n) m (a n) (r n) s i 0 else 0)
    (g := fun i => firstO m i * limitP m i (s ^ 2)) (bound := fun i => M * C * (firstP i * (1 / ((i : ℝ) + 1))))
    ((summable_of_sum_range_le (c := 3) (fun k => by have := firstP_pos k; positivity) firstP_sum_three).mul_left _)
    (fun i => ?_) ?_
  · refine T.congr fun n => ?_
    rw [tsum_eq_sum (s := range (r n + 1)) fun i hi => ite_eq_right (by have := mem_range.not.1 hi; omega)]
    exact sum_congr rfl fun i hi => ite_eq_left (by have := mem_range.1 hi; omega)
  · have t1 : Tendsto (fun n => SharpSlope.transfer (b n) m (a n) (r n) m i) atTop (𝓝 (firstO m i)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have := h.ρ_lim.const_mul (M * firstP i)
      rw [mul_zero] at this
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ this
      filter_upwards [h.r_lim.eventually_ge_atTop i] with n hn
      exact (H _ _ _ (h.hab n) (h.hr n)).2 i hn
    have := t1.mul (limit_H hm h h0 h1 i 0)
    rw [pow_zero, mul_one] at this
    refine this.congr' ?_
    filter_upwards [h.r_lim.eventually_ge_atTop i] with n hn
    exact (ite_eq_left hn).symm
  · filter_upwards [h.ρ_lim.eventually_le_const (by linarith : (0 : ℝ) < 1 - s ^ 2)] with n hn i
    split_ifs with hi
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have b1 := HB b a r h n hn i 0 (by omega)
      rw [pow_zero, mul_one] at b1
      have b2 := (H _ _ _ (h.hab n) (h.hr n)).1 i hi
      have p := firstP_pos i
      have ex : Real.exp (-(ε * (firstDen (b n) m (a n) (r n) / b n) * (i + 1))) ≤ 1 :=
        Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := h.ρ_pos n; unfold limitρ at this; positivity))
      rw [abs_of_nonneg b1.1]
      calc _ ≤ M * (firstP i * (1 / ((i : ℝ) + 1))) * 1 * C :=
            mul_le_mul (b2.trans (mul_le_mul_of_nonneg_left ex (by positivity))) b1.2 b1.1 (by positivity)
        _ = _ := by ring
    · rw [norm_zero]; have := firstP_pos i; positivity

end

/-! ### Weak convergence of arrays -/

theorem limit_bounded_limit {g : ℕ → ℕ × ℕ → ℝ} {g' : ℕ × ℕ → ℝ} {K : ℝ} (hg : ∀ n, Summable fun p => g n p ^ 2)
    (hK : ∀ n, ∑' p, g n p ^ 2 ≤ K) (hl : ∀ p, Tendsto (fun n => g n p) atTop (𝓝 (g' p))) :
    Summable (fun p => g' p ^ 2) ∧ ∑' p, g' p ^ 2 ≤ K := by
  have B : ∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, g' p ^ 2 ≤ K := fun F =>
    le_of_tendsto' (tendsto_finsetSum F fun p _ => (hl p).pow 2) fun n =>
      ((hg n).sum_le_tsum F fun _ _ => sq_nonneg _).trans (hK n)
  exact ⟨summable_of_sum_le (fun _ => sq_nonneg _) B, Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) B⟩

theorem limit_pair {x : ℕ → ℕ × ℕ → ℝ} {K : ℝ} (hx : ∀ n, Summable fun p => x n p ^ 2)
    (hK : ∀ n, ∑' p, x n p ^ 2 ≤ K) (hl : ∀ p, Tendsto (fun n => x n p) atTop (𝓝 0)) {T : ℕ × ℕ → ℝ}
    (hT : Summable fun p => T p ^ 2) : Tendsto (fun n => ∑' p, x n p * T p) atTop (𝓝 0) := by
  have K0 : 0 ≤ K := (tsum_nonneg fun _ => sq_nonneg _).trans (hK 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (2 * (K + 1)) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have dom : ∀ n p, max 0 (|x n p * T p| - δ * x n p ^ 2) ≤ 1 / (4 * δ) * T p ^ 2 := by
    intro n p
    refine max_le (by positivity) ?_
    rw [abs_mul, ← sq_abs (x n p), ← sq_abs (T p)]
    have : 0 ≤ (2 * δ * |x n p| - |T p|) ^ 2 := sq_nonneg _
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith
  have S := hT.mul_left (1 / (4 * δ))
  have L := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ : ℕ × ℕ => (0 : ℝ)) S
    (f := fun n p => max 0 (|x n p * T p| - δ * x n p ^ 2)) (fun p => ?_)
    (Eventually.of_forall fun n p => by rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]; exact dom n p)
  · rw [tsum_zero, Metric.tendsto_atTop] at L
    obtain ⟨n₀, hn₀⟩ := L (ε / 2) (by positivity)
    refine ⟨n₀, fun n hn => ?_⟩
    have l := hn₀ n hn
    rw [Real.dist_0_eq_abs] at l ⊢
    have s1 : Summable fun p => max 0 (|x n p * T p| - δ * x n p ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => le_max_left _ _) (dom n) S
    have s2 := (Disk.summable_mul_of_sq (hx n) hT).abs
    have a1 : |∑' p, x n p * T p| ≤ ∑' p, |x n p * T p| := by
      have := norm_tsum_le_tsum_norm (f := fun p => x n p * T p) s2
      simpa only [Real.norm_eq_abs] using this
    have a2 : ∑' p, |x n p * T p| ≤ ∑' p, (max 0 (|x n p * T p| - δ * x n p ^ 2) + δ * x n p ^ 2) :=
      s2.tsum_le_tsum (fun p => by linarith [le_max_right 0 (|x n p * T p| - δ * x n p ^ 2)]) (s1.add ((hx n).mul_left δ))
    rw [s1.tsum_add ((hx n).mul_left δ), tsum_mul_left] at a2
    have a3 : δ * ∑' p, x n p ^ 2 ≤ ε / 2 := by
      calc _ ≤ δ * (K + 1) := by gcongr; linarith [hK n]
        _ = _ := by rw [hδ]; field_simp
    linarith [le_abs_self (∑' p, max 0 (|x n p * T p| - δ * x n p ^ 2))]
  · have := (((hl p).mul_const (T p)).abs.sub (((hl p).pow 2).const_mul δ))
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).max this

/-- Strongly convergent tests against bounded arrays that converge entry by entry. -/
theorem limit_pair_strong {g : ℕ → ℕ × ℕ → ℝ} {g' : ℕ × ℕ → ℝ} {K : ℝ} (hg : ∀ n, Summable fun p => g n p ^ 2)
    (hK : ∀ n, ∑' p, g n p ^ 2 ≤ K) (hl : ∀ p, Tendsto (fun n => g n p) atTop (𝓝 (g' p)))
    {T : ℕ → ℕ × ℕ → ℝ} {T' D : ℕ × ℕ → ℝ} (hD : Summable fun p => D p ^ 2) (hT : ∀ n p, |T n p| ≤ D p)
    (hTl : ∀ p, Tendsto (fun n => T n p) atTop (𝓝 (T' p))) :
    Tendsto (fun n => ∑' p, g n p * T n p) atTop (𝓝 (∑' p, g' p * T' p)) := by
  have hT' : ∀ p, |T' p| ≤ D p := fun p => le_of_tendsto' (hTl p).abs fun n => hT n p
  have D0 : ∀ p, 0 ≤ D p := fun p => (abs_nonneg _).trans (hT 0 p)
  have sT' : Summable fun p => T' p ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => sq_le_sq' (abs_le.1 (hT' p)).1 (abs_le.1 (hT' p)).2) hD
  have sT : ∀ n, Summable fun p => T n p ^ 2 := fun n =>
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => sq_le_sq' (abs_le.1 (hT n p)).1 (abs_le.1 (hT n p)).2) hD
  obtain ⟨sg', hKg'⟩ := limit_bounded_limit hg hK hl
  have sub : ∀ {u v : ℕ × ℕ → ℝ}, Summable (fun p => u p ^ 2) → Summable (fun p => v p ^ 2) →
      Summable (fun p => (u p - v p) ^ 2) := fun {u v} hu hv => by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) ((hu.add hv).mul_left 2)
    nlinarith [sq_nonneg (u p + v p)]
  -- the arrays against the limit test
  have p1 := limit_pair (x := fun n p => g n p - g' p) (K := 4 * K) (fun n => sub (hg n) sg') (fun n => ?_)
    (fun p => by simpa using (hl p).sub_const (g' p)) sT'
  · -- the difference of the tests
    have dT : Tendsto (fun n => ∑' p, (T n p - T' p) ^ 2) atTop (𝓝 0) := by
      have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ : ℕ × ℕ => (0 : ℝ)) (hD.mul_left 4)
        (f := fun n p => (T n p - T' p) ^ 2) (fun p => by simpa using ((hTl p).sub_const (T' p)).pow 2)
        (Eventually.of_forall fun n p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have : |T n p - T' p| ≤ 2 * D p := (abs_sub _ _).trans (by linarith [hT n p, hT' p])
          calc _ = |T n p - T' p| ^ 2 := (sq_abs _).symm
            _ ≤ (2 * D p) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
            _ = _ := by ring)
      simpa using this
    have p2 : Tendsto (fun n => ∑' p, g n p * (T n p - T' p)) atTop (𝓝 0) := by
      have q := (dT.const_mul K).sqrt
      rw [mul_zero, Real.sqrt_zero] at q
      refine squeeze_zero_norm (fun n => ?_) q
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ((limit_cs (hg n) (sub (sT n) sT')).trans ?_)
      exact mul_le_mul_of_nonneg_right (hK n) (tsum_nonneg fun _ => sq_nonneg _)
    have := (p1.add p2).add_const (∑' p, g' p * T' p)
    rw [add_zero, zero_add] at this
    refine this.congr fun n => ?_
    have a1 := Disk.summable_mul_of_sq (hg n) (sT n)
    have a2 := Disk.summable_mul_of_sq (hg n) sT'
    have a3 := Disk.summable_mul_of_sq sg' sT'
    simp only [sub_mul, mul_sub]
    rw [a2.tsum_sub a3, a1.tsum_sub a2]; ring
  · refine (Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun F => ?_)
    have b1 := ((hg n).sum_le_tsum F fun _ _ => sq_nonneg _).trans (hK n)
    have b2 := (sg'.sum_le_tsum F fun _ _ => sq_nonneg _).trans hKg'
    calc _ ≤ ∑ p ∈ F, (2 * g n p ^ 2 + 2 * g' p ^ 2) := sum_le_sum fun p _ => by nlinarith [sq_nonneg (g n p + g' p)]
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]; linarith

/-- Bounded arrays have a subsequence that converges entry by entry. -/
theorem limit_subseq {g : ℕ → ℕ × ℕ → ℝ} {K : ℝ} (hg : ∀ n, Summable fun p => g n p ^ 2)
    (hK : ∀ n, ∑' p, g n p ^ 2 ≤ K) : ∃ (g' : ℕ × ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ p, Tendsto (fun n => g (φ n) p) atTop (𝓝 (g' p)) := by
  have c : IsCompact (Set.univ.pi fun _ : ℕ × ℕ => Set.Icc (-√K) √K) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g', -, φ, hφ, h⟩ := c.tendsto_subseq (x := g) fun n p _ => by
    have : g n p ^ 2 ≤ K := ((hg n).le_tsum p fun _ _ => sq_nonneg _).trans (hK n)
    exact abs_le.1 (Real.abs_le_sqrt this)
  exact ⟨g', φ, hφ, fun p => (tendsto_pi_nhds.1 h) p⟩

/-- The exterior test of a weighted array. -/
noncomputable def limitTest (m : ℕ) (b a r : ℕ → ℕ) (n : ℕ) (s : ℝ) (p : ℕ × ℕ) : ℝ :=
  if p.1 + 2 * p.2 ≤ r n then fstHl (b n) m (a n) (r n) s p.1 p.2 / √(omega m p.1) else 0

theorem limit_majorant {m : ℕ} (hm : 1 ≤ m) (C : ℝ) {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    Summable fun p : ℕ × ℕ => (C * z ^ p.2 / √(omega m p.1)) ^ 2 := by
  have x1 : Summable fun i => 1 / omega m i := by
    refine Summable.of_nonneg_of_le (fun i => (one_div_pos.2 (Disk.omega_pos hm i)).le) (fun i => ?_) Disk.summable_sq_inv
    exact one_div_le_one_div_of_le (by positivity) (limit_omega_low hm i)
  have x2 : Summable fun l : ℕ => (z ^ 2) ^ l := summable_geometric_of_lt_one (by positivity) (by nlinarith)
  refine ((x1.mul_of_nonneg x2 (fun i => (one_div_pos.2 (Disk.omega_pos hm i)).le) fun _ => by positivity).mul_left
    (C ^ 2)).congr fun p => ?_
  rw [div_pow, Real.sq_sqrt (Disk.omega_pos hm p.1).le, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2]; ring

/-- **Weak limits are feasible.** -/
theorem limit_weak {m : ℕ} (hm : 1 ≤ m) {b a r : ℕ → ℕ} (h : LimitSeq m b a r) {g : ℕ → ℕ × ℕ → ℝ} {g' : ℕ × ℕ → ℝ}
    {K : ℝ} (hg : ∀ n, Summable fun p => g n p ^ 2) (hK : ∀ n, ∑' p, g n p ^ 2 ≤ K)
    (hl : ∀ p, Tendsto (fun n => g n p) atTop (𝓝 (g' p)))
    (ht : ∀ s : ℝ, 0 < s → s < 1 → Tendsto (fun n => ∑' p, g n p * limitTest m b a r n s p) atTop
      (𝓝 (2 ^ m * √(diskM m) / (1 - s ^ 2) ^ m))) : DiskFeasible m fun i l => g' (i, l) := by
  refine limit_feasible hm (limit_bounded_limit hg hK hl).1 fun z h0 h1 => ?_
  obtain ⟨s, hs⟩ : ∃ s, s = √z := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 h0
  have s1 : s < 1 := by rw [hs, Real.sqrt_lt' one_pos]; simpa using h1
  have s2 : s ^ 2 = z := by rw [hs, Real.sq_sqrt h0.le]
  obtain ⟨C, hC, HB⟩ := limit_H_bound hm s0 s1
  -- start the sequence where the majorant holds
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (h.ρ_lim.eventually_le_const (by nlinarith : (0 : ℝ) < 1 - s ^ 2))
  have T := limit_pair_strong (g := fun n => g (n + n₀)) (T := fun n => limitTest m b a r (n + n₀) s)
    (T' := fun p => limitP m p.1 z * z ^ p.2 / √(omega m p.1)) (fun n => hg _) (fun n => hK _)
    (fun p => (hl p).comp (tendsto_add_atTop_nat n₀)) (limit_majorant hm C h0.le h1) (fun n p => ?_) fun p => ?_
  · have := (ht s s0 s1).comp (tendsto_add_atTop_nat n₀)
    rw [s2] at this
    exact tendsto_nhds_unique T this
  · have w := Real.sqrt_pos.2 (Disk.omega_pos hm p.1)
    unfold limitTest
    split_ifs with hp
    · have := HB b a r h (n + n₀) (hn₀ _ (by omega)) p.1 p.2 hp
      rw [s2] at this
      rw [abs_of_nonneg (div_nonneg this.1 w.le)]
      exact div_le_div_of_nonneg_right this.2 w.le
    · rw [abs_zero]; positivity
  · have := ((limit_H hm h s0 s1 p.1 p.2).div_const √(omega m p.1)).comp (tendsto_add_atTop_nat n₀)
    rw [s2] at this
    refine this.congr' ?_
    filter_upwards [(h.r_lim.comp (tendsto_add_atTop_nat n₀)).eventually_ge_atTop (p.1 + 2 * p.2)] with n hn
    exact (ite_eq_left hn).symm

end LowerDegrees

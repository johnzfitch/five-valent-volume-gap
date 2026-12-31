/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 3.1: the comparison (3.3) of the polynomial
values outside the grid with the frozen model.
-/
import LowerDegrees.FirstRatio
import LowerDegrees.FirstTransfer

namespace LowerDegrees

open Finset

theorem first_prod_le {f g : ℕ → ℝ} {n : ℕ} (h0 : ∀ k ∈ range n, 0 ≤ f k) (h : ∀ k ∈ range n, f k ≤ g k) :
    ∏ k ∈ range n, f k ≤ ∏ k ∈ range n, g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have m := mem_range.2 (Nat.lt_succ_self n)
    have sub : ∀ k ∈ range n, k ∈ range (n + 1) := fun k hk => range_mono (Nat.le_succ n) hk
    rw [prod_range_succ, prod_range_succ]
    exact mul_le_mul (ih (fun k hk => h0 k (sub k hk)) fun k hk => h k (sub k hk)) (h n m) (h0 n m)
      (prod_nonneg fun k hk => (h0 k (sub k hk)).trans (h k (sub k hk)))

/-- `U_j`, `q_j² = 1 - U_j`. -/
noncomputable def fstU (b m a j : ℕ) : ℝ :=
  (((b : ℝ) + m + 1) ^ 2 - ((a : ℝ) + 1) ^ 2 + (2 * (j : ℝ) - (a + 1)) ^ 2) / ((b : ℝ) + m + 1) ^ 2
/-- `u_j`, `p_j² = (1 - u_j) h_j`. -/
noncomputable def fstu (b m j : ℕ) : ℝ := (((j : ℝ) + m) / ((b : ℝ) + m + 1)) ^ 2
noncomputable def fsth (m j : ℕ) : ℝ := (j : ℝ) * (j + 2 * m) / (((j : ℝ) + m) ^ 2 - 1 / 4)

noncomputable def fstX (b m : ℕ) (s : ℝ) : ℕ → ℝ := fstR (s + 1 / s) (fun j => (1 - fstu b m j) * fsth m j)
noncomputable def fstXo (m : ℕ) (s : ℝ) : ℕ → ℝ := fstR (s + 1 / s) (fsth m)
noncomputable def fstY (b m a : ℕ) (s : ℝ) : ℕ → ℝ := fstR (s + 1 / s) (fun j => 1 - fstU b m a j)

/-- `H_i = P_i Q_{r-i} / (P_0 Q_r)`. -/
noncomputable def fstH (b m a r : ℕ) (s : ℝ) (i : ℕ) : ℝ := ∏ k ∈ range i,
  (fstX b m s k * √(1 - fstU b m a (r - k)) /
    (fstY b m a s (r - k - 1) * √((1 - fstu b m (k + 1)) * fsth m (k + 1))))
noncomputable def fstHo (m : ℕ) (s : ℝ) (i : ℕ) : ℝ := ∏ k ∈ range i, (fstXo m s k * s / √(fsth m (k + 1)))

section
variable {b m a r : ℕ}

theorem fsth_bounds (hm : 1 ≤ m) (j : ℕ) : 0 ≤ fsth m j ∧ fsth m j ≤ 1 := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have d : 0 < ((j : ℝ) + m) ^ 2 - 1 / 4 := by nlinarith
  unfold fsth
  refine ⟨by positivity, ?_⟩
  rw [div_le_one d]; nlinarith

theorem fsth_pos (hm : 1 ≤ m) (j : ℕ) : 0 < fsth m (j + 1) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have d : 0 < (((j + 1 : ℕ) : ℝ) + m) ^ 2 - 1 / 4 := by push_cast; nlinarith
  unfold fsth; positivity

theorem fstu_bounds {j : ℕ} (hj : j ≤ b) : 0 ≤ fstu b m j ∧ fstu b m j < 1 := by
  have h : (j : ℝ) ≤ b := by exact_mod_cast hj
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold fstu
  refine ⟨by positivity, pow_lt_one₀ (by positivity) ?_ two_ne_zero⟩
  rw [div_lt_one (by positivity)]; linarith

theorem fstU_eq (hab : a + 2 ≤ b) (x : ℝ) :
    (((b : ℝ) + m + 1) ^ 2 - ((a : ℝ) + 1) ^ 2 + x ^ 2) / ((b : ℝ) + m + 1) ^ 2 =
      (((b : ℝ) + m + 1) ^ 2 - ((a : ℝ) + 1) ^ 2) / ((b : ℝ) + m + 1) ^ 2 + (x / ((b : ℝ) + m + 1)) ^ 2 := by
  have _ := hab
  rw [add_div, div_pow]

theorem fstE_nonneg (hab : a + 2 ≤ b) : 0 ≤ (((b : ℝ) + m + 1) ^ 2 - ((a : ℝ) + 1) ^ 2) / ((b : ℝ) + m + 1) ^ 2 := by
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact div_nonneg (by nlinarith) (sq_nonneg _)

theorem fstU_bounds (hab : a + 2 ≤ b) {j : ℕ} (hj : j ≤ a + 1) : 0 ≤ fstU b m a j ∧ fstU b m a j ≤ 1 := by
  have hj' : (j : ℝ) ≤ a + 1 := by exact_mod_cast hj
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have b0 : (0 : ℝ) < (b : ℝ) + m + 1 := by positivity
  constructor
  · unfold fstU; rw [fstU_eq hab]; exact add_nonneg (fstE_nonneg hab) (sq_nonneg _)
  · unfold fstU; rw [div_le_one (by positivity)]; nlinarith

theorem fstU_lt (hab : a + 2 ≤ b) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ (a : ℝ) - 1) :
    0 ≤ (((b : ℝ) + m + 1) ^ 2 - ((a : ℝ) + 1) ^ 2 + x ^ 2) / ((b : ℝ) + m + 1) ^ 2 ∧
    (((b : ℝ) + m + 1) ^ 2 - ((a : ℝ) + 1) ^ 2 + x ^ 2) / ((b : ℝ) + m + 1) ^ 2 < 1 := by
  have b0 : (0 : ℝ) < (b : ℝ) + m + 1 := by positivity
  constructor
  · rw [fstU_eq hab]; exact add_nonneg (fstE_nonneg hab) (sq_nonneg _)
  · rw [div_lt_one (by positivity)]; nlinarith

theorem fst_abs {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ a) : |2 * (j : ℝ) - (a + 1)| ≤ (a : ℝ) - 1 := by
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have hj' : (j : ℝ) ≤ a := by exact_mod_cast hj
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `f(u)/√(1-u)`. -/
noncomputable def fstg (s u : ℝ) : ℝ := fstF s u / √(1 - u)

theorem fstg_pos {s u : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (hu : 0 ≤ u) (hu1 : u < 1) : 0 < fstg s u :=
  div_pos (lt_of_lt_of_le (by positivity) (fstF_low h0 h1 hu)) (Real.sqrt_pos.2 (by linarith))

theorem fstg_mono {s u v : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    fstg s u ≤ fstg s v := by
  have p := lt_of_lt_of_le (by positivity) (fstF_low h0 h1 (hu.trans huv))
  exact div_le_div₀ p.le (fstF_mono huv) (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (by linarith))

/-- The deficits along the whole line sum up to at most one. -/
theorem fst_deficit (hab : a + 2 ≤ b) (hr : r ≤ a) {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    (hs : firstDen b m a r / b ≤ 1 - s ^ 2) :
    ∑ j ∈ range r, max 0 (fstF s (fstU b m a (j + 1)) - fstY b m a s j) ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr0
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have β0 : (0 : ℝ) < (b : ℝ) + m + 1 := by positivity
  have p : 0 < 1 - s ^ 2 := by nlinarith
  have h := fstY_sum (V := fun j => max 0 (2 * (j : ℝ) - (a + 1)) / ((b : ℝ) + m + 1)) (U := fstU b m a)
    (r := k + 1) h0 h1.le (fun j hj => fstU_bounds hab (by omega)) (fun j hj _ => by
      have w0 : 0 ≤ max 0 (2 * (j : ℝ) - (a + 1)) := le_max_left _ _
      have w1 : max 0 (2 * (j : ℝ) - (a + 1)) ≤ max 0 (2 * ((j + 1 : ℕ) : ℝ) - (a + 1)) :=
        max_le_max le_rfl (by push_cast; linarith)
      have mono : max 0 (2 * (j : ℝ) - (a + 1)) / ((b : ℝ) + m + 1) ≤
        max 0 (2 * ((j + 1 : ℕ) : ℝ) - (a + 1)) / ((b : ℝ) + m + 1) := div_le_div_of_nonneg_right w1 β0.le
      refine max_le (by linarith) ?_
      -- compare the distances to the centre
      have ej : ∀ i : ℕ, fstU b m a i = (((b : ℝ) + m + 1) ^ 2 - ((a : ℝ) + 1) ^ 2) / ((b : ℝ) + m + 1) ^ 2 +
          (|2 * (i : ℝ) - (a + 1)| / ((b : ℝ) + m + 1)) ^ 2 := fun i => by
        rw [← fstU_eq hab, sq_abs]; rfl
      rcases le_or_gt |2 * (j : ℝ) - (a + 1)| |2 * ((j + 1 : ℕ) : ℝ) - (a + 1)| with hc | hc
      · rw [ej (j + 1), ej j]
        refine (fstF_lip (fstE_nonneg hab) (div_le_div_of_nonneg_right hc β0.le)).trans ?_
        rw [← sub_div, ← sub_div]
        refine div_le_div_of_nonneg_right ?_ β0.le
        push_cast at hc ⊢
        rcases abs_cases (2 * (j : ℝ) - (a + 1)) with ⟨q, q'⟩ | ⟨q, q'⟩ <;>
          rcases abs_cases (2 * ((j : ℝ) + 1) - (a + 1)) with ⟨t, t'⟩ | ⟨t, t'⟩
        · rw [q, t, max_eq_right q', max_eq_right t']
        · linarith
        · rw [q, t, max_eq_left q'.le, max_eq_right t']; linarith
        · rw [q, t] at hc; linarith
      · have : fstF s (fstU b m a (j + 1)) ≤ fstF s (fstU b m a j) := by
          refine fstF_mono ?_
          rw [ej (j + 1), ej j]
          have := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hc.le β0.le) 2
          linarith
        linarith) (div_nonneg (le_max_left _ _) β0.le) k (by omega)
  have e : 0 ≤ s ^ 2 * max 0 (fstF s (fstU b m a (k + 1)) - fstR (s + 1 / s) (fun j => 1 - fstU b m a j) k) :=
    mul_nonneg (sq_nonneg _) (le_max_left _ _)
  have v : max 0 (2 * ((k + 1 : ℕ) : ℝ) - (a + 1)) / ((b : ℝ) + m + 1) ≤ 1 - s ^ 2 := by
    refine le_trans (div_le_div₀ (firstDen_pos hab _).le (max_le (firstDen_pos hab _).le ?_) b0 (by linarith [
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m)])) hs
    exact (le_abs_self _).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have f : (1 - s ^ 2) * ∑ j ∈ range (k + 1), max 0 (fstF s (fstU b m a (j + 1)) - fstY b m a s j) ≤
      (1 - s ^ 2) * 1 := by
    unfold fstY; linarith
  exact le_of_mul_le_mul_left f p

theorem fstXo_low (hm : 1 ≤ m) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (k : ℕ) : 1 / s ≤ fstXo m s k :=
  (fstR_bounds h0 h1 (fun j _ _ => fsth_bounds hm j) k le_rfl).1

theorem fstY_low (hab : a + 2 ≤ b) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) {k : ℕ} (hk : k ≤ a + 1) :
    1 / s ≤ fstY b m a s k :=
  (fstR_bounds (n := a + 1) h0 h1 (fun j _ hj => by
    have := fstU_bounds (m := m) hab hj
    exact ⟨by linarith, by linarith⟩) k hk).1

theorem fstX_bounds (hm : 1 ≤ m) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) {k : ℕ} (hk : k < b) :
    fstXo m s k ≤ fstX b m s k ∧ fstX b m s k ≤ fstXo m s k + (fstF s (fstu b m (k + 1)) - 1 / s) := by
  have hu : ∀ j ≤ b, 0 ≤ fstu b m j ∧ fstu b m j ≤ 1 := fun j hj =>
    ⟨(fstu_bounds hj).1, (fstu_bounds hj).2.le⟩
  have mono : ∀ j : ℕ, fstu b m j ≤ fstu b m (j + 1) := fun j => by
    unfold fstu; gcongr; exact Nat.le_succ j
  refine ⟨fstR_low h0 h1 (fun j _ _ => fsth_bounds hm j) hu k hk.le, ?_⟩
  refine (fstR_high h0 h1 (fun j _ _ => fsth_bounds hm j) hu (fun j _ => mono j) k hk.le).trans ?_
  have := fstF_mono (s := s) (mono k)
  unfold fstXo; linarith

theorem fstHo_pos (hm : 1 ≤ m) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (i : ℕ) : 0 < fstHo m s i := by
  refine prod_pos fun k _ => ?_
  have := fstXo_low hm h0 h1 k
  have : 0 < fstXo m s k := lt_of_lt_of_le (by positivity) this
  have := Real.sqrt_pos.2 (fsth_pos hm k)
  positivity

/-- One factor of `H_i / H_i°`. -/
theorem fst_factor (hm : 1 ≤ m) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (r k : ℕ) (b a : ℕ) :
    fstX b m s k * √(1 - fstU b m a (r - k)) /
      (fstY b m a s (r - k - 1) * √((1 - fstu b m (k + 1)) * fsth m (k + 1))) =
    (fstXo m s k * s / √(fsth m (k + 1))) * ((fstX b m s k / (fstXo m s k * s * √(1 - fstu b m (k + 1)))) *
      (√(1 - fstU b m a (r - k)) / fstY b m a s (r - k - 1))) := by
  have : 0 < fstXo m s k := lt_of_lt_of_le (by positivity) (fstXo_low hm h0 h1 k)
  have h3 := Real.sqrt_pos.2 (fsth_pos hm k)
  rw [Real.sqrt_mul' _ (fsth_pos hm k).le]
  field_simp

/-- **(3.3), first half**: `H_i ≤ e H_i°` for all `i ≤ r`. -/
theorem fst_compare (hm : 1 ≤ m) (hab : a + 2 ≤ b) (hr : r ≤ a) {s : ℝ} (h0 : 0 < s) (h1 : s < 1)
    (hs : firstDen b m a r / b ≤ 1 - s ^ 2) {i : ℕ} (hi : i ≤ r) :
    fstH b m a r s i ≤ Real.exp 1 * fstHo m s i := by
  have i0 : 0 < 1 / s := by positivity
  have i1 : 1 ≤ 1 / s := by rw [le_div_iff₀ h0]; linarith
  have h2 : (a : ℝ) + 2 ≤ b := by exact_mod_cast hab
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have b0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have β0 : (0 : ℝ) < (b : ℝ) + m + 1 := by positivity
  have es : s * (1 / s) = 1 := mul_one_div_cancel h0.ne'
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, e = fun j => max 0 (fstF s (fstU b m a (j + 1)) - fstY b m a s j) := ⟨_, rfl⟩
  have e0 : ∀ j, 0 ≤ e j := fun j => by rw [he]; exact le_max_left _ _
  have hu : ∀ k < i, 0 ≤ fstu b m (k + 1) ∧ fstu b m (k + 1) < 1 := fun k hk => fstu_bounds (by omega)
  have hU : ∀ k < i, 0 ≤ fstU b m a (r - k) ∧ fstU b m a (r - k) < 1 := fun k hk => by
    have := fstU_lt (b := b) (m := m) hab (abs_nonneg _) (fst_abs (a := a) (j := r - k) (by omega) (by omega))
    rwa [sq_abs] at this
  -- factor by factor
  have fac : ∀ k ∈ range i, fstX b m s k * √(1 - fstU b m a (r - k)) /
      (fstY b m a s (r - k - 1) * √((1 - fstu b m (k + 1)) * fsth m (k + 1))) ≤
      (fstXo m s k * s / √(fsth m (k + 1))) * ((fstg s (fstu b m (k + 1)) / fstg s (fstU b m a (r - k))) *
        Real.exp (e (r - 1 - k))) := by
    intro k hk
    have hk := mem_range.1 hk
    obtain ⟨u0, u1⟩ := hu k hk
    obtain ⟨U0, U1⟩ := hU k hk
    have X0 := fstXo_low hm h0 h1.le k
    have Xp : 0 < fstXo m s k := by linarith
    have sq0 := Real.sqrt_pos.2 (fsth_pos hm k)
    rw [fst_factor hm h0 h1.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have a1 : fstX b m s k / (fstXo m s k * s * √(1 - fstu b m (k + 1))) ≤ fstg s (fstu b m (k + 1)) := by
      have q := Real.sqrt_pos.2 (by linarith : 0 < 1 - fstu b m (k + 1))
      unfold fstg
      rw [div_le_div_iff₀ (by positivity) q]
      have x1 := (fstX_bounds (b := b) hm h0 h1.le (by omega : k < b)).2
      have F0 := fstF_low h0 h1.le u0
      have : fstX b m s k ≤ fstF s (fstu b m (k + 1)) * (fstXo m s k * s) := by
        refine x1.trans ?_
        have t : (s * fstF s (fstu b m (k + 1)) - 1) * (fstXo m s k - 1 / s) ≥ 0 := by
          refine mul_nonneg ?_ (by linarith)
          have := mul_le_mul_of_nonneg_left F0 h0.le
          linarith
        have t2 : s * fstF s (fstu b m (k + 1)) * (1 / s) = fstF s (fstu b m (k + 1)) := by field_simp
        nlinarith
      calc _ ≤ fstF s (fstu b m (k + 1)) * (fstXo m s k * s) * √(1 - fstu b m (k + 1)) :=
            mul_le_mul_of_nonneg_right this q.le
        _ = _ := by ring
    have a2 : √(1 - fstU b m a (r - k)) / fstY b m a s (r - k - 1) ≤
        1 / fstg s (fstU b m a (r - k)) * Real.exp (e (r - 1 - k)) := by
      have q := Real.sqrt_pos.2 (by linarith : 0 < 1 - fstU b m a (r - k))
      have Y0 := fstY_low (m := m) hab h0 h1.le (by omega : r - k - 1 ≤ a + 1)
      have Yp : 0 < fstY b m a s (r - k - 1) := by linarith
      have F0 := fstF_low h0 h1.le U0
      have Fp : 0 < fstF s (fstU b m a (r - k)) := by linarith
      have ee : fstF s (fstU b m a (r - k)) - fstY b m a s (r - k - 1) ≤ e (r - 1 - k) := by
        have := le_max_right 0 (fstF s (fstU b m a (r - k - 1 + 1)) - fstY b m a s (r - k - 1))
        rw [show r - k - 1 + 1 = r - k by omega] at this
        rw [he, show r - 1 - k = r - k - 1 by omega]
        simp only
        rw [show r - k - 1 + 1 = r - k by omega]
        exact this
      have t : fstF s (fstU b m a (r - k)) ≤ fstY b m a s (r - k - 1) * Real.exp (e (r - 1 - k)) := by
        have := Real.add_one_le_exp (e (r - 1 - k))
        have t1 := mul_le_mul_of_nonneg_left this Yp.le
        have t2 := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ fstY b m a s (r - k - 1)) (e0 (r - 1 - k))
        linarith
      unfold fstg
      rw [one_div_div, div_mul_eq_mul_div, div_le_div_iff₀ Yp Fp]
      calc _ ≤ √(1 - fstU b m a (r - k)) * (fstY b m a s (r - k - 1) * Real.exp (e (r - 1 - k))) :=
            mul_le_mul_of_nonneg_left t q.le
        _ = _ := by ring
    have Y0 := fstY_low (m := m) hab h0 h1.le (by omega : r - k - 1 ≤ a + 1)
    refine (mul_le_mul a1 a2 (div_nonneg (Real.sqrt_nonneg _) (by linarith))
      (fstg_pos h0 h1.le u0 u1).le).trans (le_of_eq (by ring))
  have nn : ∀ k ∈ range i, 0 ≤ fstX b m s k * √(1 - fstU b m a (r - k)) /
      (fstY b m a s (r - k - 1) * √((1 - fstu b m (k + 1)) * fsth m (k + 1))) := by
    intro k hk
    have hk := mem_range.1 hk
    have Y0 := fstY_low (m := m) hab h0 h1.le (by omega : r - k - 1 ≤ a + 1)
    have X0 := (fstXo_low hm h0 h1.le k).trans (fstX_bounds (b := b) hm h0 h1.le (by omega : k < b)).1
    have : 0 < fstY b m a s (r - k - 1) := by linarith
    have : 0 < fstX b m s k := by linarith
    positivity
  unfold fstH fstHo
  refine (first_prod_le nn fac).trans ?_
  rw [prod_mul_distrib, prod_mul_distrib, ← Real.exp_sum, mul_comm]
  have hog : 0 ≤ ∏ k ∈ range i, fstXo m s k * s / √(fsth m (k + 1)) := (fstHo_pos hm h0 h1.le i).le
  refine mul_le_mul_of_nonneg_right ?_ hog
  have p1 : ∏ k ∈ range i, fstg s (fstu b m (k + 1)) / fstg s (fstU b m a (r - k)) ≤ 1 := by
    rw [prod_div_distrib, div_le_one (prod_pos fun k hk => by
      obtain ⟨U0, U1⟩ := hU k (mem_range.1 hk)
      exact fstg_pos h0 h1.le U0 U1)]
    have re := first_rearrange (α := (a : ℝ) + 1) (D := (a : ℝ) - 1)
      (G := fun x => fstg s ((((b : ℝ) + m + 1) ^ 2 - ((a : ℝ) + 1) ^ 2 + x ^ 2) / ((b : ℝ) + m + 1) ^ 2))
      (fun x hx hx' => by
        obtain ⟨U0, U1⟩ := fstU_lt (b := b) (m := m) hab hx hx'
        exact fstg_pos h0 h1.le U0 U1)
      (fun x y hx hxy hy => by
        obtain ⟨U0, -⟩ := fstU_lt (b := b) (m := m) hab hx (hxy.trans hy)
        obtain ⟨-, U1⟩ := fstU_lt (b := b) (m := m) hab (hx.trans hxy) hy
        exact fstg_mono h0 h1.le U0 (by gcongr) U1)
      i (r - i + 1) (fun k hk => fst_abs (by omega) (by omega))
    have e2 : ∏ k ∈ range i, fstg s (fstU b m a (r - k)) = ∏ k ∈ range i, fstg s
        ((((b : ℝ) + m + 1) ^ 2 - ((a : ℝ) + 1) ^ 2 + |2 * ((r - i + 1 + k : ℕ) : ℝ) - (a + 1)| ^ 2) /
          ((b : ℝ) + m + 1) ^ 2) := by
      rw [← prod_range_reflect]
      refine prod_congr rfl fun k hk => ?_
      have hk := mem_range.1 hk
      rw [sq_abs, show r - (i - 1 - k) = r - i + 1 + k by omega]; rfl
    rw [e2]
    refine le_trans (first_prod_le (fun k hk => ?_) fun k hk => ?_) re
    · obtain ⟨u0, u1⟩ := hu k (mem_range.1 hk)
      exact (fstg_pos h0 h1.le u0 u1).le
    · have hk := mem_range.1 hk
      obtain ⟨u0, u1⟩ := hu k hk
      have ka : (k : ℝ) + 1 ≤ a := by exact_mod_cast (by omega : k + 1 ≤ a)
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      obtain ⟨-, U1⟩ := fstU_lt (b := b) (m := m) hab k0 (by linarith : (k : ℝ) ≤ a - 1)
      refine fstg_mono h0 h1.le u0 ?_ U1
      unfold fstu
      rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      push_cast
      nlinarith [mul_nonneg k0 (by linarith : (0 : ℝ) ≤ m - 1)]
  have p2 : ∑ k ∈ range i, e (r - 1 - k) ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hi) fun k _ _ => e0 _) ?_
    rw [sum_range_reflect]
    rw [he]; exact fst_deficit hab hr h0 h1 hs
  calc _ ≤ 1 * Real.exp 1 := mul_le_mul p1 (Real.exp_le_exp.2 p2) (Real.exp_pos _).le zero_le_one
    _ = _ := one_mul _

end

end LowerDegrees

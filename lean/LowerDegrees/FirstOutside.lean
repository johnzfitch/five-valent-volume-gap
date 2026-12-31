/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 3.1: feasibility at the nodes is an identity of
polynomials, and outside the grid all polynomials are positive; the quotients are the products `fstH`.
-/
import LowerDegrees.FirstCompare
import LowerDegrees.FirstCost
import LowerDegrees.SimBasis

namespace LowerDegrees

open Finset Polynomial ThreeSpin SharpSlope

theorem fst_evenW_rayZ (a : ℕ) : EvenW (nodes a) (rayZ a) := by
  have := evenW_restWeight (le_refl a) 0 0
  have e : restWeight a 0 a 0 = rayZ a := funext fun y => restWeight_self y
  rwa [e] at this

section
variable {N : Finset ℤ} {W : ℤ → ℚ}

theorem simOP_eval_real (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) (ξ : ℝ) :
    (simOP N W i).eval ξ = aeval ξ (opPoly N W i) / √((normOP N W i : ℚ) : ℝ) := by
  rw [simOP, eval_mul, eval_C, eval_map_algebraMap]; ring

/-- The polynomials outside the grid. -/
theorem fst_outside (h : EvenW N W) {R c : ℝ} {w : ℕ → ℝ} (hR : 0 < R)
    (hw : ∀ j, j + 1 < N.card → ((normOP N W (j + 1) / normOP N W j : ℚ) : ℝ) = R ^ 2 * w (j + 1))
    (hY : ∀ j, j + 1 < N.card → 0 < fstR c w j) :
    ∀ j, (j < N.card → 0 < (simOP N W j).eval (R * c)) ∧
      (j + 1 < N.card → (simOP N W (j + 1)).eval (R * c) =
        (simOP N W j).eval (R * c) * (fstR c w j / √(w (j + 1)))) := by
  have np : ∀ k, k < N.card → (0 : ℝ) < ((normOP N W k : ℚ) : ℝ) := fun k hk => by
    exact_mod_cast h.norm_pos hk
  have M : ∀ j, (j < N.card → 0 < aeval (R * c) (opPoly N W j)) ∧
      (j + 1 < N.card → aeval (R * c) (opPoly N W (j + 1)) = aeval (R * c) (opPoly N W j) * (R * fstR c w j)) := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => by simp [opPoly], fun _ => by simp [opPoly, fstR]⟩
    | succ j ih =>
      have pos : j + 1 < N.card → 0 < aeval (R * c) (opPoly N W (j + 1)) := fun hj => by
        rw [ih.2 hj]; exact mul_pos (ih.1 (by omega)) (mul_pos hR (hY j hj))
      refine ⟨pos, fun hj => ?_⟩
      have e := ih.2 (by omega)
      have y := hY j (by omega)
      have lk := hw j (by omega)
      rw [opPoly_succ]
      simp only [map_sub, map_mul, aeval_X, aeval_C, eq_ratCast]
      rw [lk, e]
      show _ = _ * (R * (c - w (j + 1) / fstR c w j))
      field_simp
  intro j
  constructor
  · intro hj
    rw [simOP_eval_real]
    exact div_pos ((M j).1 hj) (Real.sqrt_pos.2 (np j hj))
  · intro hj
    have n0 := np j (by omega)
    have n1 := np (j + 1) hj
    have lk := hw j hj
    push_cast at lk
    have e1 : ((normOP N W (j + 1) : ℚ) : ℝ) = R ^ 2 * w (j + 1) * ((normOP N W j : ℚ) : ℝ) := by
      rw [← lk]; field_simp
    have w0 : 0 < w (j + 1) := by
      have : 0 < R ^ 2 * w (j + 1) := by rw [← lk]; positivity
      exact pos_of_mul_pos_right this (sq_nonneg R)
    rw [simOP_eval_real, simOP_eval_real, (M j).2 hj, e1, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hR.le]
    have a1 := Real.sqrt_pos.2 w0
    have a2 := Real.sqrt_pos.2 n0
    field_simp

end

section
variable {b m a r : ℕ}

noncomputable def fstPo (b m : ℕ) (s : ℝ) (i : ℕ) : ℝ :=
  (simOP (nodes b) (rayW b m) i).eval (((b : ℝ) + m + 1) / 2 * (s + 1 / s))
noncomputable def fstQo (b m a : ℕ) (s : ℝ) (i : ℕ) : ℝ :=
  (simOP (nodes a) (rayZ a) i).eval (((b : ℝ) + m + 1) / 2 * (s + 1 / s))

theorem fstPo_step (hm : 1 ≤ m) (hb : 1 ≤ b) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (j : ℕ) :
    (j ≤ b → 0 < fstPo b m s j) ∧ (j < b → fstPo b m s (j + 1) =
      fstPo b m s j * (fstX b m s j / √((1 - fstu b m (j + 1)) * fsth m (j + 1)))) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have H := fst_outside (evenW_rayW b m) (R := ((b : ℝ) + m + 1) / 2) (c := s + 1 / s)
    (w := fun j => (1 - fstu b m j) * fsth m j) (by positivity) (fun j hj => by
      rw [card_nodes] at hj
      have hl := linkAt hb m j (by omega)
      have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [hl, linkU]
      unfold fstu fsth
      push_cast
      have e : ((j : ℝ) + 1 + m) ^ 2 - 1 / 4 = (2 * j + 2 * m + 1) * (2 * j + 2 * m + 3) / 4 := by ring
      rw [e]
      field_simp
      ring) (fun j hj => by
      rw [card_nodes] at hj
      have := (fstX_bounds hm h0 h1 (by omega : j < b)).1
      have q := fstXo_low hm h0 h1 j
      exact lt_of_lt_of_le (by positivity) (q.trans this)) j
  rw [card_nodes] at H
  exact ⟨fun hj => H.1 (by omega), fun hj => H.2 (by omega)⟩

theorem fstQo_step (hab : a + 2 ≤ b) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (j : ℕ) :
    (j ≤ a → 0 < fstQo b m a s j) ∧ (j < a → fstQo b m a s (j + 1) =
      fstQo b m a s j * (fstY b m a s j / √(1 - fstU b m a (j + 1)))) := by
  have H := fst_outside (fst_evenW_rayZ a) (R := ((b : ℝ) + m + 1) / 2) (c := s + 1 / s)
    (w := fun j => 1 - fstU b m a j) (by positivity) (fun j hj => by
      rw [card_nodes] at hj
      rw [first_link (by omega)]
      unfold fstU
      push_cast
      field_simp
      ring) (fun j hj => by
      rw [card_nodes] at hj
      exact lt_of_lt_of_le (by positivity) (fstY_low (m := m) hab h0 h1 (by omega : j ≤ a + 1))) j
  rw [card_nodes] at H
  exact ⟨fun hj => H.1 (by omega), fun hj => H.2 (by omega)⟩

/-- The quotient `P_i Q_{r-i-2l} / (P_0 Q_r)`. -/
noncomputable def fstHl (b m a r : ℕ) (s : ℝ) (i l : ℕ) : ℝ :=
  fstPo b m s i * fstQo b m a s (r - i - 2 * l) / (fstPo b m s 0 * fstQo b m a s r)

theorem fstHl_zero (hm : 1 ≤ m) (hab : a + 2 ≤ b) (hr : r ≤ a) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) {i : ℕ}
    (hi : i ≤ r) : fstHl b m a r s i 0 = fstH b m a r s i := by
  have hb : 1 ≤ b := by omega
  unfold fstHl fstH
  simp only [mul_zero, Nat.sub_zero]
  have p0 := (fstPo_step hm hb h0 h1 0).1 (by omega)
  have qr := (fstQo_step (m := m) hab h0 h1 r).1 hr
  induction i with
  | zero => rw [prod_range_zero, Nat.sub_zero]; exact div_self (by positivity)
  | succ i ih =>
    rw [prod_range_succ, ← ih (by omega), (fstPo_step hm hb h0 h1 i).2 (by omega)]
    have e := (fstQo_step (m := m) hab h0 h1 (r - i - 1)).2 (by omega)
    rw [show r - i - 1 + 1 = r - i by omega] at e
    rw [show r - (i + 1) = r - i - 1 by omega, e]
    have q := (fstQo_step (m := m) hab h0 h1 (r - i - 1)).1 (by omega)
    have y := lt_of_lt_of_le (by positivity) (fstY_low (m := m) hab h0 h1 (by omega : r - i - 1 ≤ a + 1))
    have q' := (fstQo_step (m := m) hab h0 h1 (r - i)).1 (by omega)
    have z : 0 < √(1 - fstU b m a (r - i)) := by
      rw [e] at q'
      have := pos_of_mul_pos_right q' q.le
      rcases (Real.sqrt_nonneg (1 - fstU b m a (r - i))).eq_or_lt with h | h
      · rw [← h, div_zero] at this; exact absurd this (lt_irrefl _)
      · exact h
    field_simp

theorem fstQo_mono (hab : a + 2 ≤ b) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ a) :
    fstQo b m a s j ≤ fstQo b m a s k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine (ih (by omega)).trans ?_
    have q := (fstQo_step (m := m) hab h0 h1 k).1 (by omega)
    have q' := (fstQo_step (m := m) hab h0 h1 (k + 1)).1 hk
    have e := (fstQo_step (m := m) hab h0 h1 k).2 (by omega)
    have y := fstY_low (m := m) hab h0 h1 (by omega : k ≤ a + 1)
    have i1 : 1 ≤ 1 / s := by rw [le_div_iff₀ h0]; linarith
    have U := fstU_bounds (m := m) hab (by omega : k + 1 ≤ a + 1)
    have z1 : √(1 - fstU b m a (k + 1)) ≤ 1 := Real.sqrt_le_one.2 (by linarith [U.1])
    rw [e] at q' ⊢
    have r0 := pos_of_mul_pos_right q' q.le
    refine le_mul_of_one_le_right q.le ?_
    rcases (Real.sqrt_nonneg (1 - fstU b m a (k + 1))).eq_or_lt with h | h
    · rw [← h, div_zero] at r0; exact absurd r0 (lt_irrefl _)
    · rw [one_le_div h]; linarith

theorem fstHl_bounds (hm : 1 ≤ m) (hab : a + 2 ≤ b) (hr : r ≤ a) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) {i l : ℕ}
    (hi : i + 2 * l ≤ r) : 0 ≤ fstHl b m a r s i l ∧ fstHl b m a r s i l ≤ fstH b m a r s i := by
  have p0 := (fstPo_step hm (by omega : 1 ≤ b) h0 h1 0).1 (by omega)
  have pi := (fstPo_step hm (by omega : 1 ≤ b) h0 h1 i).1 (by omega)
  have qr := (fstQo_step (m := m) hab h0 h1 r).1 hr
  have ql := (fstQo_step (m := m) hab h0 h1 (r - i - 2 * l)).1 (by omega)
  refine ⟨by unfold fstHl; positivity, ?_⟩
  rw [← fstHl_zero hm hab hr h0 h1 (by omega)]
  unfold fstHl
  have := fstQo_mono (m := m) hab h0 h1 (by omega : r - i - 2 * l ≤ r - i - 2 * 0) (by omega)
  gcongr

theorem fstHl_cont (hm : 1 ≤ m) (hab : a + 2 ≤ b) (hr : r ≤ a) (i l : ℕ) :
    ContinuousOn (fun s => fstHl b m a r s i l) (Set.Ioc 0 1) := by
  have c : ContinuousOn (fun s : ℝ => ((b : ℝ) + m + 1) / 2 * (s + 1 / s)) (Set.Ioc 0 1) :=
    continuousOn_const.mul (continuousOn_id.add (continuousOn_const.div continuousOn_id fun s hs => hs.1.ne'))
  have g : ∀ p : ℝ[X], ContinuousOn (fun s : ℝ => p.eval (((b : ℝ) + m + 1) / 2 * (s + 1 / s))) (Set.Ioc 0 1) :=
    fun p => p.continuous.comp_continuousOn c
  refine ((g _).mul (g _)).div ((g _).mul (g _)) fun s hs => ?_
  have p0 := (fstPo_step hm (by omega : 1 ≤ b) hs.1 hs.2 0).1 (by omega)
  have qr := (fstQo_step (m := m) hab hs.1 hs.2 r).1 hr
  exact (mul_pos p0 qr).ne'

/-- A solution of the problem at the nodes is one everywhere. -/
theorem fst_identity (hab : a + 2 ≤ b) (hpar : a % 2 = b % 2) (hr : r ≤ a) {L : ℕ} (hL : 1 ≤ L) {x : ℕ → ℕ → ℝ}
    (hx : LayerFeasible b m a r L x) (s : ℝ) :
    ∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1), x i l * fstHl b m a r s i l =
      ∑ i ∈ range (r + 1), transfer b m a r m i * fstHl b m a r s i 0 := by
  obtain ⟨F, hF⟩ : ∃ F : (ℕ → ℕ → ℝ) → ℝ[X], ∀ x, F x = ∑ l ∈ (range L).filter (fun l => 2 * l ≤ r),
      ∑ i ∈ range (r - 2 * l + 1), C (√((b : ℝ) + 1) * x i l) *
        (simOP (nodes b) (rayW b m) i * simOP (nodes a) (rayZ a) (r - i - 2 * l)) := ⟨_, fun _ => rfl⟩
  have ev : ∀ x y, (F x).eval y = ∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1),
      √((b : ℝ) + 1) * x i l * ((simOP (nodes b) (rayW b m) i).eval y *
        (simOP (nodes a) (rayZ a) (r - i - 2 * l)).eval y) := by
    intro x y
    rw [hF, eval_finsetSum]
    refine sum_congr rfl fun l _ => ?_
    rw [eval_finsetSum]
    exact sum_congr rfl fun i _ => by rw [eval_mul, eval_C, eval_mul]
  have deg : ∀ x, (F x).degree ≤ r := by
    intro x
    rw [hF]
    refine (degree_sum_le _ _).trans (Finset.sup_le fun l hl => (degree_sum_le _ _).trans (Finset.sup_le fun i hi => ?_))
    have h1 := (mem_filter.1 hl).2
    have h2 := mem_range.1 hi
    refine (degree_mul_le _ _).trans ((add_le_add degree_C_le ((degree_mul_le _ _).trans
      (add_le_add (simOP_degree _ _ _) (simOP_degree _ _ _)))).trans ?_)
    rw [zero_add]
    exact_mod_cast (by omega : i + (r - i - 2 * l) ≤ r)
  obtain ⟨x', hx'⟩ : ∃ x' : ℕ → ℕ → ℝ, x' = fun i l => if l = 0 then transfer b m a r m i else 0 := ⟨_, rfl⟩
  have fx' : LayerFeasible b m a r L x' := by rw [hx']; exact first_feasible hab hpar hr hL
  have eq : F x = F x' := by
    refine eq_of_degree_sub_lt_of_eval_finset_eq ((nodes a).map ⟨fun z : ℤ => (z : ℝ), Int.cast_injective⟩) ?_ ?_
    · rw [card_map, card_nodes]
      refine lt_of_le_of_lt ((degree_sub_le _ _).trans (max_le (deg x) (deg x'))) ?_
      exact_mod_cast (by omega : r < a + 1)
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_map.1 hy
      have h1 := hx z hz
      have h2 := fx' z hz
      rw [h1] at h2
      simp only [Function.Embedding.coeFn_mk]
      rw [ev, ev]
      simp only [simOP_eval, ← mul_assoc]
      exact h2
  have k := congrArg (fun p => p.eval (((b : ℝ) + m + 1) / 2 * (s + 1 / s))) eq
  simp only [ev] at k
  have b0 : √((b : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have k2 := congrArg (fun z => z / (√((b : ℝ) + 1) * (fstPo b m s 0 * fstQo b m a s r))) k
  simp only [sum_div] at k2
  have form : ∀ x : ℕ → ℕ → ℝ, ∀ i l, √((b : ℝ) + 1) * x i l * ((simOP (nodes b) (rayW b m) i).eval
      (((b : ℝ) + m + 1) / 2 * (s + 1 / s)) * (simOP (nodes a) (rayZ a) (r - i - 2 * l)).eval
        (((b : ℝ) + m + 1) / 2 * (s + 1 / s))) / (√((b : ℝ) + 1) * (fstPo b m s 0 * fstQo b m a s r)) =
      x i l * fstHl b m a r s i l := by
    intro x i l
    unfold fstHl
    rw [mul_assoc, mul_div_mul_left _ _ b0, mul_div_assoc]
    rfl
  simp only [form] at k2
  rw [k2]
  have h0 : 0 ∈ (range L).filter (fun l => 2 * l ≤ r) := by simp; omega
  rw [sum_eq_single_of_mem 0 h0 fun l _ hl => sum_eq_zero fun i _ => by simp [hx', hl]]
  simp only [hx', ite_true, mul_zero, Nat.sub_zero]

end

end LowerDegrees

/-
The scalar part of Lemma 2.1: increments and the lower barrier for the two coupled recursions.
All lengths are doubled.
-/
import Mathlib

namespace SharpSlope

/-- The map `f_{d,e}(q, X)` of (2.4). -/
noncomputable def fmap (d e q X : ℝ) : ℝ := (e - d + q) * X / (e + q - X)

theorem fmap_mono {d e q q' X X' : ℝ} (hX : 0 ≤ X) (hXX : X ≤ X') (hX' : X' ≤ d) (hq : q ≤ q')
    (h0 : 0 ≤ e - d + q) (h1 : 0 < e + q - X') : fmap d e q X ≤ fmap d e q' X' := by
  have a : fmap d e q X ≤ fmap d e q X' := by
    unfold fmap
    have := mul_nonneg h0 (hX.trans hXX)
    gcongr
  refine a.trans ?_
  unfold fmap
  rw [div_le_div_iff₀ h1 (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg (hX.trans hXX) (sub_nonneg.2 hq)) (sub_nonneg.2 hX')]

theorem fmap_le {d e q X : ℝ} (hX : 0 ≤ X) (hX' : X ≤ d) (h1 : 0 < e + q - X) :
    fmap d e q X ≤ X := by
  unfold fmap
  rw [div_le_iff₀ h1]; nlinarith [mul_nonneg hX (sub_nonneg.2 hX')]

theorem fmap_nonneg {d e q X : ℝ} (hX : 0 ≤ X) (h0 : 0 ≤ e - d + q) (h1 : 0 < e + q - X) :
    0 ≤ fmap d e q X := div_nonneg (mul_nonneg h0 hX) h1.le

/-- The increment bound: both displacements are at most one, and `X' ≤ d/2`. -/
theorem fmap_incr {d e q q' X X' : ℝ} (hde : d ≤ e) (hq : 0 ≤ q) (hq0 : 0 ≤ q') (hq' : q' ≤ q + 1)
    (hX : 0 ≤ X) (hX0 : 0 ≤ X') (hX' : X' ≤ X + 1) (hd : X' ≤ d / 2) (hXd : X ≤ d / 2)
    (hd0 : 0 < d) : fmap d e q' X' ≤ fmap d e q X + 1 := by
  have b0 : 0 ≤ fmap d e q X := fmap_nonneg hX (by linarith) (by linarith)
  rcases le_total X' 1 with h | h
  · have := fmap_le (d := d) (e := e) (q := q') hX0 (by linarith) (by linarith)
    linarith
  · have b1 : fmap d e q (X' - 1) ≤ fmap d e q X :=
      fmap_mono (by linarith) (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
    have b2 : fmap d e q' X' ≤ fmap d e (q + 1) X' :=
      fmap_mono hX0 le_rfl (by linarith) hq' (by linarith) (by linarith)
    have hD : 0 < e + q - (X' - 1) := by linarith
    have b3 : fmap d e (q + 1) X' ≤ fmap d e q (X' - 1) + 1 := by
      unfold fmap
      rw [show e + (q + 1) - X' = e + q - (X' - 1) by ring, div_add_one hD.ne']
      refine div_le_div_of_nonneg_right ?_ hD.le
      nlinarith
    linarith

/-- The barrier `(c - √(c² - α²))/2`. -/
noncomputable def barV (α c : ℝ) : ℝ := (c - √(c ^ 2 - α ^ 2)) / 2

theorem barV_eq {α c : ℝ} (h0 : 0 ≤ α) (h : α ≤ c) : barV α c * (c - barV α c) = α ^ 2 / 4 := by
  unfold barV
  have := Real.sq_sqrt (show 0 ≤ c ^ 2 - α ^ 2 by nlinarith)
  linear_combination (-1 / 4 : ℝ) * this

theorem barV_nonneg {α c : ℝ} (h0 : 0 ≤ α) (h : α ≤ c) : 0 ≤ barV α c := by
  unfold barV
  have : √(c ^ 2 - α ^ 2) ≤ c := by
    rw [Real.sqrt_le_left (h0.trans h)]; nlinarith
  linarith

theorem barV_le_half {α c : ℝ} : barV α c ≤ c / 2 := by
  unfold barV; linarith [Real.sqrt_nonneg (c ^ 2 - α ^ 2)]

theorem barV_anti {α s c : ℝ} (h0 : 0 ≤ α) (h : α ≤ s) (hsc : s ≤ c) : barV α c ≤ barV α s := by
  have hr := barV_nonneg h0 h
  unfold barV at hr ⊢
  have hs := Real.sq_sqrt (show 0 ≤ s ^ 2 - α ^ 2 by nlinarith)
  have h1 : c - s + √(s ^ 2 - α ^ 2) ≤ √(c ^ 2 - α ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hsc) hr]
  linarith

/-- **The scalar core of Lemma 2.1.** The index `i` is `m - k`. -/
theorem barrier {α S : ℝ} (h0 : 0 < α) (hαS : α < S) {n : ℕ} (c : ℕ → ℝ) (hc : ∀ i, S ≤ c i)
    (G H : ℕ → ℕ → ℝ) (hH0 : ∀ j ≤ n, H 0 j = 0) (hGz : ∀ i, G i 0 = 0) (hHz : ∀ i, H i 0 = 0)
    (hG : ∀ i, ∀ j < n, G i (j + 1) = fmap α (c i + 1) (G i j) ((j + 1 : ℕ) - H i (j + 1)))
    (hH : ∀ i, ∀ j < n, H (i + 1) (j + 1) =
      fmap S (c (i + 1)) (H (i + 1) j) ((j + 1 : ℕ) - G i (j + 1)))
    (hX : ∀ i, ∀ j ≤ n, 0 ≤ (j : ℝ) - H i j ∧ (j : ℝ) - H i j ≤ α)
    (hT : ∀ i, ∀ j ≤ n, 0 ≤ (j : ℝ) - G i j) (i : ℕ) :
    (∀ j ≤ n, 0 ≤ G i j ∧ (j : ℝ) - barV α S ≤ G i j) ∧ ∀ j < n, G i j ≤ G i (j + 1) := by
  -- the step from the bounds for `H i` to those for `G i`
  have step : ∀ i, (∀ j ≤ n, H i j ≤ barV α S - barV α (c i)) →
      (∀ j < n, H i (j + 1) ≤ H i j + 1) →
      (∀ j ≤ n, 0 ≤ G i j ∧ (j : ℝ) - barV α S ≤ G i j) ∧ ∀ j < n, G i j ≤ G i (j + 1) := by
    intro i h1 h2
    have hci := hc i
    have hw := barV_eq h0.le (hαS.le.trans hci)
    have hw0 := barV_nonneg h0.le (hαS.le.trans hci)
    have hw2 := barV_le_half (α := α) (c := c i)
    have hv0 := barV_nonneg h0.le hαS.le
    set V := barV α S
    set w := barV α (c i)
    have p : ∀ j ≤ n, 0 ≤ G i j := by
      intro j
      induction j with
      | zero => intro _; rw [hGz]
      | succ j ih =>
        intro hj
        have a := ih (by omega)
        obtain ⟨x0, x1⟩ := hX i (j + 1) hj
        rw [hG i j (by omega)]
        exact fmap_nonneg x0 (by linarith) (by linarith)
    have mono : ∀ j < n, G i j ≤ G i (j + 1) := by
      intro j
      induction j with
      | zero => intro hj; rw [hGz]; exact p 1 hj
      | succ j ih =>
        intro hj
        have a := ih (by omega)
        obtain ⟨x0, x1⟩ := hX i (j + 1) hj.le
        obtain ⟨y0, y1⟩ := hX i (j + 1 + 1) hj
        have hp := p j (by omega)
        have hh := h2 (j + 1) hj
        rw [hG i (j + 1) hj]
        conv_lhs => rw [hG i j (by omega)]
        refine fmap_mono x0 ?_ y1 a (by linarith) (by linarith)
        push_cast at *; linarith
    refine ⟨fun j => ?_, mono⟩
    induction j with
    | zero => intro hj; rw [hGz]; simpa using hv0
    | succ j ih =>
      intro hj
      refine ⟨p _ hj, ?_⟩
      rcases le_total (((j + 1 : ℕ) : ℝ) - V) 0 with ht | ht
      · exact ht.trans (p _ hj)
      · have a := (ih (by omega)).2
        obtain ⟨x0, x1⟩ := hX i (j + 1) hj
        have hh := h1 (j + 1) hj
        rw [hG i j (by omega)]
        have e : ((j + 1 : ℕ) : ℝ) = j + 1 := by push_cast; ring
        have hcw : 0 < c i - w := by linarith
        refine le_trans ?_ (fmap_mono (q := (((j + 1 : ℕ) : ℝ) - V) - 1)
          (X := ((j + 1 : ℕ) : ℝ) - V + w) (by linarith) (by linarith) x1 (by linarith)
          (by linarith) (by linarith))
        unfold fmap
        set t := ((j + 1 : ℕ) : ℝ) - V
        rw [show c i + 1 + (t - 1) - (t + w) = c i - w by ring, le_div_iff₀ hcw]
        nlinarith [sq_nonneg (t + w - α / 2)]
  have main : ∀ i, (∀ j ≤ n, H i j ≤ barV α S - barV α (c i)) ∧
      (∀ j < n, H i (j + 1) ≤ H i j + 1) := by
    intro i
    induction i with
    | zero =>
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rw [hH0 j hj]; linarith [barV_anti h0.le hαS.le (hc 0)]
      · rw [hH0 j hj.le, hH0 (j + 1) hj]; norm_num
    | succ i ih =>
      obtain ⟨g1, g2⟩ := step i ih.1 ih.2
      have hci := hc (i + 1)
      have hw := barV_eq h0.le (hαS.le.trans hci)
      have hw0 := barV_nonneg h0.le (hαS.le.trans hci)
      have hw2 := barV_le_half (α := α) (c := c (i + 1))
      have hv := barV_eq h0.le hαS.le
      have hv2 := barV_le_half (α := α) (c := S)
      have hvw := barV_anti h0.le hαS.le hci
      set V := barV α S
      set w := barV α (c (i + 1))
      have p : ∀ j ≤ n, 0 ≤ H (i + 1) j := by
        intro j
        induction j with
        | zero => intro _; rw [hHz]
        | succ j ih =>
          intro hj
          have a := ih (by omega)
          have t0 := hT i (j + 1) hj
          have t1 := (g1 (j + 1) hj).2
          rw [hH i j (by omega)]
          exact fmap_nonneg t0 (by linarith) (by linarith)
      constructor
      · intro j
        induction j with
        | zero => intro _; rw [hHz]; linarith
        | succ j ih =>
          intro hj
          have a := ih (by omega)
          have t0 := hT i (j + 1) hj
          have t1 := (g1 (j + 1) hj).2
          have a0 := p j (by omega)
          rw [hH i j (by omega)]
          refine (fmap_mono (q' := V - w) (X' := V) t0 (by linarith) (by linarith) a (by linarith)
            (by linarith)).trans ?_
          unfold fmap
          rw [show c (i + 1) + (V - w) - V = c (i + 1) - w by ring, div_le_iff₀ (by linarith)]
          nlinarith
      · intro j
        induction j with
        | zero =>
          intro hj
          have t0 := hT i 1 hj
          have t1 := (g1 1 hj).2
          have := fmap_le (d := S) (e := c (i + 1)) (q := H (i + 1) 0) t0 (by linarith)
            (by rw [hHz]; linarith)
          have q0 := (g1 1 hj).1
          rw [hH i 0 hj]
          have e := hHz (i + 1)
          push_cast at this t1 ⊢
          linarith
        | succ j ih =>
          intro hj
          have a := ih (by omega)
          have t0 := hT i (j + 1) hj.le
          have t1 := (g1 (j + 1) hj.le).2
          have u0 := hT i (j + 1 + 1) hj
          have u1 := (g1 (j + 1 + 1) hj).2
          have m := g2 (j + 1) hj
          rw [hH i (j + 1) hj]
          conv_rhs => rw [hH i j (by omega)]
          refine fmap_incr hci (p j (by omega)) (p _ hj.le) a t0 u0 ?_ (by linarith) (by linarith)
            (by linarith)
          push_cast at *; linarith
  exact step i (main i).1 (main i).2

end SharpSlope

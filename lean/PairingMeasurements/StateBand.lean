/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: a vector in one band `log (1 + l_A) ~ k` of a pair `A`, seen by the logarithm of a
neighbouring pair `B`. The small spins of `B` are excluded by the overlap of the two pairs (`band_low`), the large ones by the energy `‖(1 + l_B) u‖` (`band_high`).
-/
import PairingMeasurements.SectorForm
import ThreePairings.WordRank

namespace PairingMeasurements.State

open Matrix Finset VolumeGap ConservedQuantity Form ThreePairings
open ThreePairings.Word (norm_pairFun_le rank_low overlap_pair sval_spec)

/-- The hat function of the band `k`. -/
noncomputable def hat (k : ℕ) (l : ℝ) : ℝ := max 0 (1 - |Real.log (1 + l) - k|)

lemma hat_nonneg (k : ℕ) (l : ℝ) : 0 ≤ hat k l := le_max_left _ _

lemma hat_le_one (k : ℕ) (l : ℝ) : hat k l ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (Real.log (1 + l) - k)])

lemma hat_supp {k : ℕ} {l : ℝ} (h : hat k l ≠ 0) : |Real.log (1 + l) - k| < 1 := by
  by_contra h'
  exact h (max_eq_left (by linarith [not_lt.1 h']))

/-- The hat functions are a partition of unity. -/
lemma hat_sum {l : ℝ} (hl : 0 ≤ l) {n : ℕ} (hn : Real.log (1 + l) + 1 < n) : ∑ k ∈ range n, hat k l = 1 := by
  set t := Real.log (1 + l) with ht
  have h0 : 0 ≤ t := Real.log_nonneg (by linarith)
  set j := ⌊t⌋₊ with hj
  have h1 : (j : ℝ) ≤ t := Nat.floor_le h0
  have h2 : t < j + 1 := Nat.lt_floor_add_one t
  have hjn : j + 1 < n := by
    have : ((j + 1 : ℕ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast this
  have hsub : ({j, j + 1} : Finset ℕ) ⊆ range n := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_range.2 (by omega)
    · rw [mem_singleton.1 hx]; exact mem_range.2 hjn
  rw [← sum_subset hsub, sum_pair (by omega)]
  · unfold hat
    rw [← ht, abs_of_nonneg (by linarith), Nat.cast_add, Nat.cast_one, abs_of_neg (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · intro x _ hx
    by_contra h
    have h3 := abs_lt.1 (hat_supp h)
    rw [← ht] at h3
    simp only [mem_insert, mem_singleton, not_or] at hx
    rcases Nat.lt_or_ge x j with h4 | h4
    · have : (x : ℝ) + 1 ≤ j := by exact_mod_cast h4
      linarith [h3.2]
    · have : (j : ℝ) + 1 + 1 ≤ x := by exact_mod_cast (show j + 1 + 1 ≤ x by omega)
      linarith [h3.1]

section Bands

variable {n : ℕ} (a : Fin n → ℕ) (I K L : Fin n)

/-- The operator `f(l_{IK})` on states. -/
noncomputable def op (f : ℝ → ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : EuclideanSpace ℂ (SpinIndex a) := toEuclideanLin (fn a I K f) v

lemma op_mul (f g : ℝ → ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : op a I K f (op a I K g v) = op a I K (fun l => f l * g l) v := by
  unfold op; rw [← Form.act_mul, fn_mul]

lemma op_add (f g : ℝ → ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : op a I K (fun l => f l + g l) v = op a I K f v + op a I K g v := by
  unfold op; rw [← Form.act_add, fn_add]

lemma op_map_add (f : ℝ → ℝ) (v w : EuclideanSpace ℂ (SpinIndex a)) : op a I K f (v + w) = op a I K f v + op a I K f w := map_add _ _ _

lemma op_sum {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) :
    op a I K (fun l => ∑ j ∈ s, f j l) v = ∑ j ∈ s, op a I K (f j) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    unfold op
    rw [fn_const]; simp
  | insert j s hj ih => simp only [sum_insert hj]; rw [op_add, ih]

variable {a I K L}

lemma op_congr (hIK : I ≠ K) {f g : ℝ → ℝ} (h : ∀ l, 0 ≤ l → l ≤ ((a I : ℝ) + a K) / 2 → f l = g l) (v : EuclideanSpace ℂ (SpinIndex a)) :
    op a I K f v = op a I K g v := by
  unfold op
  rw [fn_congr hIK fun x _ h2 _ => h _ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast h2) zero_le_two)]

lemma op_le (hIK : I ≠ K) {f g : ℝ → ℝ} (h : ∀ l, 0 ≤ l → |f l| ≤ |g l|) (v : EuclideanSpace ℂ (SpinIndex a)) : ‖op a I K f v‖ ≤ ‖op a I K g v‖ := by
  refine norm_pairFun_le a I K (f := fun l => (f l : ℂ)) (g := fun l => (g l : ℂ)) (fun i => ?_) v
  rw [Complex.norm_real, Complex.norm_real]
  obtain ⟨x, -, -, -, h2⟩ := sval_spec (a := a) hIK i
  rw [h2]; exact h _ (by positivity)

lemma op_const (c : ℝ) (v : EuclideanSpace ℂ (SpinIndex a)) : op a I K (fun _ => c) v = (c : ℂ) • v := by
  unfold op; rw [fn_const, map_smul, LinearMap.smul_apply, Form.act_one]

lemma op_le_const (hIK : I ≠ K) {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ l, 0 ≤ l → |f l| ≤ c) (v : EuclideanSpace ℂ (SpinIndex a)) : ‖op a I K f v‖ ≤ c * ‖v‖ := by
  refine (op_le hIK (g := fun _ => c) (fun l hl => (h l hl).trans (le_abs_self c)) v).trans ?_
  rw [op_const, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

lemma form_le_op (f g h : ℝ → ℝ) (e : ∀ l, f l = g l * h l) (v : EuclideanSpace ℂ (SpinIndex a)) : form a I K f v ≤ ‖op a I K g v‖ * ‖op a I K h v‖ := by
  have h1 : fn a I K f = fn a I K g * fn a I K h := by rw [fn_mul]; exact congrArg _ (funext e)
  unfold form
  rw [h1, Form.act_mul, Form.inner_act, fn_conj]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

/-- The large spins of the neighbour: `‖log₊ ((1 + l) e^{-x}) u‖² ≤ 4 e^{-x} ‖u‖ ‖(1 + l) u‖`. -/
theorem band_high (hKL : K ≠ L) (x : ℝ) (u : EuclideanSpace ℂ (SpinIndex a)) :
    ‖op a K L (fun l => max 0 (Real.log (1 + l) - x)) u‖ ^ 2 ≤ 4 * Real.exp (-x) * (‖u‖ * ‖op a K L (fun l => 1 + l) u‖) := by
  have h1 : ‖op a K L (fun l => max 0 (Real.log (1 + l) - x)) u‖ ^ 2 ≤ form a K L (fun l => (4 * Real.exp (-x)) * (1 + l)) u := by
    unfold op
    rw [← form_sq]
    refine form_mono hKL (fun y _ _ _ => ?_) u
    set l : ℝ := (y : ℝ) / 2 with hl
    have hl0 : 0 ≤ l := by positivity
    rcases le_total (Real.log (1 + l) - x) 0 with h | h
    · rw [max_eq_left h, mul_zero]; positivity
    · rw [max_eq_right h]
      set t := Real.log (1 + l) - x with ht
      have h2 : Real.exp (-x) * (1 + l) = Real.exp t := by
        rw [ht, sub_eq_add_neg, Real.exp_add, Real.exp_log (by linarith), mul_comm]
      have h3 : Real.exp t = Real.exp (t / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h4 := Real.add_one_le_exp (t / 2)
      rw [mul_assoc, h2, h3]
      nlinarith
  refine h1.trans ?_
  have h2 := form_le_op (a := a) (I := K) (K := L) (fun l => (4 * Real.exp (-x)) * (1 + l)) (fun _ => 4 * Real.exp (-x)) (fun l => 1 + l) (fun _ => rfl) u
  refine h2.trans (le_of_eq ?_)
  rw [op_const, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]

/-- The number of the unit steps below `t`. -/
lemma pos_le_steps {t : ℝ} {n : ℕ} (hn : t ≤ n) : max 0 t ≤ ∑ j ∈ range n, if (j : ℝ) < t then (1 : ℝ) else 0 := by
  rcases le_total t 0 with h | h
  · rw [max_eq_left h]; exact sum_nonneg fun j _ => by split_ifs <;> norm_num
  · rw [max_eq_right h, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    have h1 : range ⌈t⌉₊ ⊆ (range n).filter fun j : ℕ => (j : ℝ) < t := by
      intro j hj
      have h2 := mem_range.1 hj
      exact mem_filter.2 ⟨mem_range.2 (h2.trans_le (Nat.ceil_le.2 hn)), Nat.lt_ceil.1 h2⟩
    have h3 := card_le_card h1
    rw [card_range] at h3
    exact (Nat.le_ceil t).trans (by exact_mod_cast h3)

/-- One overlap: `l_A < e^{x}` and `l_B < e^{y}`, for spins of the size `e^{(x + y + j) / 1}`. -/
lemma step_low (hIK : I ≠ K) (hKL : K ≠ L) (hIL : I ≠ L) {x y X : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : Real.exp X ^ 2 ≤ (a I + 1 : ℝ) * (a L + 1)) {f g : ℝ → ℝ}
    (hf : ∀ l, |f l| ≤ 1) (hg : ∀ l, |g l| ≤ 1) (hf0 : ∀ l, 0 ≤ l → f l ≠ 0 → 1 + l ≤ Real.exp x) (hg0 : ∀ l, 0 ≤ l → g l ≠ 0 → 1 + l ≤ Real.exp y)
    (v : EuclideanSpace ℂ (SpinIndex a)) : ‖op a K L g (op a I K f v)‖ ≤ 4 * Real.exp (x + y - X) * ‖v‖ := by
  have key : ∀ {z : ℝ} (_ : 0 ≤ z) (s t : ℕ), (pairRank s t (range (⌊2 * (Real.exp z - 1)⌋₊ + 1)) : ℝ) ≤ (2 * Real.exp z) ^ 2 := fun {z} hz s t => by
    have h1 := Real.one_le_exp hz
    refine (rank_low s t (by linarith)).trans (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have mem : ∀ {z : ℝ} {w : ℕ}, 1 + (w : ℝ) / 2 ≤ Real.exp z → w ∈ range (⌊2 * (Real.exp z - 1)⌋₊ + 1) := fun {z w} h =>
    mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (by linarith)))
  have h := overlap_pair (a := a) hIK hKL hIL (f := fun l => (f l : ℂ)) (g := fun l => (g l : ℂ)) (fun l => by rw [Complex.norm_real]; exact hf l)
    (fun l => by rw [Complex.norm_real]; exact hg l) (A := range (⌊2 * (Real.exp x - 1)⌋₊ + 1)) (B := range (⌊2 * (Real.exp y - 1)⌋₊ + 1))
    (fun w _ hw => mem (hf0 _ (by positivity) (by exact_mod_cast hw))) (fun w _ hw => mem (hg0 _ (by positivity) (by exact_mod_cast hw))) v
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have hE : 0 < Real.exp X := Real.exp_pos _
  rw [div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul (key hx (a I) (a K)) (key hy (a K) (a L)) (by positivity) (by positivity)
  refine h1.trans ?_
  have h2 : (4 * Real.exp (x + y - X)) ^ 2 * Real.exp X ^ 2 = (2 * Real.exp x) ^ 2 * (2 * Real.exp y) ^ 2 := by
    rw [Real.exp_sub, Real.exp_add]; field_simp; ring
  rw [← h2]
  exact mul_le_mul_of_nonneg_left hX (by positivity)

/-- The small spins of the neighbour, on a vector `u` in the band `k` of `A`. -/
theorem band_low (hIK : I ≠ K) (hKL : K ≠ L) (hIL : I ≠ L) {X : ℝ} (hX : Real.exp X ^ 2 ≤ (a I + 1 : ℝ) * (a L + 1)) (k : ℕ) (v : EuclideanSpace ℂ (SpinIndex a)) :
    ‖op a K L (fun l => max 0 (X - k - Real.log (1 + l))) (op a I K (hat k) v)‖ ≤ 24 * ‖op a I K (hat k) v‖ := by
  classical
  set u := op a I K (hat k) v with hu
  set g : ℕ → ℝ → ℝ := fun j l => if (j : ℝ) < X - k - Real.log (1 + l) then 1 else 0 with hg
  set n := ⌈X⌉₊ with hn
  have e1 : ‖op a K L (fun l => max 0 (X - k - Real.log (1 + l))) u‖ ≤ ‖op a K L (fun l => ∑ j ∈ range n, g j l) u‖ := by
    refine op_le hKL (fun l hl => ?_) u
    rw [abs_of_nonneg (le_max_left _ _)]
    have h0 : 0 ≤ Real.log (1 + l) := Real.log_nonneg (by linarith)
    exact (pos_le_steps (by linarith [Nat.le_ceil X, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).trans (le_abs_self _)
  set f : ℝ → ℝ := fun l => if |Real.log (1 + l) - k| < 1 then 1 else 0 with hf
  have e2 : op a I K f u = u := by
    rw [hu, op_mul]
    congr 1
    funext l
    by_cases h : hat k l = 0
    · rw [h, mul_zero]
    · rw [hf]; simp only [hat_supp h, ite_true, one_mul]
  have e3 : ∀ j : ℕ, ‖op a K L (g j) u‖ ≤ 12 * (1 / 2) ^ j * ‖u‖ := by
    intro j
    rcases lt_or_ge (X - k - j) 0 with h | h
    · have : op a K L (g j) u = op a K L (fun _ => 0) u := by
        refine op_congr hKL (fun l hl _ => ?_) u
        have h0 : 0 ≤ Real.log (1 + l) := Real.log_nonneg (by linarith)
        exact ite_eq_right (by intro h'; linarith)
      rw [this, op_const]; simp only [Complex.ofReal_zero, zero_smul, norm_zero]; positivity
    · rw [← e2]
      have h1 := step_low hIK hKL hIL (x := k + 1) (y := X - k - j) (by positivity) h hX (f := f) (g := g j)
        (fun l => by rw [hf]; dsimp only; split_ifs <;> norm_num) (fun l => by rw [hg]; dsimp only; split_ifs <;> norm_num)
        (fun l hl h' => by
          have h2 : |Real.log (1 + l) - k| < 1 := by by_contra h3; exact h' (ite_eq_right h3)
          rw [← Real.log_le_iff_le_exp (by linarith)]; linarith [(abs_lt.1 h2).2])
        (fun l hl h' => by
          have h2 : (j : ℝ) < X - k - Real.log (1 + l) := by by_contra h3; exact h' (ite_eq_right h3)
          rw [← Real.log_le_iff_le_exp (by linarith)]; linarith) u
      rw [e2] at h1 ⊢
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h2 : (k : ℝ) + 1 + (X - k - j) - X = 1 + j * (-1) := by ring
      rw [h2, Real.exp_add, Real.exp_nat_mul]
      have h3 : Real.exp (-1) ≤ 1 / 2 := by linarith [Real.exp_neg_one_lt_d9]
      have h4 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h5 := pow_le_pow_left₀ (Real.exp_pos _).le h3 j
      have h6 := mul_le_mul h4 h5 (by positivity) (by norm_num)
      linarith
  refine e1.trans ?_
  rw [op_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => e3 j).trans ?_)
  rw [← sum_mul, ← mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h := sum_geometric_two_le n
  linarith

/-- **One band.** The sum of the two logarithms on a vector in the band `k` of `A`, from its norm and its energy in `B`. -/
theorem band_sum (hIK : I ≠ K) (hKL : K ≠ L) (hIL : I ≠ L) {X : ℝ} (hX : Real.exp X ^ 2 ≤ (a I + 1 : ℝ) * (a L + 1)) (hz : Real.log (1 + ((a K : ℝ) + a L) / 2) ≤ X + 1) (k : ℕ)
    (v : EuclideanSpace ℂ (SpinIndex a)) : ‖op a I K (fun l => Real.log (1 + l)) (op a I K (hat k) v) + op a K L (fun l => Real.log (1 + l) - X) (op a I K (hat k) v)‖ ≤
      (25 + min (k + 1 : ℝ) (max 0 (X - k))) * ‖op a I K (hat k) v‖ + 2 * √(Real.exp (2 * (k - X)) * (‖op a I K (hat k) v‖ * ‖op a K L (fun l => 1 + l) (op a I K (hat k) v)‖)) := by
  set u := op a I K (hat k) v with hu
  have e1 : op a I K (fun l => Real.log (1 + l)) u + op a K L (fun l => Real.log (1 + l) - X) u =
      op a I K (fun l => Real.log (1 + l) - k) u + (op a K L (fun l => max 0 (Real.log (1 + l) - (X - k))) u +
        (-1 : ℂ) • op a K L (fun l => max 0 (X - k - Real.log (1 + l))) u) := by
    have h1 : op a I K (fun l => Real.log (1 + l)) u = op a I K (fun l => Real.log (1 + l) - k) u + (k : ℂ) • u := by
      have h := op_const (a := a) (I := I) (K := K) (k : ℝ) u
      rw [Complex.ofReal_natCast] at h
      rw [← h, ← op_add]; congr 1; funext l; ring
    have h2 : op a K L (fun l => max 0 (Real.log (1 + l) - (X - k))) u =
        op a K L (fun l => Real.log (1 + l) - X) u + ((k : ℂ) • u + op a K L (fun l => max 0 (X - k - Real.log (1 + l))) u) := by
      have h := op_const (a := a) (I := K) (K := L) (k : ℝ) u
      rw [Complex.ofReal_natCast] at h
      rw [← h, ← op_add, ← op_add]; congr 1; funext l
      rcases le_total (Real.log (1 + l) - (X - k)) 0 with h' | h'
      · rw [max_eq_left h', max_eq_right (by linarith)]; ring
      · rw [max_eq_right h', max_eq_left (by linarith)]; ring
    rw [h1, h2, neg_one_smul]; abel
  have e2 : ‖op a I K (fun l => Real.log (1 + l) - k) u‖ ≤ 1 * ‖u‖ := by
    rw [hu, op_mul, one_mul]
    refine op_le hIK (fun l _ => ?_) v
    by_cases h : hat k l = 0
    · rw [h, mul_zero]
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hat_supp h).le
  have e3 := band_low hIK hKL hIL hX k v
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hu0 := norm_nonneg u
  have e4 : ‖op a K L (fun l => max 0 (Real.log (1 + l) - (X - k))) u‖ ≤ min (k + 1 : ℝ) (max 0 (X - k)) * ‖u‖ + 2 * √(Real.exp (2 * (k - X)) * (‖u‖ * ‖op a K L (fun l => 1 + l) u‖)) := by
    have hs : 0 ≤ 2 * √(Real.exp (2 * (k - X)) * (‖u‖ * ‖op a K L (fun l => 1 + l) u‖)) := by positivity
    rcases le_total (k + 1 : ℝ) (max 0 (X - k)) with h | h
    · rw [min_eq_left h]
      have h1 : op a K L (fun l => max 0 (Real.log (1 + l) - (X - k))) u = op a K L (fun l => min (k + 1 : ℝ) (max 0 (Real.log (1 + l) - (X - k)))) u := op_congr hKL (fun l hl h' => by
        have h2 : Real.log (1 + l) ≤ Real.log (1 + ((a K : ℝ) + a L) / 2) := Real.log_le_log (by linarith) (by linarith)
        rw [min_eq_right (max_le (by linarith) (by linarith))]) u
      rw [h1]
      have h3 := op_le_const (a := a) hKL (f := fun l => min (k + 1 : ℝ) (max 0 (Real.log (1 + l) - (X - k)))) (by linarith : (0 : ℝ) ≤ k + 1) (fun l _ => by
        rw [abs_of_nonneg (le_min (by linarith) (le_max_left _ _))]; exact min_le_left _ _) u
      linarith
    · rw [min_eq_right h]
      have h1 : ‖op a K L (fun l => max 0 (Real.log (1 + l) - (X - k))) u‖ ≤ ‖op a K L (fun l => max 0 (X - k) + max 0 (Real.log (1 + l) - 2 * (X - k))) u‖ := op_le hKL (fun l _ => by
        have m1 := le_max_left 0 (X - k); have m2 := le_max_right 0 (X - k)
        have m3 := le_max_left 0 (Real.log (1 + l) - 2 * (X - k)); have m4 := le_max_right 0 (Real.log (1 + l) - 2 * (X - k))
        rw [abs_of_nonneg (le_max_left _ _), abs_of_nonneg (by linarith)]
        exact max_le (by linarith) (by linarith)) u
      rw [op_add, op_const] at h1
      refine h1.trans ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
      · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h := band_high hKL (2 * (X - k)) u
        rw [show -(2 * (X - k)) = 2 * (k - X) by ring] at h
        linarith
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have h5 := norm_add_le (op a K L (fun l => max 0 (Real.log (1 + l) - (X - k))) u) ((-1 : ℂ) • op a K L (fun l => max 0 (X - k - Real.log (1 + l))) u)
  rw [norm_smul, norm_neg, norm_one, one_mul] at h5
  linarith

end Bands

end PairingMeasurements.State

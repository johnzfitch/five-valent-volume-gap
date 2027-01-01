/-
Compactness of the finite operators in the half-strip, part 4: an array at a point is a sum of its mixed differences. With the
errors of the links collected at the sources this is a difference of two integrals, against the output and against the input.
-/
import HalfStrip.CompactStep
import SquareRootGrowth.DiamCell

namespace HalfStrip

open MeasureTheory Set VolumeGap UniformGap SquareRootGrowth SquareRootGrowth.Diam

/-- The relative error of a link of the pair `(a₄, a₅)`. -/
noncomputable def dX (c : Spins) (t : ℝ) : ℝ := 2 / c.b * (xk c t - c.b / 2)
/-- The relative error of a link of the pair `(a₂, a₃)`. -/
noncomputable def dY (c : Spins) (t : ℝ) : ℝ := 2 / c.b * (yl c t - c.b / 2)

/-- The errors of the links at the source with the cell `(j, m)`, in the rectangle of the cells `j < I`, `m < N`. -/
noncomputable def vv (c : Spins) (I N j m : ℕ) : ℝ :=
  dX c ((j : ℝ) + m + 1) + (if j + 1 < I ∧ m + 1 < N then dX c ((j : ℝ) + m + 2) else 0)
    - (if j + 1 < I then dY c ((c.S : ℝ) / 2 + j - m + 1) else 0) - (if m + 1 < N then dY c ((c.S : ℝ) / 2 + j - m) else 0)

/-- A mixed difference vanishes where there is no output. -/
lemma czZ_off {c : Spins} (hc : Fit c) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) {j m : ℕ} (hm : m < MM c.S) (h : (j, m) ∉ cls c) :
    czZ c w j m = 0 := by
  have hm' : 2 * m ≤ c.S := by unfold MM at hm; omega
  have hS := hc.pos
  have p1 := hc.k_even
  have p2 := hc.l_mod
  have lz : ∀ {b n t : ℝ}, t = n ∨ t = b → √(linkSq b n t) = 0 := by
    intro b n t h; unfold linkSq; rcases h with rfl | rfl <;> simp
  rw [mem_cls hc] at h
  have t1 : xk c ((j : ℝ) + m + 1) * w (j + 1) (m + 1) = 0 := by
    by_cases hn : (j + 1, m + 1) ∈ nds c
    · rw [mem_nds hc] at hn
      have e : 2 * (j : ℤ) + 2 * m + 2 = |(c.a₄ : ℤ) - c.a₅| := by
        push_cast at hn; rcases abs_cases ((c.a₄ : ℤ) - c.a₅) with h' | h' <;> omega
      have e' : 2 * (j : ℝ) + 2 * m + 2 = |(c.a₄ : ℝ) - c.a₅| := by exact_mod_cast e
      unfold xk; rw [lz (.inl (by unfold Spins.n; linarith)), zero_mul]
    · rw [hw _ _ hn, mul_zero]
  have t2 : xk c ((j : ℝ) + m) * w j m = 0 := by
    by_cases hn : (j, m) ∈ nds c
    · rw [mem_nds hc] at hn
      have e : 2 * j + 2 * m = c.a₄ + c.a₅ + 2 := by omega
      have e' : 2 * (j : ℝ) + 2 * m = c.a₄ + c.a₅ + 2 := by exact_mod_cast e
      unfold xk; rw [lz (.inr (by unfold Spins.b; linarith)), zero_mul]
    · rw [hw _ _ hn, mul_zero]
  have t3 : yl c (ll c.S j m) * w j (m + 1) = 0 := by
    by_cases hn : (j, m + 1) ∈ nds c
    · rw [mem_nds hc] at hn
      have e : c.S + 2 * j = c.a₂ + c.a₃ + 2 + 2 * m := by push_cast at hn; omega
      have e' : (c.S : ℝ) + 2 * j = c.a₂ + c.a₃ + 2 + 2 * m := by exact_mod_cast e
      unfold yl; rw [lz (.inr (by unfold Spins.a ll; linarith)), zero_mul]
    · rw [hw _ _ hn, mul_zero]
  have t4 : yl c (ll c.S j m + 1) * w (j + 1) m = 0 := by
    by_cases hn : (j + 1, m) ∈ nds c
    · rw [mem_nds hc] at hn
      have e : (c.S : ℤ) + 2 * j - 2 * m + 2 = |(c.a₂ : ℤ) - c.a₃| := by
        push_cast at hn; rcases abs_cases ((c.a₂ : ℤ) - c.a₃) with h' | h' <;> omega
      have e' : (c.S : ℝ) + 2 * j - 2 * m + 2 = |(c.a₂ : ℝ) - c.a₃| := by exact_mod_cast e
      unfold yl; rw [lz (.inl (by unfold Spins.m ll; linarith)), zero_mul]
    · rw [hw _ _ hn, mul_zero]
  unfold czZ
  rw [t1, t2, t3, t4]; ring

lemma shift_sum (g : ℕ → ℝ) (h0 : g 0 = 0) (I : ℕ) :
    ∑ j ∈ Finset.range I, g j = ∑ j ∈ Finset.range I, if j + 1 < I then g (j + 1) else 0 := by
  rcases I with _ | I
  · simp
  · rw [Finset.sum_range_succ', h0, add_zero, Finset.sum_range_succ, ite_eq_right (lt_irrefl _), add_zero]
    exact Finset.sum_congr rfl fun j hj => (ite_eq_left (by have := Finset.mem_range.1 hj; omega)).symm

lemma mix_sum (w : ℕ → ℕ → ℝ) (h0 : ∀ l, w 0 l = 0) (h1 : ∀ i, w i 0 = 0) (I N : ℕ) :
    ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range N, mix w j m = w I N := by
  have e : ∀ j, ∑ m ∈ Finset.range N, mix w j m = w (j + 1) N - w j N := by
    intro j
    have := Finset.sum_range_sub (fun m => w (j + 1) m - w j m) N
    rw [h1, h1, sub_zero, sub_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun m _ => by unfold mix; ring
  simp_rw [e]
  rw [Finset.sum_range_sub (fun j => w j N), h0, sub_zero]

/-- **An array as a sum over a rectangle**, with the link errors collected at the sources. -/
theorem sum_id {c : Spins} (hb : c.b ≠ 0) {w : ℕ → ℕ → ℝ} (h0 : ∀ l, w 0 l = 0) (h1 : ∀ i, w i 0 = 0) (I N : ℕ) :
    w I N = (∑ j ∈ Finset.range I, ∑ m ∈ Finset.range N, 2 / c.b * czZ c w j m) -
      ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range N, w (j + 1) (m + 1) * vv c I N j m := by
  have e : ∀ j m, mix w j m = 2 / c.b * czZ c w j m - (dX c ((j : ℝ) + m + 1) * w (j + 1) (m + 1) + dX c ((j : ℝ) + m) * w j m
      - dY c (ll c.S j m) * w j (m + 1) - dY c (ll c.S j m + 1) * w (j + 1) m) := by
    intro j m; unfold mix czZ dX dY; field_simp; ring
  have s2 : ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range N, dX c ((j : ℝ) + m) * w j m = ∑ j ∈ Finset.range I,
      ∑ m ∈ Finset.range N, w (j + 1) (m + 1) * (if j + 1 < I ∧ m + 1 < N then dX c ((j : ℝ) + m + 2) else 0) := by
    rw [shift_sum (fun j => ∑ m ∈ Finset.range N, dX c ((j : ℝ) + m) * w j m) (by simp [h0])]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [shift_sum (fun m => dX c (((j + 1 : ℕ) : ℝ) + m) * w (j + 1) m) (by simp [h1])]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [hj, true_and, mul_ite, mul_zero]
      refine if_congr Iff.rfl ?_ rfl
      rw [mul_comm]; congr 2; push_cast; ring
    · simp [hj]
  have s3 : ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range N, dY c (ll c.S j m) * w j (m + 1) = ∑ j ∈ Finset.range I,
      ∑ m ∈ Finset.range N, w (j + 1) (m + 1) * (if j + 1 < I then dY c ((c.S : ℝ) / 2 + j - m + 1) else 0) := by
    rw [shift_sum (fun j => ∑ m ∈ Finset.range N, dY c (ll c.S j m) * w j (m + 1)) (by simp [h0])]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_comm]; congr 2; unfold ll; push_cast; ring
    · simp
  have s4 : ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range N, dY c (ll c.S j m + 1) * w (j + 1) m = ∑ j ∈ Finset.range I,
      ∑ m ∈ Finset.range N, w (j + 1) (m + 1) * (if m + 1 < N then dY c ((c.S : ℝ) / 2 + j - m) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [shift_sum (fun m => dY c (ll c.S j m + 1) * w (j + 1) m) (by simp [h1])]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [mul_comm]; congr 2; unfold ll; push_cast; ring
    · simp
  have s1 : ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range N, w (j + 1) (m + 1) * vv c I N j m =
      ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range N, dX c ((j : ℝ) + m + 1) * w (j + 1) (m + 1)
      + ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range N, dX c ((j : ℝ) + m) * w j m
      - ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range N, dY c (ll c.S j m) * w j (m + 1)
      - ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range N, dY c (ll c.S j m + 1) * w (j + 1) m := by
    rw [s2, s3, s4]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    unfold vv; ring
  rw [s1, ← mix_sum w h0 h1 I N]
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- The multiplier of the output. -/
noncomputable def ph (S I N j m : ℕ) : ℝ := if j < I ∧ m < N then 2 / √(Do S j m * ar S j m) else 0
/-- The multiplier of the input. -/
noncomputable def ps (c : Spins) (I N j m : ℕ) : ℝ :=
  if (j + 1, m + 1) ∈ nds c ∧ j < I ∧ m < N then √(Ds c.S (j + 1) (m + 1) / ar c.S j m) * vv c I N j m else 0

/-- Sums over a rectangle as sums over all columns. -/
lemma rect_sum (f : ℕ → ℕ → ℝ) {I N M : ℕ} (hN : N ≤ M) : ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range N, f j m =
    ∑ j ∈ Finset.range I, ∑ m ∈ Finset.range M, if j < I ∧ m < N then f j m else 0 := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  simp only [hj', true_and]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega

/-- **An array as two integrals.** -/
theorem arr_integral {c : Spins} (hc : Fit c) (hb : 0 < c.b) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) (I : ℕ) {N : ℕ} (hN : N ≤ MM c.S) :
    w I N = (∫ p in strip, outF c w (iS c.S p.1) (iT c.S p.2) * ph c.S I N (iS c.S p.1) (iT c.S p.2)) -
      ∫ p in strip, inF c.S w (iS c.S p.1) (iT c.S p.2) * ps c I N (iS c.S p.1) (iT c.S p.2) := by
  have z : ∀ i l, i = 0 ∨ l = 0 → w i l = 0 := fun i l h => hw i l fun hp => by have := (mem_nds hc).1 hp; omega
  have h1 := (step_integral c.S (fun j m => outF c w j m * ph c.S I N j m) I fun j m hj _ => by
    unfold ph; rw [ite_eq_right (by omega), mul_zero]).2
  have h2 := (step_integral c.S (fun j m => inF c.S w j m * ps c I N j m) I fun j m hj _ => by
    unfold ps; rw [ite_eq_right (by omega), mul_zero]).2
  rw [h1, h2, sum_id hb.ne' (fun l => z _ _ (.inl rfl)) (fun l => z _ _ (.inr rfl)) I N, rect_sum _ hN,
    rect_sum (fun j m => w (j + 1) (m + 1) * vv c I N j m) hN]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m hm => ?_
    have hm := Finset.mem_range.1 hm
    have ha := ar_pos c.S j hm
    have hD := Do_pos c.S j m
    unfold ph outF
    split_ifs with g1 g2 g2
    · rw [Real.sqrt_mul hD.le]
      have p1 := Real.sqrt_pos.2 ha; have p2 := Real.sqrt_pos.2 hD
      have p3 := Real.sq_sqrt ha.le
      field_simp; rw [p3]
    · rw [czZ_off hc hw hm g2]; ring
    · ring
    · ring
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m hm => ?_
    have hm := Finset.mem_range.1 hm
    have ha := ar_pos c.S j hm
    have hD := Ds_pos c.S (j + 1) (m + 1)
    unfold ps inF
    by_cases g1 : j < I ∧ m < N
    · by_cases g2 : (j + 1, m + 1) ∈ nds c
      · rw [ite_eq_left g1, ite_eq_left ⟨g2, g1⟩, Real.sqrt_mul hD.le, Real.sqrt_div hD.le]
        have p1 := Real.sqrt_pos.2 ha; have p2 := Real.sqrt_pos.2 hD
        have p3 := Real.sq_sqrt ha.le
        field_simp; rw [p3]
      · rw [ite_eq_left g1, hw _ _ g2]; ring
    · rw [ite_eq_right g1, ite_eq_right fun h => g1 h.2]; ring

end HalfStrip

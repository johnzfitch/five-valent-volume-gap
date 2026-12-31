/-
"The Cost of Lower Degrees in the Five-Spin Problem", (7.1): the squared links of the two endpoint
measures. The weight at the top is `rayZ d * rayZ a`; its links are found by induction on `a`, as in
`SharpSlope/ExtLink.lean`: times `(a+2)² - y²` the weight for `a + 2` is the weight for `a`.
-/
import SharpSlope.ExtLink

namespace LowerDegrees

open Finset Polynomial ThreeSpin SharpSlope

/-- The weight `z₊`. -/
def endsTop (d a : ℕ) (y : ℤ) : ℚ := rayZ d y * rayZ a y

def endsTopU (d a i : ℕ) : ℚ := (i + 1) * ((d : ℚ) + a + 1 - i) * (a - i) * (d - i) /
  (((d : ℚ) + a - 2 * i - 1) * (d + a - 2 * i + 1))

theorem evenW_rayZ (a : ℕ) : EvenW (nodes a) (rayZ a) := by
  have := evenW_restWeight (le_refl a) 0 0
  have e : restWeight a 0 a 0 = rayZ a := funext fun y => restWeight_self y
  rwa [e] at this

theorem evenW_endsTop {d a : ℕ} (h : a ≤ d) (hp : a % 2 = d % 2) : EvenW (nodes a) (endsTop d a) := by
  have h1 := evenW_rayZ a
  have h2 := evenW_rayZ d
  have hs := nodes_subset h hp
  exact ⟨h1.neg_mem, fun y hy => by unfold endsTop; rw [h1.even y hy, h2.even y (hs hy)],
    fun y hy => mul_pos (h2.pos y (hs hy)) (h1.pos y hy)⟩

theorem ends_mass (a e : ℕ) : ∑ y ∈ nodes a, endsTop (a + 2 * e) a y = ((2 * a + 2 * e).choose (a + e) : ℚ) := by
  have h : (2 * a + 2 * e).choose (a + e) =
      ∑ i ∈ range (a + 1), (a + 2 * e).choose (e + i) * a.choose i := by
    rw [show 2 * a + 2 * e = a + (a + 2 * e) by ring, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have : ∑ k ∈ range (a + e).succ, a.choose k * (a + 2 * e).choose (a + e - k) =
        ∑ k ∈ range (a + 1), a.choose k * (a + 2 * e).choose (a + e - k) := by
      symm
      refine sum_subset (fun x hx => by rw [mem_range] at *; omega) fun x _ hx => ?_
      rw [mem_range] at hx
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    rw [this, ← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show a + 1 - 1 - i = a - i by omega, Nat.choose_symm (by omega : i ≤ a),
      show a + e - (a - i) = e + i by omega, mul_comm]
  rw [h, sum_nodes]
  push_cast
  refine sum_congr rfl fun i hi => ?_
  unfold endsTop
  rw [rayZ_node]
  congr 1
  unfold rayZ
  congr 2
  push_cast; omega

theorem ends_mass_ratio (N : ℕ) : ((2 * (N + 1)).choose (N + 1) : ℚ) * (N + 1) = 2 * (2 * N + 1) * (2 * N).choose N := by
  have := Nat.succ_mul_centralBinom_succ N
  unfold Nat.centralBinom at this
  have : ((N : ℚ) + 1) * ((2 * (N + 1)).choose (N + 1)) = 2 * (2 * N + 1) * ((2 * N).choose N) := by
    exact_mod_cast this
  linarith

/-- `Z_{a+2}(y) ((a+2)² - y²) = 4 (a+1) (a+2) Z_a(y)`. -/
theorem ends_rayZ_two {a : ℕ} {y : ℤ} (hy : y ∈ nodes a) :
    rayZ a y = 1 / (4 * ((a : ℚ) + 1) * (a + 2)) * (((a : ℚ) + 2) ^ 2 - (y : ℚ) ^ 2) * rayZ (a + 2) y := by
  have h1 := rayZ_up hy
  have hy' : y + 1 ∈ nodes (a + 1) := by rw [mem_nodes] at *; push_cast; omega
  have h2 := rayZ_down hy'
  rw [show y + 1 + -1 = y by ring] at h2
  push_cast at h1 h2
  rw [show a + 1 + 1 = a + 2 by ring] at h2
  have e : ((a : ℚ) + 2) ^ 2 - (y : ℚ) ^ 2 = (a + 2 + y) * (a + 2 - y) := by ring
  rw [e]
  have a1 : (a : ℚ) + 1 ≠ 0 := by positivity
  have a2 : (a : ℚ) + 2 ≠ 0 := by positivity
  field_simp
  linear_combination (-2 * ((a : ℚ) + 2)) * h1 - ((a : ℚ) + 2 + y) * h2

theorem ends_link_step {a d : ℕ} (had : a + 2 ≤ d) (hp : a % 2 = d % 2)
    (h : ∀ i ≤ a, normOP (nodes a) (endsTop d a) (i + 1) / normOP (nodes a) (endsTop d a) i = endsTopU d a i) :
    ∀ i ≤ a + 2, normOP (nodes (a + 2)) (endsTop d (a + 2)) (i + 1) /
      normOP (nodes (a + 2)) (endsTop d (a + 2)) i = endsTopU d (a + 2) i := by
  have hE := evenW_endsTop (d := d) (a := a + 2) had (by omega)
  have hF := evenW_endsTop (d := d) (a := a) (by omega) hp
  have hle := le_of_mem_nodes (a := a + 2) (d := (a : ℚ) + 2) (by push_cast; rfl)
  have hcard := card_filter_nodes (a + 2)
  push_cast at hcard
  have hpos : ∀ j ≤ a + 2, 0 < (opPoly (nodes (a + 2)) (endsTop d (a + 2)) j).eval ((a : ℚ) + 2) :=
    fun j hj => hE.eval_pos hle (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℚ, c = 1 / (4 * ((a : ℚ) + 1) * (a + 2)) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  set Y := rat (nodes (a + 2)) (endsTop d (a + 2)) (a + 2) with hY
  set u := fun j => normOP (nodes (a + 2)) (endsTop d (a + 2)) (j + 1) /
    normOP (nodes (a + 2)) (endsTop d (a + 2)) j with hu
  have hYp : ∀ j ≤ a + 1, 0 < Y j := fun j hj => div_pos (hpos _ (by omega)) (hpos _ (by omega))
  have hYs : ∀ j ≤ a + 1, Y (j + 1) = a + 2 - u j / Y j := fun j hj =>
    rat_succ (hpos _ (by omega)).ne'
  have hsum : ∀ f : ℤ → ℚ, c * ∑ y ∈ nodes (a + 2), ((a : ℚ) + 2 + y) * (a + 2 - y) * endsTop d (a + 2) y * f y =
      ∑ y ∈ nodes a, endsTop d a y * f y := by
    intro f
    symm
    rw [mul_sum]
    refine (sum_congr rfl fun y hy => ?_).trans (sum_subset
      (f := fun y : ℤ => c * (((a : ℚ) + 2 + y) * (a + 2 - y) * endsTop d (a + 2) y * f y))
      (nodes_subset (a := a) (b := a + 2) (by omega) (by omega)) fun y hy hy' => ?_)
    · unfold endsTop
      rw [ends_rayZ_two hy, ← hc]; ring
    · have : y = a + 2 ∨ y = -(a + 2) := by rw [mem_nodes] at hy hy'; push_cast at hy; omega
      rcases this with rfl | rfl <;> (push_cast; ring)
  have hn : ∀ j ≤ a + 1, normOP (nodes a) (endsTop d a) j =
      c * (Y j * Y (j + 1) * normOP (nodes (a + 2)) (endsTop d (a + 2)) j) := by
    intro j hj
    have p0 := (hpos j (by omega)).ne'
    have p1 := (hpos (j + 1) (by omega)).ne'
    have e : (opPoly (nodes (a + 2)) (endsTop d (a + 2)) (j + 2)).eval ((a : ℚ) + 2) =
        Y j * Y (j + 1) * (opPoly (nodes (a + 2)) (endsTop d (a + 2)) j).eval ((a : ℚ) + 2) := by
      rw [hY]; unfold rat; field_simp
    obtain ⟨q, hq, hop, -⟩ := hE.quadratic j (d := (a : ℚ) + 2) (e := (a : ℚ) + 2) (κ := 0)
      (b := -(Y j * Y (j + 1))) (by positivity) (by rw [e]; ring) (by rw [e]; ring)
    have hip : ∀ r, ip (nodes a) (endsTop d a) q r =
        c * ip (nodes (a + 2)) (fun y => ((a : ℚ) + 2 + y) * (a + 2 - y) * endsTop d (a + 2) y) q r :=
      fun r => (hsum _).symm
    have hqe : opPoly (nodes a) (endsTop d a) j = q := (hF.isOP j).unique hF.pos
      (by rw [card_nodes]; omega) (hop.congr (c := c) fun r => by rw [hip])
    have e2 : ip (nodes (a + 2)) (fun y => ((a : ℚ) + 2 + y) * (a + 2 - y) * endsTop d (a + 2) y) q q =
        -ip (nodes (a + 2)) (endsTop d (a + 2)) ((X + C ((a : ℚ) + 2)) * (X - C ((a : ℚ) + 2)) * q) q := by
      unfold ip; rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by
        simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C]; ring
    have o : ∀ i, j < i → ip (nodes (a + 2)) (endsTop d (a + 2)) q
        (opPoly (nodes (a + 2)) (endsTop d (a + 2)) i) = 0 := fun i hi => by
      rw [ip_comm]; exact (hE.isOP i).orth q (by rw [hop.degree]; exact_mod_cast hi)
    rw [normOP_eq_ip, hqe, hip, e2, hq, ip_comm, ip_add, ip_add, ip_C, ip_C, o _ (by omega),
      o _ (by omega), ip_comm q, (hE.isOP j).ip_monic hop.monic hop.deg, ← normOP_eq_ip]
    ring
  have hN : ∀ j ≤ a + 2, normOP (nodes (a + 2)) (endsTop d (a + 2)) j ≠ 0 := fun j hj =>
    (hE.norm_pos (by rw [card_nodes]; omega)).ne'
  have hd2 : (a : ℚ) + 2 ≤ d := by exact_mod_cast had
  have y0 : Y 0 = a + 2 := rat_zero _ _ _
  -- the first ratio from the total mass
  have y1 : Y 1 = (a + 1) * ((d : ℚ) + a + 2) / (d + a + 1) := by
    obtain ⟨e, rfl⟩ : ∃ e, d = a + 2 * (e + 1) := ⟨(d - a) / 2 - 1, by omega⟩
    have m0 : normOP (nodes a) (endsTop (a + 2 * (e + 1)) a) 0 = ((2 * (a + e + 1)).choose (a + e + 1) : ℚ) := by
      have := ends_mass a (e + 1)
      rw [show 2 * a + 2 * (e + 1) = 2 * (a + e + 1) by ring, show a + (e + 1) = a + e + 1 by ring] at this
      rw [← this]; simp [normOP, monicOP]
    have m1 : normOP (nodes (a + 2)) (endsTop (a + 2 * (e + 1)) (a + 2)) 0 =
        ((2 * (a + e + 1 + 1)).choose (a + e + 1 + 1) : ℚ) := by
      have := ends_mass (a + 2) e
      rw [show 2 * (a + 2) + 2 * e = 2 * (a + e + 1 + 1) by ring, show a + 2 + e = a + e + 1 + 1 by ring,
        show a + 2 + 2 * e = a + 2 * (e + 1) by ring] at this
      rw [← this]; simp [normOP, monicOP]
    have r := ends_mass_ratio (a + e + 1)
    have h0 := hn 0 (by omega)
    rw [m0, m1, y0, hc] at h0
    have P : (0 : ℚ) < ((2 * (a + e + 1)).choose (a + e + 1) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    push_cast at r h0 ⊢
    obtain ⟨p, hp'⟩ : ∃ p, p = ((2 * (a + e + 1)).choose (a + e + 1) : ℚ) := ⟨_, rfl⟩
    obtain ⟨p', hp''⟩ : ∃ p, p = ((2 * (a + e + 1 + 1)).choose (a + e + 1 + 1) : ℚ) := ⟨_, rfl⟩
    rw [← hp'] at r h0 P
    rw [← hp''] at r h0
    have a1 : (0 : ℚ) < a + 1 := by positivity
    have a2 : (0 : ℚ) < a + 2 := by positivity
    have a3 : (0 : ℚ) < (a : ℚ) + e + 1 + 1 := by positivity
    have h0' : p * (4 * (a + 1)) = Y 1 * p' := by rw [h0]; field_simp
    rw [eq_div_iff (by positivity)]
    refine mul_right_cancel₀ (by positivity : p * 4 ≠ 0) ?_
    linear_combination (-2 * Y 1) * r - 2 * ((a : ℚ) + e + 1 + 1) * h0'
  have form : ∀ j ≤ a + 1, Y j = (a + 2 - j) * ((d : ℚ) + a + 3 - j) / (d + a + 3 - 2 * j) ∧
      Y (j + 1) = (a + 1 - j) * ((d : ℚ) + a + 2 - j) / (d + a + 1 - 2 * j) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by rw [y0]; push_cast; rw [eq_div_iff (by linarith [(Nat.cast_nonneg a : (0 : ℚ) ≤ a)])]; ring, ?_⟩
      rw [y1]; push_cast; ring
    | succ j ih =>
      intro hj
      obtain ⟨i0, i1⟩ := ih (by omega)
      have hj' : ((j : ℚ)) + 1 ≤ a + 1 := by exact_mod_cast hj
      have ha0 : (0 : ℚ) ≤ a := Nat.cast_nonneg a
      have hj0 : (0 : ℚ) ≤ j := Nat.cast_nonneg j
      have n1 : (0 : ℚ) < d + a + 1 - 2 * j := by linarith
      have n2 : (0 : ℚ) < d + a - 1 - 2 * j := by linarith
      refine ⟨by rw [i1]; push_cast; congr 1 <;> ring, ?_⟩
      have l := h j (by omega)
      rw [hn (j + 1) hj, hn j (by omega)] at l
      have p0 := (hYp j (by omega)).ne'
      have p1 := (hYp (j + 1) hj).ne'
      have l2 : Y (j + 1 + 1) * u j = endsTopU d a j * Y j := by
        rw [← l, hu]; have := hN j (by omega); field_simp
      have l3 : u j = Y j * (a + 2 - Y (j + 1)) := by rw [hYs j (by omega)]; field_simp; ring
      rw [l3] at l2
      have l4 : Y (j + 1 + 1) * (a + 2 - Y (j + 1)) = endsTopU d a j :=
        mul_right_cancel₀ p0 (by linear_combination l2)
      have l5 : (a : ℚ) + 2 - Y (j + 1) = (j + 1) * (d - j) / (d + a + 1 - 2 * j) := by
        rw [i1]; field_simp; ring
      rw [l5] at l4
      have n3 : (0 : ℚ) < d - j := by linarith
      rw [eq_div_iff (by push_cast; linarith)]
      unfold endsTopU at l4
      have n4 : (d : ℚ) + a - 2 * j - 1 ≠ 0 := by linarith
      have n5 : (d : ℚ) + a - 2 * j + 1 ≠ 0 := by linarith
      rw [mul_div_assoc', div_eq_div_iff n1.ne' (mul_ne_zero n4 n5)] at l4
      push_cast
      have c0 : (0 : ℚ) < (j + 1) * (d - j) * (d + a + 1 - 2 * j) := by positivity
      refine mul_right_cancel₀ c0.ne' ?_
      linear_combination l4
  intro i hi
  have ha0 : (0 : ℚ) ≤ a := Nat.cast_nonneg a
  rcases Nat.lt_or_ge i (a + 2) with h1 | h1
  · obtain ⟨f0, f1⟩ := form i (by omega)
    have l3 : u i = Y i * (a + 2 - Y (i + 1)) := by
      rw [hYs i (by omega)]; have := (hYp i (by omega)).ne'; field_simp; ring
    change u i = _
    have hi' : ((i : ℚ)) + 1 ≤ a + 2 := by exact_mod_cast h1
    have n1 : (d : ℚ) + a + 3 - 2 * i ≠ 0 := by linarith
    have n2 : (d : ℚ) + a + 1 - 2 * i ≠ 0 := by linarith
    have n3 : (d : ℚ) + (a + 2) - 2 * i - 1 ≠ 0 := by linarith
    have n4 : (d : ℚ) + (a + 2) - 2 * i + 1 ≠ 0 := by linarith
    rw [l3, f0, f1, endsTopU]
    push_cast; field_simp; ring
  · obtain rfl : i = a + 2 := by omega
    rw [hE.norm_zero (by rw [card_nodes]), endsTopU]; simp

/-- **(7.1) at the top.** -/
theorem ends_link_top (d : ℕ) : ∀ a ≤ d, a % 2 = d % 2 → ∀ i ≤ a,
    normOP (nodes a) (endsTop d a) (i + 1) / normOP (nodes a) (endsTop d a) i = endsTopU d a i
  | 0 => by
    intro h hp i hi
    obtain rfl : i = 0 := by omega
    rw [(evenW_endsTop h hp).norm_zero (by rw [card_nodes]), endsTopU]; simp
  | 1 => by
    intro h hp i hi
    have hE := evenW_endsTop h hp
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have e0 : normOP (nodes 1) (endsTop d 1) 1 = normOP (nodes 1) (endsTop d 1) 0 := by
        unfold normOP
        rw [sum_nodes, sum_nodes]
        simp [sum_range_succ, monicOP]
        norm_num
      rw [zero_add, e0, div_self (hE.norm_pos (by rw [card_nodes]; omega)).ne', endsTopU]
      have : (1 : ℚ) ≤ d := by exact_mod_cast h
      push_cast
      rw [eq_comm, div_eq_one_iff_eq (by nlinarith)]
      ring
    · rw [hE.norm_zero (by rw [card_nodes]), endsTopU]; simp
  | a + 2 => fun h hp =>
    ends_link_step h (by omega) (ends_link_top d a (by omega) (by omega))

end LowerDegrees

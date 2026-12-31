/-
The closed form of the horizontal ratios (3.5): the links of the weights `rayW b K`, starting with the
counting measure (discrete Chebyshev polynomials), by induction on `b` and on `K`. The comparison (3.7)
of the vertical ratios of two consecutive steps.
-/
import SharpSlope.ExtTransfer

namespace SharpSlope

open Finset Polynomial ThreeSpin

/-- The monic link of `rayW b K`, doubled labels. -/
def linkU (b K i : ℕ) : ℚ := (i + 1) * (i + 1 + 2 * K) * ((b : ℚ) - i) * (b + 2 + 2 * K + i) /
  ((2 * i + 2 * K + 1) * (2 * i + 2 * K + 3))

def LinkAt (b K : ℕ) : Prop := ∀ i ≤ b, normOP (nodes b) (rayW b K) (i + 1) /
  normOP (nodes b) (rayW b K) i = linkU b K i

/-- `R_i` for the weight `rayW b K` at the argument `b + 2(K+1)`. -/
theorem rat_ray {b K : ℕ} (hb : 1 ≤ b) (h : LinkAt b K) : ∀ i ≤ b + 1,
    rat (nodes b) (rayW b K) (b + 2 * (K + 1)) i =
      (2 * K + 1 + i) * (b + 2 * K + 2 + i) / (2 * K + 2 * i + 1) := by
  have hq := quadStep_ray hb K
  intro i
  induction i with
  | zero => intro _; rw [rat_zero]; push_cast; field_simp; ring
  | succ i ih =>
    intro hi
    rw [rat_succ (hq.M_pos _).ne', h i (by omega), ih (by omega), linkU]
    have h1 : (0 : ℚ) < 2 * K + 2 * i + 1 := by positivity
    push_cast; field_simp; ring

theorem LinkAt.succ {b K : ℕ} (hb : 1 ≤ b) (h : LinkAt b K) : LinkAt b (K + 1) := by
  intro i hi
  have hq := quadStep_ray hb K
  have hc : i + 1 ≤ (nodes b).card := by rw [card_nodes]; omega
  have hn := (hq.old.norm_pos (i := i) (by omega)).ne'
  rw [hq.norm (j := i + 1) hc, hq.norm (j := i) (by omega)]
  have p0 := (hq.rat_pos i).ne'
  have p1 := (hq.rat_pos (i + 1)).ne'
  have e := h i hi
  rw [div_eq_iff hn] at e
  rw [e, rat_ray hb h i (by omega)] at *
  rcases hi.eq_or_lt with rfl | hi
  · simp [linkU]
  · rw [rat_ray hb h (i + 1 + 1) (by omega)]
    field_simp
    unfold linkU
    push_cast; field_simp; ring

theorem sum_sq (c : ℚ) (n : ℕ) : ∑ i ∈ range n, (2 * (i : ℚ) - c) ^ 2 =
    n * (2 * (n - 1) * (2 * n - 1) / 3 - 2 * c * (n - 1) + c ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem rayW_zero (b : ℕ) (y : ℤ) : rayW b 0 y = 1 := by simp [rayW]

theorem link_first (b : ℕ) : normOP (nodes b) (rayW b 0) 1 / normOP (nodes b) (rayW b 0) 0 =
    linkU b 0 0 := by
  have e0 : normOP (nodes b) (rayW b 0) 0 = b + 1 := by simp [normOP, monicOP, rayW, card_nodes]
  have e1 : normOP (nodes b) (rayW b 0) 1 = ∑ i ∈ range (b + 1), (2 * (i : ℚ) - b) ^ 2 := by
    unfold normOP
    rw [sum_nodes]
    exact sum_congr rfl fun i _ => by rw [rayW_zero]; simp [monicOP]
  rw [e0, e1, sum_sq, linkU]
  push_cast; field_simp; ring

/-- The counting measure on `nodes (b + 2)`, times `(b+2)² - x²`, is `rayW b 1` on `nodes b`. -/
theorem link_base {b : ℕ} (h : LinkAt b 1) : LinkAt (b + 2) 0 := by
  have hE := evenW_rayW (b + 2) 0
  have hF := evenW_rayW b 1
  have hle := le_of_mem_nodes (a := b + 2) (d := (b : ℚ) + 2) (by push_cast; rfl)
  have hcard := card_filter_nodes (b + 2)
  push_cast at hcard
  have hpos : ∀ j ≤ b + 2, 0 < (opPoly (nodes (b + 2)) (rayW (b + 2) 0) j).eval ((b : ℚ) + 2) :=
    fun j hj => hE.eval_pos hle (by omega)
  set Y := rat (nodes (b + 2)) (rayW (b + 2) 0) (b + 2) with hY
  set u := fun j => normOP (nodes (b + 2)) (rayW (b + 2) 0) (j + 1) /
    normOP (nodes (b + 2)) (rayW (b + 2) 0) j with hu
  have hYp : ∀ j ≤ b + 1, 0 < Y j := fun j hj => div_pos (hpos _ (by omega)) (hpos _ (by omega))
  have hYs : ∀ j ≤ b + 1, Y (j + 1) = b + 2 - u j / Y j := fun j hj =>
    rat_succ (hpos _ (by omega)).ne'
  have hsum : ∀ f : ℤ → ℚ, ∑ y ∈ nodes (b + 2), ((b : ℚ) + 2 + y) * (b + 2 - y) * rayW (b + 2) 0 y * f y =
      ∑ y ∈ nodes b, rayW b 1 y * f y := by
    intro f
    symm
    refine (sum_congr rfl fun y _ => ?_).trans (sum_subset
      (f := fun y : ℤ => ((b : ℚ) + 2 + y) * (b + 2 - y) * rayW (b + 2) 0 y * f y)
      (nodes_subset (a := b) (b := b + 2) (by omega) (by omega)) fun y hy hy' => ?_)
    · have e : rayW b 1 y = ((b : ℚ) + 2) ^ 2 - (y : ℚ) ^ 2 := by simp [rayW]
      rw [rayW_zero, e]; ring
    · have : y = b + 2 ∨ y = -(b + 2) := by rw [mem_nodes] at hy hy'; push_cast at hy; omega
      rcases this with rfl | rfl <;> (push_cast; ring)
  have hn : ∀ j ≤ b + 1, normOP (nodes b) (rayW b 1) j =
      Y j * Y (j + 1) * normOP (nodes (b + 2)) (rayW (b + 2) 0) j := by
    intro j hj
    have p0 := (hpos j (by omega)).ne'
    have p1 := (hpos (j + 1) (by omega)).ne'
    have e : (opPoly (nodes (b + 2)) (rayW (b + 2) 0) (j + 2)).eval ((b : ℚ) + 2) =
        Y j * Y (j + 1) * (opPoly (nodes (b + 2)) (rayW (b + 2) 0) j).eval ((b : ℚ) + 2) := by
      rw [hY]; unfold rat; field_simp
    obtain ⟨q, hq, hop, -⟩ := hE.quadratic j (d := (b : ℚ) + 2) (e := (b : ℚ) + 2) (κ := 0)
      (b := -(Y j * Y (j + 1))) (by positivity) (by rw [e]; ring) (by rw [e]; ring)
    have hip : ∀ r, ip (nodes b) (rayW b 1) q r =
        ip (nodes (b + 2)) (fun y => ((b : ℚ) + 2 + y) * (b + 2 - y) * rayW (b + 2) 0 y) q r :=
      fun r => (hsum _).symm
    have hqe : opPoly (nodes b) (rayW b 1) j = q := (hF.isOP j).unique hF.pos
      (by rw [card_nodes]; omega) (hop.congr (c := 1) fun r => by rw [hip, one_mul])
    have e2 : ip (nodes (b + 2)) (fun y => ((b : ℚ) + 2 + y) * (b + 2 - y) * rayW (b + 2) 0 y) q q =
        -ip (nodes (b + 2)) (rayW (b + 2) 0) ((X + C ((b : ℚ) + 2)) * (X - C ((b : ℚ) + 2)) * q) q := by
      unfold ip; rw [← sum_neg_distrib]
      exact sum_congr rfl fun y _ => by
        simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C]; ring
    have o : ∀ i, j < i → ip (nodes (b + 2)) (rayW (b + 2) 0) q
        (opPoly (nodes (b + 2)) (rayW (b + 2) 0) i) = 0 := fun i hi => by
      rw [ip_comm]; exact (hE.isOP i).orth q (by rw [hop.degree]; exact_mod_cast hi)
    rw [normOP_eq_ip, hqe, hip, e2, hq, ip_comm, ip_add, ip_add, ip_C, ip_C, o _ (by omega),
      o _ (by omega), ip_comm q, (hE.isOP j).ip_monic hop.monic hop.deg, ← normOP_eq_ip]
    ring
  have hN : ∀ j ≤ b + 2, normOP (nodes (b + 2)) (rayW (b + 2) 0) j ≠ 0 := fun j hj =>
    (hE.norm_pos (by rw [card_nodes]; omega)).ne'
  have form : ∀ j ≤ b + 1, Y j = (j + 1) * (b + 2 - j) / (2 * j + 1) ∧
      Y (j + 1) = (j + 2) * (b + 1 - j) / (2 * j + 3) := by
    intro j
    induction j with
    | zero =>
      intro _
      have y0 : Y 0 = b + 2 := rat_zero _ _ _
      refine ⟨by rw [y0]; push_cast; ring, ?_⟩
      rw [hYs 0 (by omega), y0, hu]; dsimp only
      rw [zero_add, link_first, linkU]
      push_cast; field_simp; ring
    | succ j ih =>
      intro hj
      obtain ⟨i0, i1⟩ := ih (by omega)
      refine ⟨by rw [i1]; push_cast; congr 1 <;> ring, ?_⟩
      have l := h j (by omega)
      have hj' : ((j : ℚ)) + 1 ≤ b + 1 := by exact_mod_cast hj
      rw [hn (j + 1) hj, hn j (by omega)] at l
      have p0 := (hYp j (by omega)).ne'
      have p1 := (hYp (j + 1) hj).ne'
      have l2 : Y (j + 1 + 1) * u j = linkU b 1 j * Y j := by
        rw [← l, hu]; have := hN j (by omega); field_simp
      have l3 : u j = Y j * (b + 2 - Y (j + 1)) := by rw [hYs j (by omega)]; field_simp; ring
      rw [l3] at l2
      have l4 : Y (j + 1 + 1) * (b + 2 - Y (j + 1)) = linkU b 1 j :=
        mul_right_cancel₀ p0 (by linear_combination l2)
      have l5 : (b : ℚ) + 2 - Y (j + 1) = (j + 1) * (b + 4 + j) / (2 * j + 3) := by
        rw [i1]; field_simp; ring
      rw [l5] at l4
      rw [eq_div_iff (by positivity)]
      unfold linkU at l4
      push_cast at l4 ⊢
      have c0 : (0 : ℚ) < (2 * j + 3) * (b + 4 + j) := by positivity
      refine mul_right_cancel₀ c0.ne' ?_
      field_simp at l4
      linear_combination l4
  intro i hi
  rcases Nat.lt_or_ge i (b + 2) with h1 | h1
  · obtain ⟨f0, f1⟩ := form i (by omega)
    have l3 : u i = Y i * (b + 2 - Y (i + 1)) := by
      rw [hYs i (by omega)]; have := (hYp i (by omega)).ne'; field_simp; ring
    change u i = _
    rw [l3, f0, f1, linkU]
    push_cast; field_simp; ring
  · obtain rfl : i = b + 2 := by omega
    rw [hE.norm_zero (by rw [card_nodes]), linkU]; simp

theorem linkAt_zero : ∀ b, LinkAt b 0
  | 0 => by
    intro i hi
    obtain rfl : i = 0 := by omega
    exact link_first 0
  | 1 => by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact link_first 1
    · rw [(evenW_rayW 1 0).norm_zero (by rw [card_nodes]), linkU]; simp
  | b + 2 => by
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · refine link_base fun i hi => ?_
      obtain rfl : i = 0 := by omega
      rw [(evenW_rayW 0 1).norm_zero (by rw [card_nodes]), linkU]; simp
    · exact link_base ((linkAt_zero b).succ hb)

theorem linkAt {b : ℕ} (hb : 1 ≤ b) : ∀ K, LinkAt b K
  | 0 => linkAt_zero b
  | K + 1 => (linkAt hb K).succ hb

/-- **(3.5)**: `2 a_i - 1 = 1 - i(2B + 1 - i)/(s(2t - 1))`, `t = k + i`, here for `k + 1`. -/
theorem stepA_closed {b : ℕ} (hb : 1 ≤ b) (k : ℕ) {i : ℕ} (hi : i ≤ b + 1) :
    stepA b (k + 1) i = 1 - i * (b + 1 - i) / ((b + 2 * (k + 1)) * (2 * k + 2 * i + 1)) := by
  rw [stepA_eq, rat_ray hb (linkAt hb k) i hi]
  have : (0 : ℝ) < b := by exact_mod_cast hb
  push_cast; field_simp; ring

/-- `p_{j+1}(s) ≥ p_j(s - 1)`: the ratios of two consecutive steps. -/
theorem rat_consecutive {a b m k : ℕ} (hab : a + 2 ≤ b) (hk : k + 1 < m) : ∀ j ≤ a,
    (rat (nodes a) (restWeight b m a (k + 1)) (b + 2 * (k + 1)) j : ℚ) + 1 ≤
      rat (nodes a) (restWeight b m a (k + 2)) (b + 2 * (k + 2)) (j + 1) := by
  have hS : QuadStep (nodes a) (restWeight b m a (k + 2)) (restWeight b m a (k + 1))
      (b + 2 * (k + 2)) := by
    have := quadStep_rest (m := m) (by omega : 1 ≤ b) (by omega : a ≤ b) hk
    push_cast at this
    rwa [show (b : ℚ) + 2 * (k + 1 + 1) = b + 2 * (k + 2) by ring] at this
  have hS' := quadStep_rest (m := m) (by omega : 1 ≤ b) (by omega : a ≤ b) (by omega : k < m)
  have hv := (vertical_rat (m := m) (k := k + 2) hab (by omega)).2
  set R := rat (nodes a) (restWeight b m a (k + 2)) (b + 2 * (k + 2)) with hR
  set R' := rat (nodes a) (restWeight b m a (k + 1)) (b + 2 * (k + 1)) with hR'
  have hinc : ∀ j < a + 1, R j ≤ R (j + 1) + 1 := by
    intro j hj
    have := hv j hj
    push_cast at this
    rw [← hR] at this
    have h2 : (R j : ℝ) ≤ R (j + 1) + 1 := by linarith
    exact_mod_cast h2
  intro j
  induction j with
  | zero =>
    intro _
    have := hinc 0 (by omega)
    have e0 : R 0 = b + 2 * (k + 2) := rat_zero _ _ _
    have e1 : R' 0 = b + 2 * (k + 1) := rat_zero _ _ _
    linarith
  | succ j ih =>
    intro hj
    have h0 := ih (by omega)
    have h1 := hinc (j + 1) (by omega)
    have p0 : 0 < R' j := hS'.rat_pos j
    have p1 : 0 < R j := hS.rat_pos j
    have p2 : R (j + 1) ≤ b + 2 * (k + 2) := hS.rat_le (j + 1)
    have n0 := (hS.old.norm_pos (i := j) (by rw [card_nodes]; omega)).ne'
    have l1 := hS.link j
    have l2 := hS'.link j
    rw [hS.norm (j := j + 1) (by rw [card_nodes]; omega),
      hS.norm (j := j) (by rw [card_nodes]; omega)] at l2
    have key : R (j + 1 + 1) * (b + 2 * (k + 2) - R (j + 1)) =
        R' j * (b + 2 * (k + 1) - R' (j + 1)) := by
      rw [← l2]
      have p3 : R (j + 1) ≠ 0 := (hS.rat_pos (j + 1)).ne'
      rw [div_eq_iff n0] at l1
      rw [l1]
      have := p1.ne'
      change _ = R (j + 1) * R (j + 1 + 1) * (R j * _ * _) / (R j * R (j + 1) * _)
      field_simp
      rfl
    have : 0 ≤ R' j * (R (j + 1 + 1) - R' (j + 1) - 1) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) p0.le,
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 p2), mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 p2)]
    have := nonneg_of_mul_nonneg_right this p0
    linarith

end SharpSlope

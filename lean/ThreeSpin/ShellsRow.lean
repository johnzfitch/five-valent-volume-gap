/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the nodes as lists, and the soundness of
the checker `rowB` of the row test.
-/
import ThreeSpin.ShellsWedge

namespace ThreeSpin.Sh

open Finset

/-! ### Sums over the nodes -/

theorem nodes_eq (b : ℕ) : nodes b = (range (b + 1)).image fun i : ℕ => 2 * (i : ℤ) - b := by
  ext x
  simp only [nodes, mem_filter, mem_Icc, mem_image, mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨((x + b) / 2).toNat, by omega, by omega⟩
  · rintro ⟨i, h1, rfl⟩
    omega

theorem sum_nodes (b : ℕ) (f : ℤ → ℚ) : ∑ x ∈ nodes b, f x = ∑ i ∈ range (b + 1), f (2 * (i : ℤ) - b) := by
  rw [nodes_eq, sum_image]
  intro i _ j _ h
  have h : 2 * (i : ℤ) - b = 2 * (j : ℤ) - b := h
  omega

/-! ### The scalar product of two lists -/

theorem dotN_cons (x y : ℕ) (l l' : List ℕ) : dotN (x :: l) (y :: l') = x * y + dotN l l' := rfl

theorem dotN_map (f g : ℕ → ℕ) (n : ℕ) : ∀ s t N, n ≤ N → dotN ((List.range' s n).map f) ((List.range' t N).map g) =
    ∑ i ∈ range n, f (s + i) * g (t + i) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro s t N hN
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [List.range'_succ, List.range'_succ, List.map_cons, List.map_cons, dotN_cons, ih _ _ _ (by omega),
      sum_range_succ', add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show s + 1 + i = s + (i + 1) by ring, show t + 1 + i = t + (i + 1) by ring]

theorem drop_map_range (f : ℕ → ℕ) (n k : ℕ) :
    ((List.range n).map f).drop k = (List.range' k (n - k)).map f := by
  rw [← List.map_drop, List.range_eq_range', List.drop_range']
  simp

theorem rows_sound (W : List ℕ) (T : ℕ) : ∀ n iv Ws, rows W T n iv Ws = true → ∀ i < n,
    25 * (dotN W (iv.drop i) + 2 ^ 64 * (Ws.drop i).headD 0) < T * (Ws.drop i).headD 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ i hi; omega
  | succ n ih =>
    intro iv Ws h i hi
    have e : rows W T (n + 1) iv Ws = fN (hd Ws) fun w => cond (Nat.blt (25 * (dotN W iv + 2 ^ 64 * w)) (T * w))
      (rows W T n (tl iv) (tl Ws)) false := rfl
    rw [e, fN_eq] at h
    obtain ⟨h1, h2⟩ := cond_true h
    cases i with
    | zero =>
      have h1 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true h1)
      cases Ws <;> simp_all [hd]
    | succ i =>
      have := ih _ _ h2 i (by omega)
      cases iv <;> cases Ws <;> simp_all [tl]

theorem inv_ge (k : ℕ) (hk : 0 < k) : (2 : ℚ) ^ 64 / (k : ℚ) ^ 2 ≤ (inv k : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e : inv (k + 1) = 2 ^ 64 / ((k + 1) * (k + 1)) + 1 := rfl
  rw [e, div_le_iff₀ (by positivity)]
  have := (Nat.lt_div_mul_add (a := 2 ^ 64) (b := (k + 1) * (k + 1)) (by positivity)).le
  have : ((2 : ℚ) ^ 64) ≤ ((2 ^ 64 / ((k + 1) * (k + 1)) : ℕ) : ℚ) * ((k + 1) * (k + 1)) + (k + 1) * (k + 1) := by
    exact_mod_cast this
  push_cast at this ⊢
  linarith

theorem absd_sq (i j : ℕ) : ((absd i j : ℕ) : ℤ) ^ 2 = ((i : ℤ) - j) ^ 2 := by
  have e : absd i j = (i - j) + (j - i) := rfl
  rcases le_total i j with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [e]; simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [e]; simp

theorem rowB_sound {a b m : ℕ} (hab : a ≤ b) (hp : a % 2 = b % 2) (h : rowB a b m = true) :
    RowTest a b m := by
  intro y hy
  simp only [nodes, mem_filter, mem_Icc] at hy
  -- the row `j` is read off at the position `b - j`
  obtain ⟨j, hj, hjb⟩ : ∃ j : ℕ, y = 2 * (j : ℤ) - b ∧ j ≤ b := ⟨((y + b) / 2).toNat, by omega, by omega⟩
  unfold rowB at h
  simp only [fLN_eq] at h
  have H := rows_sound _ _ _ _ _ h (b - j - (b - a) / 2) (by omega)
  rw [List.drop_drop, List.drop_drop, show (b - a) / 2 + (b - j - (b - a) / 2) = b - j by omega,
    drop_map_range, drop_map_range, show b + 1 - (b - j) = j + 1 by omega, List.range'_succ, List.map_cons,
    List.headD_cons, List.range_eq_range', dotN_map _ _ _ _ _ _ (by omega)] at H
  set w : ℕ → ℚ := fun i => rayW b m (2 * (i : ℤ) - b) with hw
  have hcast : ∀ i ≤ b, ((rWn b (absd (2 * i) b) m : ℕ) : ℚ) = w i := by
    intro i hi
    rw [rWn_cast (by unfold absd; simp only [Nat.add_eq, Nat.sub_eq]; omega), hw]
    refine rayW_sq ?_
    rw [absd_sq]; push_cast; ring
  have hsym : ((rWn b (absd (2 * (b - j)) b) m : ℕ) : ℚ) = w j := by
    rw [hcast _ (by omega), hw]
    refine rayW_sq ?_
    rw [Nat.cast_sub hjb]; ring
  have hpos : ∀ i ≤ b, 0 < w i := fun i hi => rayW_pos (by
    refine sq_le_sq' ?_ ?_ <;> omega)
  have H' : (25 : ℚ) * (∑ i ∈ range (b + 1), w i * (inv (absd (b - j + i) b) : ℕ) + 2 ^ 64 * w j) <
      64 * (2 * m + 1) * 2 ^ 64 * w j := by
    have := (Nat.cast_lt (α := ℚ)).2 H
    simp only [Nat.mul_eq, Nat.pow_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_sum, hsym] at this
    push_cast at this
    convert this using 5 with i hi
    rw [zero_add, hcast i (by have := mem_range.1 hi; omega)]
  have hwj := hpos j hjb
  -- the sum of the row
  have hR : rayR b m y ≤ (∑ i ∈ range (b + 1), w i * (inv (absd (b - j + i) b) : ℕ)) / (4 * 2 ^ 64 * w j) := by
    have e1 : rayR b m y = ∑ i ∈ range (b + 1),
        if i = j then 0 else w i / ((((2 * (i : ℤ) - b : ℤ) : ℚ) - y) ^ 2 * rayW b m y) := by
      unfold rayR
      rw [← filter_ne' (nodes b) y, sum_filter, sum_nodes]
      refine sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij; simp [hj]
      · rw [ite_eq_right hij, ite_eq_left (by omega)]
    rw [e1, sum_div]
    refine sum_le_sum fun i hi => ?_
    have hi := mem_range.1 hi
    have hwi := hpos i (by omega)
    split_ifs with hij
    · positivity
    · set k := absd (b - j + i) b with hk
      have hk2 : ((k : ℕ) : ℤ) ^ 2 = ((i : ℤ) - j) ^ 2 := by
        rw [hk, absd_sq, Nat.cast_add, Nat.cast_sub hjb]; ring
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · rw [h0] at hk2
          have : ((i : ℤ) - j) = 0 := by simpa using hk2.symm
          omega
        · exact h0
      have hk2' : (k : ℚ) ^ 2 = ((i : ℚ) - j) ^ 2 := by exact_mod_cast hk2
      have hI := inv_ge k hk0
      have hkq : (0 : ℚ) < k := by exact_mod_cast hk0
      have e2 : (((2 * (i : ℤ) - b : ℤ) : ℚ) - y) ^ 2 = 4 * (k : ℚ) ^ 2 := by
        rw [hk2', hj]; push_cast; ring
      have e3 : rayW b m y = w j := by rw [hw, hj]
      rw [e2, e3]
      calc w i / (4 * (k : ℚ) ^ 2 * w j) = w i * (2 ^ 64 / (k : ℚ) ^ 2) / (4 * 2 ^ 64 * w j) := by
            field_simp
        _ ≤ _ := by gcongr
  rw [div_lt_iff₀ (by positivity)]
  have : (∑ i ∈ range (b + 1), w i * (inv (absd (b - j + i) b) : ℕ)) / (4 * 2 ^ 64 * w j) <
      16 / 25 * (2 * m + 1) - 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- The row test passes to a smaller `a`. -/
theorem RowTest.mono {a a' b m : ℕ} (h : a ≤ a') (hp : a % 2 = a' % 2) (H : RowTest a' b m) : RowTest a b m := by
  intro y hy
  refine H y ?_
  simp only [nodes, mem_filter, mem_Icc] at hy ⊢
  omega

theorem rowsB_sound {a b m : ℕ} (h : rowsB b = true) (h1 : 1 ≤ a) (hm : 3 ≤ m) (h2 : a ≤ rowMax b m)
    (h3 : rowMax b m % 2 = a % 2) (h4 : rowMax b m ≤ b) (h5 : b % 2 = a % 2) : RowTest a b m := by
  unfold rowsB at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq] at h
  have hlt : m - 3 < (rowTab.getD (b - 12) []).length := by
    by_contra hc
    have : rowMax b m = 0 := by
      unfold rowMax
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    omega
  have := h _ hlt
  rw [show m - 3 + 3 = m by omega] at this
  rcases this with h' | h'
  · omega
  · exact RowTest.mono h2 h3.symm (rowB_sound h4 (by omega) h')

end ThreeSpin.Sh

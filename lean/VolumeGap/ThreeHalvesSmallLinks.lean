/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.14, second claim: the integer bounds of the checker contain the
squared links of `T` at `j₁ = 3/2` (in the unit `1/65536`), and the form of a chain is the form of its matrix.
-/
import VolumeGap.ThreeHalvesSmallChain
import VolumeGap.AppETall

namespace VolumeGap

open Matrix Finset

variable {a b c d : ℕ}

lemma th_div {n k : ℕ} {r : ℝ} (hk : 0 < k) (h : r * k = n) : ((n / k : ℕ) : ℝ) ≤ r ∧ r ≤ (n / k : ℕ) + 1 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ((n / k : ℕ) : ℝ) * k ≤ n := by exact_mod_cast Nat.div_mul_le_self n k
  have h2 : (n : ℝ) ≤ ((n / k : ℕ) + 1) * k := by exact_mod_cast (Nat.lt_div_mul_add hk).le.trans_eq (by ring)
  rw [← h] at h1 h2
  exact ⟨le_of_mul_le_mul_right h1 hk', le_of_mul_le_mul_right h2 hk'⟩

lemma thP_eq {T : ℕ} (hab : a ≤ b) (h1 : b - a ≤ T) (h2 : T ≤ a + b + 2) :
    (thP ((a + b + 2) ^ 2) ((b - a) ^ 2) T : ℝ) = 16 * pairP a b (T / 2) := by
  change ((((a + b + 2) ^ 2 - T * T) * (T * T - (b - a) ^ 2) : ℕ) : ℝ) = _
  rw [Nat.cast_mul, Nat.cast_sub (by rw [← sq]; exact Nat.pow_le_pow_left h2 2),
    Nat.cast_sub (by rw [← sq]; exact Nat.pow_le_pow_left h1 2), pairP]
  push_cast [Nat.cast_sub hab]
  ring

/-! The six links, at a column `B` of zigzag `0` or `1`. -/

lemma th_q0 (hcd : c ≤ d) {B : ℕ} (h : ((B : ℤ), (B : ℤ) + 1) ∈ gridSite 3 a b c d) :
    (thQ0 ((c + d + 2) ^ 2) ((d - c) ^ 2) B : ℝ) ≤ (256 * lkQ₀ a b c d B) ^ 2 ∧
      (256 * lkQ₀ a b c d B) ^ 2 ≤ thQ0 ((c + d + 2) ^ 2) ((d - c) ^ 2) B + 1 := by
  refine th_div (n := 768 * thP _ _ (B + 3) * B) (k := B + 2) (by omega) ?_
  rw [mem_gridSite] at h
  have e := thP_eq (T := B + 3) hcd (by omega) (by omega)
  rw [mul_pow, lkQ₀_sq (Or.inl (mem_gridSite.2 h)) rfl]
  push_cast at e ⊢
  rw [e, show (B : ℝ) / 2 + 3 / 2 = (B + 3) / 2 by ring]
  field_simp
  ring

lemma th_p0 (hab : a ≤ b) {B : ℕ} (h : ((B : ℤ), (B : ℤ) + 1) ∈ gridSite 3 a b c d) :
    (thP0 ((a + b + 2) ^ 2) ((b - a) ^ 2) B : ℝ) ≤ (256 * lkP₀ a b c d ((B : ℤ) - 2)) ^ 2 ∧
      (256 * lkP₀ a b c d ((B : ℤ) - 2)) ^ 2 ≤ thP0 ((a + b + 2) ^ 2) ((b - a) ^ 2) B + 1 := by
  refine th_div (n := 768 * thP _ _ B * (B + 3)) (k := B + 1) (by omega) ?_
  have h' : ((B : ℤ) - 2 + 2, (B : ℤ) - 2 + 3) ∈ gridSite 3 a b c d := by convert h using 2 <;> ring
  rw [mem_gridSite] at h
  have e := thP_eq (T := B) hab (by omega) (by omega)
  rw [mul_pow, lkP₀_sq (Or.inr h') rfl]
  push_cast at e ⊢
  rw [e, show ((B : ℝ) - 2) / 2 + 1 = B / 2 by ring, show 2 * (((B : ℝ) - 2) / 2) + 5 = B + 3 by ring,
    show 2 * (((B : ℝ) - 2) / 2) + 3 = B + 1 by ring]
  field_simp
  ring

lemma th_np (hcd : c ≤ d) {B : ℕ} (h : ((B : ℤ), (B : ℤ) + 1) ∈ gridSite 3 a b c d) :
    (thNp ((c + d + 2) ^ 2) ((d - c) ^ 2) B : ℝ) ≤ (256 * lkNp a b c d B) ^ 2 ∧
      (256 * lkNp a b c d B) ^ 2 ≤ thNp ((c + d + 2) ^ 2) ((d - c) ^ 2) B + 1 := by
  have h' := h
  rw [mem_gridSite] at h
  have hB : 1 ≤ B := by omega
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  refine th_div (n := 1024 * thP _ _ (B + 1) * ((B + 3) * (B - 1))) (k := B * (B + 2)) (by positivity) ?_
  have e := thP_eq (T := B + 1) hcd (by omega) (by omega)
  rw [mul_pow, lkNp_sq (Or.inr h') rfl]
  push_cast [Nat.cast_sub hB] at e ⊢
  rw [e, show (B : ℝ) / 2 + 1 / 2 = (B + 1) / 2 by ring]
  field_simp
  ring

lemma th_nm (hab : a ≤ b) {B : ℕ} (h : ((B : ℤ), (B : ℤ) + 1) ∈ gridSite 3 a b c d) :
    (thNm ((a + b + 2) ^ 2) ((b - a) ^ 2) B : ℝ) ≤ (256 * lkNm a b c d ((B : ℤ) + 2)) ^ 2 ∧
      (256 * lkNm a b c d ((B : ℤ) + 2)) ^ 2 ≤ thNm ((a + b + 2) ^ 2) ((b - a) ^ 2) B + 1 := by
  refine th_div (n := 1024 * thP _ _ (B + 2) * (B * (B + 4))) (k := (B + 1) * (B + 3)) (by positivity) ?_
  have h' : ((B : ℤ) + 2 - 2, (B : ℤ) + 2 - 1) ∈ gridSite 3 a b c d := by convert h using 2 <;> ring
  rw [mem_gridSite] at h
  have e := thP_eq (T := B + 2) hab (by omega) (by omega)
  rw [mul_pow, lkNm_sq (Or.inr h') rfl]
  push_cast at e ⊢
  rw [e, show 4 * (((B : ℝ) + 2) / 2) ^ 2 - 1 = (B + 1) * (B + 3) by ring]
  field_simp
  ring

lemma th_q1 (hcd : c ≤ d) {B : ℕ} (h : ((B : ℤ), (B : ℤ) - 3) ∈ gridSite 3 a b c d) :
    (thQ1 ((c + d + 2) ^ 2) ((d - c) ^ 2) B : ℝ) ≤ (256 * lkQ₁ a b c d B) ^ 2 ∧
      (256 * lkQ₁ a b c d B) ^ 2 ≤ thQ1 ((c + d + 2) ^ 2) ((d - c) ^ 2) B + 1 := by
  have h' := h
  rw [mem_gridSite] at h
  have hB : 3 ≤ B := by omega
  have hB' : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  refine th_div (n := 768 * thP _ _ (B - 1) * (B + 2)) (k := B) (by omega) ?_
  have e := thP_eq (T := B - 1) hcd (by omega) (by omega)
  rw [mul_pow, lkQ₁_sq (Or.inr h') rfl]
  push_cast [Nat.cast_sub (show 1 ≤ B by omega)] at e ⊢
  rw [e, show (B : ℝ) / 2 - 1 / 2 = (B - 1) / 2 by ring]
  field_simp
  ring

lemma th_p1 (hab : a ≤ b) {B : ℕ} (h : ((B : ℤ), (B : ℤ) - 3) ∈ gridSite 3 a b c d) :
    (thP1 ((a + b + 2) ^ 2) ((b - a) ^ 2) B : ℝ) ≤ (256 * lkP₁ a b c d ((B : ℤ) - 2)) ^ 2 ∧
      (256 * lkP₁ a b c d ((B : ℤ) - 2)) ^ 2 ≤ thP1 ((a + b + 2) ^ 2) ((b - a) ^ 2) B + 1 := by
  have h' : ((B : ℤ) - 2 + 2, (B : ℤ) - 2 - 1) ∈ gridSite 3 a b c d := by convert h using 2 <;> ring
  rw [mem_gridSite] at h
  have hB : 3 ≤ B := by omega
  have hB' : (0 : ℝ) < (B : ℝ) - 1 := by
    have : (3 : ℝ) ≤ B := by exact_mod_cast hB
    linarith
  refine th_div (n := 768 * thP _ _ B * (B - 3)) (k := B - 1) (by omega) ?_
  have e := thP_eq (T := B) hab (by omega) (by omega)
  rw [mul_pow, lkP₁_sq (Or.inr h') rfl]
  push_cast [Nat.cast_sub (show 1 ≤ B by omega), Nat.cast_sub hB] at e ⊢
  rw [e, show ((B : ℝ) - 2) / 2 + 1 = B / 2 by ring, show 2 * (((B : ℝ) - 2) / 2) - 1 = B - 3 by ring,
    show 2 * (((B : ℝ) - 2) / 2) + 1 = B - 1 by ring]
  field_simp
  ring

/-! ### The form of a chain -/

/-- The form of the chain with the row diagonal `δ` and the columns `lo, lo + 2, …, lo + 2m`. -/
theorem th_matrix {δ : ℤ} {lo m : ℕ}
    (hs : ∀ B : ℤ, (B, B - (δ + 2)) ∈ gridSite 3 a b c d ↔ ∃ j ≤ m, B = lo + 2 * (j : ℕ)) {w : ℝ} (hw : 0 ≤ w)
    (D : ℕ → ℝ) (x : gridDiag 3 a b c d (δ + 2) → ℝ) : ∃ X : ℕ → ℝ,
    thForm w D (fun B => 256 * (gridD 3 c d (B, B - δ) / 4)) (fun B => 256 * (gridX 3 a b (B, B - (δ + 2)) / 4)) X lo m ≤
      w * (65536 * ∑ r, (zBlock 3 a b c d (δ + 2) δ *ᵥ x) r ^ 2) + ∑ p : gridDiag 3 a b c d (δ + 2), D (p : ℤ × ℤ).1.toNat * x p ^ 2 := by
  classical
  let v : ℤ × ℤ → ℝ := fun p => if hp : p ∈ gridDiag 3 a b c d (δ + 2) then x ⟨p, hp⟩ else 0
  have hv : ∀ p, p ∉ gridDiag 3 a b c d (δ + 2) → v p = 0 := fun p hp => dite_eq_right hp
  have hvx : ∀ q : gridDiag 3 a b c d (δ + 2), v q = x q := fun q => dite_eq_left q.2
  have hvw : (fun q : gridDiag 3 a b c d (δ + 2) => v q) = x := funext hvx
  let R : ℤ → ℝ := fun B => 256 * (gridX 3 a b (B + 2, B - δ) / 4 * v (B + 2, B - δ) +
    gridD 3 c d (B, B - δ) / 4 * v (B, B - δ - 2))
  -- the rows
  have hR : ∀ r : gridDiag 3 a b c d δ, 65536 * (zBlock 3 a b c d (δ + 2) δ *ᵥ x) r ^ 2 = R (r : ℤ × ℤ).1 ^ 2 := by
    rintro ⟨⟨B, C⟩, hr⟩
    have hC : C = B - δ := by have := (mem_gridDiag'.1 hr).2; dsimp only at this; omega
    subst hC
    have := zBlock_row hv hr
    rw [hvw] at this
    rw [this]
    change _ = (256 * _) ^ 2
    ring
  have hR0 : ∀ B : ℤ, (B, B - δ) ∉ gridSite 3 a b c d → R B = 0 := by
    intro B hB
    have e1 : gridX 3 a b (B + 2, B - δ) / 4 * v (B + 2, B - δ) = 0 := by
      by_cases h : (B + 2, B - δ) ∈ gridSite 3 a b c d
      · rw [gridX_eq_zero_of_mem_xor (a₄ := c) (a₅ := d) (fun h' => hB (by simpa using h'.1 h)), zero_div, zero_mul]
      · rw [hv _ fun h' => h (mem_gridDiag'.1 h').1, mul_zero]
    have e2 : gridD 3 c d (B, B - δ) / 4 * v (B, B - δ - 2) = 0 := by
      by_cases h : (B, B - δ - 2) ∈ gridSite 3 a b c d
      · rw [gridD_eq_zero_of_mem_xor (a₂ := a) (a₃ := b) (fun h' => hB (h'.2 h)), zero_div, zero_mul]
      · rw [hv _ fun h' => h (mem_gridDiag'.1 h').1, mul_zero]
    change 256 * (_ + _) = 0
    rw [e1, e2]; ring
  have rows : ∑ j ∈ range (m + 2), R (lo - 2 + 2 * (j : ℕ)) ^ 2 ≤
      65536 * ∑ r, (zBlock 3 a b c d (δ + 2) δ *ᵥ x) r ^ 2 := by
    rw [mul_sum, sum_congr rfl fun r _ => hR r, sum_coe_sort (gridDiag 3 a b c d δ) fun r => R r.1 ^ 2]
    let f : ℕ → ℤ × ℤ := fun j => (lo - 2 + 2 * (j : ℕ), lo - 2 + 2 * (j : ℕ) - δ)
    have e : ∑ j ∈ range (m + 2), R (lo - 2 + 2 * (j : ℕ)) ^ 2 =
        ∑ j ∈ range (m + 2) with f j ∈ gridSite 3 a b c d, R (f j).1 ^ 2 := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      split_ifs with h
      · rfl
      · rw [hR0 _ h]; norm_num
    rw [e, ← sum_image (f := fun p : ℤ × ℤ => R p.1 ^ 2) (g := f) fun i _ j _ hij => by
      have := congrArg Prod.fst hij
      change (lo : ℤ) - 2 + 2 * (i : ℕ) = lo - 2 + 2 * (j : ℕ) at this
      omega]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
    exact mem_gridDiag'.2 ⟨(mem_filter.1 hj).2, by change (lo : ℤ) - 2 + 2 * (j : ℕ) - (lo - 2 + 2 * (j : ℕ) - δ) = δ; ring⟩
  -- the columns
  have cols : ∑ p : gridDiag 3 a b c d (δ + 2), D (p : ℤ × ℤ).1.toNat * x p ^ 2 =
      ∑ j ∈ range (m + 1), D (lo + 2 * j) * v ((lo + 2 * j : ℕ), (lo + 2 * j : ℕ) - (δ + 2)) ^ 2 := by
    rw [sum_congr rfl fun p _ => by rw [← hvx p],
      sum_coe_sort (gridDiag 3 a b c d (δ + 2)) fun p => D p.1.toNat * v p ^ 2]
    symm
    refine sum_bij (fun j _ => (((lo + 2 * j : ℕ) : ℤ), ((lo + 2 * j : ℕ) : ℤ) - (δ + 2))) (fun j hj => ?_)
      (fun i _ j _ hij => ?_) (fun p hp => ?_) fun j _ => ?_
    · exact mem_gridDiag'.2 ⟨(hs _).2 ⟨j, by have := mem_range.1 hj; omega, by push_cast; rfl⟩, by dsimp only; ring⟩
    · have := congrArg Prod.fst hij
      dsimp only at this
      omega
    · obtain ⟨B, C⟩ := p
      obtain ⟨h1, h2⟩ := mem_gridDiag'.1 hp
      dsimp only at h2
      obtain rfl : C = B - (δ + 2) := by omega
      obtain ⟨j, hj, rfl⟩ := (hs B).1 h1
      exact ⟨j, mem_range.2 (by omega), by push_cast; rfl⟩
    · rw [Int.toNat_natCast]
  refine ⟨fun B => v (B, B - (δ + 2)), ?_⟩
  rw [cols]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) rows) hw) le_rfl
  have hout : ∀ B : ℤ, (¬∃ j ≤ m, B = lo + 2 * (j : ℕ)) → v (B, B - (δ + 2)) = 0 := fun B hB =>
    hv _ fun h => hB ((hs B).1 (mem_gridDiag'.1 h).1)
  rw [sum_range_succ, sum_range_succ']
  have R' : ∀ B : ℤ, R B = 256 * (gridX 3 a b (B + 2, B + 2 - (δ + 2)) / 4) * v (B + 2, B + 2 - (δ + 2)) +
      256 * (gridD 3 c d (B, B - δ) / 4) * v (B, B - (δ + 2)) := fun B => by
    change 256 * (_ + _) = _
    rw [show B + 2 - (δ + 2) = B - δ by ring, show B - (δ + 2) = B - δ - 2 by ring]; ring
  have e0 : R (lo - 2 + 2 * ((0 : ℕ) : ℤ)) =
      256 * (gridX 3 a b ((lo : ℕ), (lo : ℕ) - (δ + 2)) / 4) * v ((lo : ℕ), (lo : ℕ) - (δ + 2)) := by
    rw [R', hout (lo - 2 + 2 * ((0 : ℕ) : ℤ)) (by rintro ⟨j, -, hj⟩; push_cast at hj; omega), mul_zero, add_zero,
      show (lo : ℤ) - 2 + 2 * ((0 : ℕ) : ℤ) + 2 = lo by push_cast; ring]
  have e1 : R (lo - 2 + 2 * ((m + 1 : ℕ) : ℤ)) = 256 * (gridD 3 c d ((lo + 2 * m : ℕ), (lo + 2 * m : ℕ) - δ) / 4) *
      v ((lo + 2 * m : ℕ), (lo + 2 * m : ℕ) - (δ + 2)) := by
    rw [R', hout (lo - 2 + 2 * ((m + 1 : ℕ) : ℤ) + 2) (by rintro ⟨j, hj, hj'⟩; push_cast at hj'; omega), mul_zero,
      zero_add, show (lo : ℤ) - 2 + 2 * ((m + 1 : ℕ) : ℤ) = (lo + 2 * m : ℕ) by push_cast; ring]
  have e2 : ∀ j : ℕ, R (lo - 2 + 2 * ((j + 1 : ℕ) : ℤ)) =
      256 * (gridD 3 c d ((lo + 2 * j : ℕ), (lo + 2 * j : ℕ) - δ) / 4) *
        v ((lo + 2 * j : ℕ), (lo + 2 * j : ℕ) - (δ + 2)) +
      256 * (gridX 3 a b ((lo + 2 * (j + 1) : ℕ), (lo + 2 * (j + 1) : ℕ) - (δ + 2)) / 4) *
        v ((lo + 2 * (j + 1) : ℕ), (lo + 2 * (j + 1) : ℕ) - (δ + 2)) := fun j => by
    rw [R', show (lo : ℤ) - 2 + 2 * ((j + 1 : ℕ) : ℤ) = (lo + 2 * j : ℕ) by push_cast; ring,
      show ((lo + 2 * j : ℕ) : ℤ) + 2 = (lo + 2 * (j + 1) : ℕ) by push_cast; ring, add_comm]
  rw [e0, e1]
  simp only [e2]
  ring

end VolumeGap

/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.14, second claim: a tuple that passes the checker has `q ≥ 7.18`.
-/
import VolumeGap.ThreeHalvesSmallLinks
import VolumeGap.BoundedLegsSound
import VolumeGap.HeronStark
import VolumeGap.Permute

namespace VolumeGap

open Matrix Finset Module.End

variable {a b c d : ℕ}

/-- The test of one chain, for the matrix `Z(δ + 2, δ)`. -/
theorem th_chain_matrix {δ : ℤ} {w lo hi : ℕ} {L G Q P : ℕ → ℕ} (h : thChain w L G Q P lo hi = true)
    (hpar : (lo + hi) % 2 = 0)
    (hs : ∀ B : ℤ, (B, B - (δ + 2)) ∈ gridSite 3 a b c d ↔ (lo : ℤ) ≤ B ∧ B ≤ hi ∧ (B - lo) % 2 = 0) {D : ℕ → ℝ}
    (hQ : ∀ B : ℕ, ((B : ℤ), (B : ℤ) - (δ + 2)) ∈ gridSite 3 a b c d →
      (Q B : ℝ) ≤ (256 * (gridD 3 c d (B, B - δ) / 4)) ^ 2 ∧ (256 * (gridD 3 c d (B, B - δ) / 4)) ^ 2 ≤ Q B + 1)
    (hP : ∀ B : ℕ, ((B : ℤ), (B : ℤ) - (δ + 2)) ∈ gridSite 3 a b c d →
      (P B : ℝ) ≤ (256 * (gridX 3 a b (B, B - (δ + 2)) / 4)) ^ 2 ∧
        (256 * (gridX 3 a b (B, B - (δ + 2)) / 4)) ^ 2 ≤ P B + 1)
    (hD : ∀ B : ℕ, ((B : ℤ), (B : ℤ) - (δ + 2)) ∈ gridSite 3 a b c d → (G B : ℝ) - L B ≤ D B)
    (x : gridDiag 3 a b c d (δ + 2) → ℝ) :
    0 ≤ w * (65536 * ∑ r, (zBlock 3 a b c d (δ + 2) δ *ᵥ x) r ^ 2) +
      ∑ p : gridDiag 3 a b c d (δ + 2), D (p : ℤ × ℤ).1.toNat * x p ^ 2 := by
  have hw : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  rcases Nat.lt_or_ge hi lo with hlt | hle
  · have : IsEmpty (gridDiag 3 a b c d (δ + 2)) := ⟨fun ⟨⟨B, C⟩, hp⟩ => by
      obtain ⟨h1, h2⟩ := mem_gridDiag'.1 hp
      dsimp only at h2
      obtain rfl : C = B - (δ + 2) := by omega
      have := (hs B).1 h1
      omega⟩
    rw [Fintype.sum_empty (fun p : gridDiag 3 a b c d (δ + 2) => D (p : ℤ × ℤ).1.toNat * x p ^ 2), add_zero]
    positivity
  · obtain ⟨m, hm⟩ : ∃ m, hi = lo + 2 * m := ⟨(hi - lo) / 2, by omega⟩
    have hs' : ∀ B : ℤ, (B, B - (δ + 2)) ∈ gridSite 3 a b c d ↔ ∃ j ≤ m, B = lo + 2 * (j : ℕ) := fun B => by
      rw [hs]
      constructor
      · exact fun h => ⟨((B - lo) / 2).toNat, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩; omega
    have hj : ∀ j ≤ m, (((lo + 2 * j : ℕ) : ℤ), ((lo + 2 * j : ℕ) : ℤ) - (δ + 2)) ∈ gridSite 3 a b c d := fun j hj =>
      (hs' _).2 ⟨j, hj, by push_cast; rfl⟩
    obtain ⟨X, hX⟩ := th_matrix hs' hw D x
    exact (thChain_sound h hm (fun j h => hQ _ (hj j h)) (fun j h => hP _ (hj j h)) (fun j h => hD _ (hj j h)) X).trans hX

/-- The diagonal of the form of zigzag `0`. -/
lemma th_diag {u v : ℕ} (hab : a ≤ b) (hcd : c ≤ d) {B : ℕ} (hB : ((B : ℤ), (B : ℤ) + 1) ∈ gridSite 3 a b c d) :
    ((4 * u * (thQ0 ((c + d + 2) ^ 2) ((d - c) ^ 2) B + thP0 ((a + b + 2) ^ 2) ((b - a) ^ 2) B) : ℕ) : ℝ) -
      ((3 * v * 52790 + 3 * u * (thNp ((c + d + 2) ^ 2) ((d - c) ^ 2) B + thNm ((a + b + 2) ^ 2) ((b - a) ^ 2) B + 2)
        : ℕ) : ℝ) ≤
    4 * u * ((256 * lkQ₀ a b c d B) ^ 2 + (256 * lkP₀ a b c d ((B : ℤ) - 2)) ^ 2) -
      3 * u * ((256 * lkNp a b c d B) ^ 2 + (256 * lkNm a b c d ((B : ℤ) + 2)) ^ 2) - 3 * v * 52790 := by
  have e1 := (th_q0 hcd hB).1
  have e2 := (th_p0 hab hB).1
  have e3 := (th_np hcd hB).2
  have e4 := (th_nm hab hB).2
  push_cast
  have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg _
  have f1 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hu
  have f2 := mul_le_mul_of_nonneg_left (add_le_add e3 e4) hu
  linarith

set_option maxHeartbeats 800000 in
/-- The first half of the test of a pairing: zigzag `0`. -/
theorem thPair_zero {u v : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hc : 1 ≤ c) (hodd : (a + b + c + d) % 2 = 1)
    (h0 : thChain (3 * v - 4 * u)
      (fun B => 3 * v * 52790 + 3 * u * (thNp ((c + d + 2) ^ 2) ((d - c) ^ 2) B + thNm ((a + b + 2) ^ 2) ((b - a) ^ 2) B + 2))
      (fun B => 4 * u * (thQ0 ((c + d + 2) ^ 2) ((d - c) ^ 2) B + thP0 ((a + b + 2) ^ 2) ((b - a) ^ 2) B))
      (thQ0 ((c + d + 2) ^ 2) ((d - c) ^ 2)) (thP0 ((a + b + 2) ^ 2) ((b - a) ^ 2))
      (max (max (b - a) (d - c - 1)) (2 - (a + b) % 2)) (min (a + b) (c + d - 1)) = true)
    (x : gridDiag 3 a b c d (-1) → ℝ) :
    0 ≤ ((3 * v - 4 * u : ℕ) : ℝ) * (65536 * ∑ r, (zigD₀ a b c d *ᵥ x) r ^ 2) +
      (-(3 * u * 65536) * ∑ p : gridDiag 3 a b c d (-1), (lam1 a b ((p : ℤ × ℤ).1 / 2) + lam2 c d ((p : ℤ × ℤ).1 / 2)) *
        x p ^ 2 - 3 * v * 52790 * ∑ p, x p ^ 2) := by
  have k0 := th_chain_matrix (a := a) (b := b) (c := c) (d := d) (δ := -3) (D := fun B =>
      4 * u * ((256 * lkQ₀ a b c d B) ^ 2 + (256 * lkP₀ a b c d ((B : ℤ) - 2)) ^ 2) -
      3 * u * ((256 * lkNp a b c d B) ^ 2 + (256 * lkNm a b c d ((B : ℤ) + 2)) ^ 2) - 3 * v * 52790) h0
    (by
      omega)
    (fun B => by
      rw [mem_gridSite]
      dsimp only
      omega)
    (fun B hB => by
      have hB : ((B : ℤ), (B : ℤ) + 1) ∈ gridSite 3 a b c d := by convert hB using 2; ring
      have := th_q0 hcd hB
      rw [lkQ₀_eq] at this
      exact this)
    (fun B hB => by
      have hB : ((B : ℤ), (B : ℤ) + 1) ∈ gridSite 3 a b c d := by convert hB using 2; ring
      have := th_p0 hab hB
      rw [lkP₀_eq, sub_add_cancel, show (B : ℤ) - 2 + 3 = B - (-3 + 2) by ring] at this
      exact this)
    (fun B hB => by
      have hB : ((B : ℤ), (B : ℤ) + 1) ∈ gridSite 3 a b c d := by convert hB using 2; ring
      exact th_diag hab hcd hB) x
  have hL : ∑ p : gridDiag 3 a b c d (-1), (fun B : ℕ =>
      4 * u * ((256 * lkQ₀ a b c d B) ^ 2 + (256 * lkP₀ a b c d ((B : ℤ) - 2)) ^ 2) -
      3 * u * ((256 * lkNp a b c d B) ^ 2 + (256 * lkNm a b c d ((B : ℤ) + 2)) ^ 2) - 3 * (v : ℝ) * 52790)
        (p : ℤ × ℤ).1.toNat * x p ^ 2 =
      -(3 * u * 65536) * ∑ p : gridDiag 3 a b c d (-1), (lam1 a b ((p : ℤ × ℤ).1 / 2) + lam2 c d ((p : ℤ × ℤ).1 / 2)) *
        x p ^ 2 - 3 * v * 52790 * ∑ p, x p ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    obtain ⟨⟨B, C⟩, hp⟩ := p
    obtain ⟨m1, m2⟩ := mem_gridDiag'.1 hp
    dsimp only at m2
    obtain rfl : C = B + 1 := by omega
    have hB : ((B.toNat : ℕ) : ℤ) = B := Int.toNat_of_nonneg (by rw [mem_gridSite] at m1; dsimp only at m1; omega)
    dsimp only
    rw [hB, ← lambda_eq m1 rfl]
    ring
  rw [← hL]
  exact k0

/-- The second half of the test of a pairing: zigzag `1`. -/
theorem thPair_one {u v : ℕ} (hab : a ≤ b) (hcd : c ≤ d) (hodd : (a + b + c + d) % 2 = 1)
    (h1 : thChain u (fun _ => (u + v) * 52790) (fun _ => 0) (thQ1 ((c + d + 2) ^ 2) ((d - c) ^ 2))
      (thP1 ((a + b + 2) ^ 2) ((b - a) ^ 2)) (max (b - a) (d - c + 3)) (min (a + b) (c + d + 3)) = true)
    (y : gridDiag 3 a b c d 3 → ℝ) :
    0 ≤ (u : ℝ) * (65536 * ∑ r, (zigD₁ a b c d *ᵥ y) r ^ 2) +
      ∑ p : gridDiag 3 a b c d 3, -(((u : ℝ) + v) * 52790) * y p ^ 2 := by
  have k1 := th_chain_matrix (a := a) (b := b) (c := c) (d := d) (δ := 1) (D := fun _ => -((u + v) * 52790)) h1
    (by
      omega)
    (fun B => by
      rw [mem_gridSite]
      dsimp only
      omega)
    (fun B hB => by
      have := th_q1 hcd (a := a) (b := b) (B := B) (by convert hB using 2; ring)
      rw [lkQ₁_eq] at this
      exact this)
    (fun B hB => by
      have := th_p1 hab (c := c) (d := d) (B := B) (by convert hB using 2; ring)
      rw [lkP₁_eq, sub_add_cancel, show (B : ℤ) - 2 - 1 = B - (1 + 2) by ring] at this
      exact this)
    (fun B _ => by
      push_cast; linarith) y
  exact k1

/-- The test of a pairing bounds the block of `T` below: `52790/65536 ≥ (7.18/8)²`. -/
theorem thPair_sound {u v : ℕ} (hu : 0 < u) (huv : 4 * u ≤ 3 * v) (hab : a ≤ b) (hcd : c ≤ d) (hc : 1 ≤ c)
    (hodd : (a + b + c + d) % 2 = 1) (h : thPair u v a b c d = true)
    (z : gridDiag 3 a b c d (-1) ⊕ gridDiag 3 a b c d 3 → ℝ) :
    52790 / 65536 * ∑ i, z i ^ 2 ≤ ∑ i, (tBlock a b c d *ᵥ z) i ^ 2 := by
  unfold thPair at h
  simp only [blkF_eq] at h
  obtain ⟨h0, h1⟩ := (Bool.and_eq_true _ _).mp h
  have hv : 0 < v := by omega
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  rw [tBlock, lowerBlock_sq, sum_sq_split]
  set x := z ∘ Sum.inl
  set y := z ∘ Sum.inr
  -- the coupling
  have hN := coupling_sq (coupling_identity a b c d) x
  rw [dotProduct_diagonal] at hN
  have hL' := thPair_zero hab hcd hc hodd h0 x
  have k1' := thPair_one hab hcd hodd h1 y
  rw [Nat.cast_sub huv] at hL'
  rw [← mul_sum] at k1'
  have hx := cross_tau (τ := (u : ℝ) / v) (by positivity) (zigN a b c d *ᵥ x) (zigD₁ a b c d *ᵥ y)
  rw [show (u : ℝ) / v / (1 + u / v) = u / (u + v) by field_simp; ring] at hx
  rw [hN] at hx
  push_cast at hL'
  generalize ∑ r, (zigD₀ a b c d *ᵥ x) r ^ 2 = s0 at *
  generalize ∑ r, (zigD₁ a b c d *ᵥ y) r ^ 2 = s1 at *
  generalize ∑ p : gridDiag 3 a b c d (-1), (lam1 a b ((p : ℤ × ℤ).1 / 2) + lam2 c d ((p : ℤ × ℤ).1 / 2)) * x p ^ 2 = Λ
    at *
  generalize ∑ i, ((zigN a b c d *ᵥ x) i + (zigD₁ a b c d *ᵥ y) i) ^ 2 = s2 at *
  generalize ∑ i, x i ^ 2 = X at *
  generalize ∑ i, y i ^ 2 = Y at *
  have g0 : 52790 / 65536 * X ≤ s0 - u / v * (4 / 3 * s0 + Λ) := by
    rw [← sub_nonneg]
    have : s0 - u / v * (4 / 3 * s0 + Λ) - 52790 / 65536 * X =
        ((3 * v - 4 * u) * (65536 * s0) + (-(3 * u * 65536) * Λ - 3 * v * 52790 * X)) / (3 * v * 65536) := by
      field_simp; ring
    rw [this]
    exact div_nonneg hL' (by positivity)
  have g1 : 52790 / 65536 * Y ≤ u / (u + v) * s1 := by
    rw [← sub_nonneg]
    have : u / (u + v) * s1 - 52790 / 65536 * Y =
        (u * (65536 * s1) + -((u + v) * 52790) * Y) / ((u + v) * 65536) := by
      field_simp; ring
    rw [this]
    exact div_nonneg k1' (by positivity)
  linarith

/-- From the block to the matrix `8T`. -/
theorem th_gap {l g : ℝ} (hg : 0 ≤ g) (hl : (g / 8) ^ 2 ≤ l)
    (h : ∀ z, l * ∑ i, z i ^ 2 ≤ ∑ i, (tBlock a b c d *ᵥ z) i ^ 2) : GapAtLeast (gridMatrix 2 2 3 a b c d) g := by
  have e : gridMatrix 2 2 3 a b c d = (8 : ℝ) • tMatrix a b c d := by
    ext p q
    change gridEntry 2 2 3 a b c d p q = 8 * gridEntry (1 / 4) (1 / 4) 3 a b c d p q
    unfold gridEntry linkKernel
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    split_ifs <;> ring
  intro μ hμ h0
  obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 hμ
  rw [e, smul_mulVec] at hx
  have h1 : HasEigenvalue (toLin' (tMatrix a b c d)) (μ / 8) := by
    refine hasEigenvalue_iff_mulVec.2 ⟨x, hx0, ?_⟩
    funext i
    have := congrFun hx i
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    linarith
  rw [← hasEigenvalue_submatrix (Equiv.ofBijective _ (blockSite_bijective a b c d))] at h1
  have h2 := h1
  rw [show (tMatrix a b c d).submatrix (Equiv.ofBijective _ (blockSite_bijective a b c d))
    (Equiv.ofBijective _ (blockSite_bijective a b c d)) = _ from tMatrix_eq_blocks a b c d] at h2
  obtain ⟨z, hz0, hz⟩ := hasEigenvalue_iff_mulVec.1 (bip_eigen h2 (div_ne_zero h0 (by norm_num)))
  have h3 := h z
  rw [← dotProduct_gram, hz, dotProduct_smul, smul_eq_mul] at h3
  have h4 : z ⬝ᵥ z = ∑ i, z i ^ 2 := sum_congr rfl fun i _ => (sq _).symm
  have h5 : 0 < ∑ i, z i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz0
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, by have : z i ≠ 0 := hi; positivity⟩
  rw [h4] at h3
  have h6 := hl.trans (le_of_mul_le_mul_right h3 h5)
  rw [div_pow, div_pow, div_le_div_iff_of_pos_right (by norm_num), ← sq_abs μ] at h6
  exact (pow_le_pow_iff_left₀ hg (abs_nonneg _) two_ne_zero).1 h6

theorem thTuple_sound (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hodd : (a + b + c + d) % 2 = 1)
    (h : thTuple a b c d = true) : GapAtLeast (gridMatrix 2 2 3 a b c d) 7.18 := by
  have key : ∀ {u v a b c d : ℕ}, 0 < u → 4 * u ≤ 3 * v → a ≤ b → c ≤ d → 1 ≤ c → (a + b + c + d) % 2 = 1 →
      thPair u v a b c d = true → GapAtLeast (gridMatrix 2 2 3 a b c d) 7.18 := fun hu huv h1 h2 h3 h4 h5 =>
    th_gap (by norm_num) (by norm_num) (thPair_sound hu huv h1 h2 h3 h4 h5)
  have swap : GapAtLeast (gridMatrix 2 2 3 c d a b) 7.18 → GapAtLeast (gridMatrix 2 2 3 a b c d) 7.18 :=
    (gap_perm 3 ![a, b, c, d] ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩ 7.18).1
  have hodd' : (c + d + a + b) % 2 = 1 := by omega
  unfold thTuple at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h
  · exact key (by norm_num) (by norm_num) hab hcd (by omega) hodd h
  · exact swap (key (by norm_num) (by norm_num) hcd hab ha hodd' h)
  · exact key (by norm_num) (by norm_num) hab hcd (by omega) hodd h
  · exact swap (key (by norm_num) (by norm_num) hcd hab ha hodd' h)
  · exact key (by norm_num) (by norm_num) hab hcd (by omega) hodd h
  · exact swap (key (by norm_num) (by norm_num) hcd hab ha hodd' h)

/-- The loops over `d`, `c` and `b`. -/
theorem thBlock_sound {b0 n : ℕ} (h : thBlock a b0 n = true) (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 40)
    (hb : b0 ≤ b) (hb' : b < b0 + n) : GapAtLeast (gridMatrix 2 2 3 a b c d) 7.18 := by
  by_cases hsite : (a + b + c + d) % 2 = 1 ∧ d ≤ a + b + c + 3
  · obtain ⟨hodd, hd3⟩ := hsite
    have h1 := blkAll_spec h (b - b0) (by omega)
    rw [blkF_eq, show Nat.add b0 (b - b0) = b by change b0 + (b - b0) = b; omega] at h1
    have h2 := blkAll_spec h1 (c - b) (by change c - b < 41 - b; omega)
    rw [blkF_eq, show Nat.add b (c - b) = c by change b + (c - b) = c; omega] at h2
    unfold thRow at h2
    rw [blkF_eq, blkF_eq] at h2
    have h3 := blkAll_spec h2 ((d - (c + (a + b + 1) % 2)) / 2) (by
      change _ < (min 40 (a + (b + c) + 3) + 2 - (c + (a + b + 1) % 2)) / 2
      omega)
    rw [blkF_eq, show Nat.add (Nat.add c (Nat.mod (Nat.add (Nat.add a b) 1) 2))
      (Nat.mul 2 ((d - (c + (a + b + 1) % 2)) / 2)) = d by
        change c + (a + b + 1) % 2 + 2 * ((d - (c + (a + b + 1) % 2)) / 2) = d; omega] at h3
    exact thTuple_sound ha hab hbc hcd hodd h3
  · refine gapAtLeast_of_eq_zero (fun p _ => ?_) _
    have := mem_gridSite.1 p.2
    omega

end VolumeGap

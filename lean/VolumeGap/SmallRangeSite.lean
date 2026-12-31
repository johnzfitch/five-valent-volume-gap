/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: the row of the elimination at a site
approximates the row of the Gram matrix.
-/
import VolumeGap.SmallRangeRow

namespace VolumeGap.SmallRange

lemma AS.nat_lt {k n m : ℕ} {α ε A : ℝ} (h : AS k n α ε) (hA : α ≤ A) (hm : A * 2 ^ k < 2 ^ m) : n < 2 ^ m := by
  have h1 := h.lo.trans hA
  rw [div_le_iff₀ (by positivity)] at h1
  exact_mod_cast h1.trans_lt hm

lemma AS.fin {e n : ℕ} {α ε : ℝ} (h : AS 36 n α ε) (he : 4 ≤ e) (hε : ε ≤ 32) : AS 0 (n >>> (36 + e)) (α / 2 ^ e) 3 := by
  have h1 : AS (0 + (36 + e)) n (α / 2 ^ e) (ε / 2 ^ e) := by rw [zero_add]; exact h.scale
  refine h1.shr.mono ?_
  have h2 : (2 : ℝ) ^ 4 ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) he
  have h3 : ε / 2 ^ e ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [pow_zero]; linarith

lemma sqrt_mul_le {p q A : ℝ} (hA : 0 ≤ A) (hp : p ≤ A) (hq : q ≤ A) : √p * √q ≤ A := by
  calc _ ≤ √A * √A := mul_le_mul (Real.sqrt_le_sqrt hp) (Real.sqrt_le_sqrt hq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = A := Real.mul_self_sqrt hA

lemma shr_lt {e n : ℕ} (he : 4 ≤ e) (h : n < 2 ^ 77) : n >>> (36 + e) < 2 ^ 37 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right two_pos (by omega))

/-- The numbers of a pair. -/
lemma pair_facts {a b x : ℕ} (ha : a ≤ 38) (hb : b ≤ 38) (hx : inR a b x = true) (h0 : 1 ≤ x) :
    AS 36 (hN 36 a b x) (hR a b x) (1 / 2 ^ 36) ∧ AS 36 (hN 36 a b (x + 2)) (hR a b (x + 2)) (1 / 2 ^ 36) ∧
      AS 30 (rv a b x) (√(hR a b x)) (1 / 2 ^ 30) ∧ AS 30 (rv a b (x + 2)) (√(hR a b (x + 2))) (1 / 2 ^ 30) ∧
      AS 20 ((rv a b (x + 2) * rv a b (x + 4)) >>> 40) (√(hR a b (x + 2)) * √(hR a b (x + 4))) (1 / 2 ^ 19) ∧
      hR a b x ≤ 8192 ∧ hR a b (x + 2) ≤ 8192 ∧ √(hR a b x) ≤ 91 ∧ √(hR a b (x + 2)) ≤ 91 ∧ √(hR a b (x + 4)) ≤ 91 := by
  rw [inR_iff] at hx
  have r2 := rv_spec (a := a) (b := b) (x := x + 2) (by omega) (by omega) (by omega)
  have r4 := rv_spec (a := a) (b := b) (x := x + 4) (by omega) (by omega) (by omega)
  have b2 := sqrt_hR_le (x := x + 2) ha hb (by omega) (by omega) (by omega)
  have b4 := sqrt_hR_le (x := x + 4) ha hb (by omega) (by omega) (by omega)
  refine ⟨hN_spec (by omega) (by omega) (by omega) h0, hN_spec (by omega) (by omega) (by omega) (by omega),
    rv_spec (by omega) (by omega) h0, r2, ?_, hR_le ha hb (by omega) (by omega) (by omega) h0,
    hR_le ha hb (by omega) (by omega) (by omega) (by omega), sqrt_hR_le ha hb (by omega) (by omega) h0, b2, b4⟩
  have h : AS (20 + 40) (rv a b (x + 2) * rv a b (x + 4)) _ _ := r2.mul r4 b2 b4
  exact h.shr.mono (by norm_num)

/-- **The row at a site.** -/
theorem row_site {S e w u v a z i c x y : ℕ} (hS : S ≤ 38) (hw : 3 ≤ w) (he : 4 ≤ e) (he' : e ≤ 8) (hi : i ≤ 38) (hc : c ≤ 75)
    (hu : u ≤ 38) (hv : v ≤ 38) (ha : a ≤ 38) (hz : z ≤ 38) (hx : inR u v x = true) (hy : inR a z y = true) (hx0 : 1 ≤ x)
    (hy0 : 1 ≤ y) :
    ∃ X0 X1 X2 X3 X4 : ℕ, (X0 < 2 ^ 45 ∧ X1 < 2 ^ 45 ∧ X2 < 2 ^ 45 ∧ X3 < 2 ^ 45 ∧ X4 < 2 ^ 45) ∧
      (pe (36 + e) (m1N w) (pa S (81 * (w + 1)) i c) (xe u v x)).1 +
        ((qe (36 + e) (m2N w) (m3N w) (qa S (81 * (w + 1)) (81 * w) i c) (xe a z y)).1 +
          Nat.land (Nat.shiftRight ((pe (36 + e) (m1N w) (pa S (81 * (w + 1)) i c) (xe u v x)).2 *
            (qe (36 + e) (m2N w) (m3N w) (qa S (81 * (w + 1)) (81 * w) i c) (xe a z y)).2) (36 + e)) (m3N w)) =
        lan 81 (w + 2) (sp 0 w X0 X1 X2 X3 X4) ∧
      AS 0 X0 (√(hR u v (x + 2)) * √(hR u v (x + 4)) * (√(fN S (i + 1)) * √(fN S (i + 2)) * (√(gN S (c + 1)) * √(gN S (c + 2)))) /
        2 ^ e) 3 ∧
      AS 0 X1 (√(hR u v (x + 2)) * (√(hR a z (y + 2)) * (((fN S i : ℝ) + fN S (i + 1)) * (√(gN S (c + 1)) * √(gN S (c + 2))))) /
        2 ^ e) 3 ∧
      AS 0 X2 (√(hR a z (y + 2)) * √(hR a z (y + 4)) * (√(fN S (i - 1)) * √(fN S i) * (√(gN S (c + 1)) * √(gN S (c + 2)))) /
        2 ^ e) 3 ∧
      AS 0 X3 (√(hR u v (x + 2)) * (√(hR a z y) * (((gN S c : ℝ) + gN S (c + 1)) * (√(fN S (i + 1)) * √(fN S (i + 2))))) /
        2 ^ e) 3 ∧
      AS 0 X4 ((hR u v x * (fN S i * gN S c) + hR u v (x + 2) * (fN S (i + 1) * gN S (c + 1)) +
        (hR a z y * (fN S (i + 1) * gN S c) + hR a z (y + 2) * (fN S i * gN S (c + 1)))) / 2 ^ e) 6 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := pair_facts hu hv hx hx0
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := pair_facts ha hz hy hy0
  have hf : ∀ j, (fN S j : ℝ) ≤ 512 := fun j => by exact_mod_cast fN_le (i := j) hS
  have hg : ∀ j, j ≤ 77 → (gN S j : ℝ) ≤ 16384 := fun j hj => by exact_mod_cast gN_le hS hj
  have g1 := hg c (by omega)
  have g2 := hg (c + 1) (by omega)
  have g3 := hg (c + 2) (by omega)
  have ff := sqv_spec (fN S (i + 1)) (fN S (i + 2))
  have ff0 := sqv_spec (fN S (i - 1)) (fN S i)
  have gg := sqv_spec (gN S (c + 1)) (gN S (c + 2))
  have bff := sqrt_mul_le (by norm_num) (hf (i + 1)) (hf (i + 2))
  have bff0 := sqrt_mul_le (by norm_num) (hf (i - 1)) (hf i)
  have bgg := sqrt_mul_le (by norm_num) g2 g3
  have n0 : ∀ t : ℝ, 0 ≤ √t := Real.sqrt_nonneg
  -- the products of the site
  have C1 : AS 16 _ _ (1 / 2 ^ 14) := (show AS (16 + 44) _ _ _ from ff.mul gg bff bgg).shr.mono (by norm_num)
  have C2 : AS 16 _ _ (1 / 2 ^ 14) := (show AS (16 + 44) _ _ _ from ff0.mul gg bff0 bgg).shr.mono (by norm_num)
  have bC1 := mul_le_mul bff bgg (by positivity) (by norm_num)
  have bC2 := mul_le_mul bff0 bgg (by positivity) (by norm_num)
  have fs : AS 0 (fN S i + fN S (i + 1)) ((fN S i : ℝ) + fN S (i + 1)) (0 + 0) := (AS.nat _).add (AS.nat _)
  have gs : AS 0 (gN S c + gN S (c + 1)) ((gN S c : ℝ) + gN S (c + 1)) (0 + 0) := (AS.nat _).add (AS.nat _)
  have bfs : (fN S i : ℝ) + fN S (i + 1) ≤ 1024 := by linarith [hf i, hf (i + 1)]
  have bgs : (gN S c : ℝ) + gN S (c + 1) ≤ 32768 := by linarith
  have G : AS 20 _ _ (1 / 2 ^ 18) := (show AS (20 + 10) _ _ _ from fs.mul gg bfs bgg).shr.mono (by norm_num)
  have H : AS 20 _ _ (1 / 2 ^ 14) := (show AS (20 + 10) _ _ _ from gs.mul ff bgs bff).shr.mono (by norm_num)
  have bG := mul_le_mul bfs bgg (by positivity) (by norm_num)
  have bH := mul_le_mul bgs bff (by positivity) (by norm_num)
  -- the lanes
  have bp5 := mul_le_mul p9 p10 (n0 _) (by norm_num)
  have bq5 := mul_le_mul q9 q10 (n0 _) (by norm_num)
  have L0 : AS 36 _ _ _ := p5.mul C1 bp5 bC1
  have L2 : AS 36 _ _ _ := q5.mul C2 bq5 bC2
  have R1 : AS (6 + 44) _ _ _ := q4.mul G q9 bG
  have R3 : AS (6 + 44) _ _ _ := q3.mul H q8 bH
  have bR1 := mul_le_mul q9 bG (by positivity) (by norm_num)
  have bR3 := mul_le_mul q8 bH (by positivity) (by norm_num)
  have L1 : AS 36 _ _ _ := p4.mul R1.shr p9 bR1
  have L3 : AS 36 _ _ _ := p4.mul R3.shr p9 bR3
  have bL0 := mul_le_mul bp5 bC1 (by positivity) (by norm_num)
  have bL2 := mul_le_mul bq5 bC2 (by positivity) (by norm_num)
  have bL1 := mul_le_mul p9 bR1 (by positivity) (by norm_num)
  have bL3 := mul_le_mul p9 bR3 (by positivity) (by norm_num)
  have fg : ∀ j l : ℕ, l ≤ 77 → AS 0 (fN S j * gN S l) ((fN S j : ℝ) * gN S l) 0 ∧ (fN S j : ℝ) * gN S l ≤ 512 * 16384 := fun j l hl =>
    ⟨((AS.nat _).mul (AS.nat _) (hf j) (hg l hl)).mono (by norm_num),
      mul_le_mul (hf j) (hg l hl) (Nat.cast_nonneg _) (by norm_num)⟩
  obtain ⟨a1, a1'⟩ := fg i c (by omega)
  obtain ⟨a2, a2'⟩ := fg (i + 1) (c + 1) (by omega)
  obtain ⟨a3, a3'⟩ := fg (i + 1) c (by omega)
  obtain ⟨a4, a4'⟩ := fg i (c + 1) (by omega)
  have D1 : AS 36 _ _ _ := (p1.mul a1 p6 a1').add (p2.mul a2 p7 a2')
  have D2 : AS 36 _ _ _ := (q1.mul a3 q6 a3').add (q2.mul a4 q7 a4')
  have bD1 := add_le_add (mul_le_mul p6 a1' a1.nonneg (by norm_num)) (mul_le_mul p7 a2' a2.nonneg (by norm_num))
  have bD2 := add_le_add (mul_le_mul q6 a3' a3.nonneg (by norm_num)) (mul_le_mul q7 a4' a4.nonneg (by norm_num))
  have N0 := L0.nat_lt (m := 77) bL0 (by norm_num)
  have N1 := L1.nat_lt (m := 77) bL1 (by norm_num)
  have N2 := L2.nat_lt (m := 77) bL2 (by norm_num)
  have N3 := L3.nat_lt (m := 77) bL3 (by norm_num)
  have N4 := D1.nat_lt (m := 77) bD1 (by norm_num)
  have N5 := D2.nat_lt (m := 77) bD2 (by norm_num)
  have M1 := R1.nat_lt (m := 81) bR1 (by norm_num)
  have M3 := R3.nat_lt (m := 81) bR3 (by norm_num)
  have T1 := q1.nat_lt (m := 50) q6 (by norm_num)
  have T2 := q2.nat_lt (m := 50) q7 (by norm_num)
  have T3 := q5.nat_lt (m := 50) bq5 (by norm_num)
  have T4 := q3.nat_lt (m := 50) q8 (by norm_num)
  have T5 := q4.nat_lt (m := 50) q9 (by norm_num)
  have T6 := p4.nat_lt (m := 49) p9 (by norm_num)
  have hτ : 64 * c + i < 2 ^ 13 := by omega
  have key := row_int hw he he' (z5 := rv u v x) (z1 := 0) (z2 := 0) N0 N4
    (lt_of_lt_of_le (Nat.mul_lt_mul'' hτ (show _ < 2 ^ 52 by omega)) (by norm_num)) N2 N5
    (lt_of_lt_of_le (Nat.mul_lt_mul'' hτ (show _ < 2 ^ 51 by omega)) (by norm_num)) M1 M3 T6 N1 N3
  have s0 := shr_lt he N0
  have s1 := shr_lt he N1
  have s2 := shr_lt he N2
  have s3 := shr_lt he N3
  have s4 := shr_lt he N4
  have s5 := shr_lt he N5
  refine ⟨_, _, _, _, _, ⟨?_, ?_, ?_, ?_, ?_⟩, key, L0.fin he (by norm_num), L1.fin he (by norm_num), L2.fin he (by norm_num),
    L3.fin he (by norm_num), ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · have := (D1.fin he (by norm_num)).add (D2.fin he (by norm_num))
    rw [← add_div] at this
    exact this.mono (by norm_num)

end VolumeGap.SmallRange

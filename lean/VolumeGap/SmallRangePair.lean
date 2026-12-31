/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: if the elimination of the tables of two
pairs succeeds, the grid of the two pairs has the gap.
-/
import VolumeGap.SmallRangeSum

namespace VolumeGap.SmallRange

open Finset Matrix

variable {S u v a z w κ : ℕ}

/-- The numbers of the site `k`. -/
def iof (w κ k : ℕ) : ℕ := 2 * (k % w) + κ
def cof (w k : ℕ) : ℕ := 2 * (k / w) + 1
def xof (w κ k : ℕ) : ℕ := iof w κ k + cof w k
def yof (S w κ k : ℕ) : ℕ := S + cof w k - iof w κ k

lemma AS.low {n : ℕ} {α ε q : ℝ} (h : AS 0 n α ε) : (n : ℝ) * q ≤ α * q + ε * |q| := by
  have h1 := h.lo
  have h2 := h.hi
  rw [pow_zero, div_one] at h1 h2
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hq]
    nlinarith [mul_nonneg (show 0 ≤ ε by linarith) hq, mul_le_mul_of_nonneg_right h1 hq]
  · rw [abs_of_nonpos hq]; nlinarith

lemma two_abs_le (p q : ℝ) : 2 * |p * q| ≤ p ^ 2 + q ^ 2 := by
  rw [abs_mul, ← sq_abs p, ← sq_abs q]; nlinarith [sq_nonneg (|p| - |q|)]

/-- The table of the first pair, the table of the second pair. -/
def IsP (S e w κ u v : ℕ) (P : PL) : Prop := ∀ r d, d < w → P.at (d + w * r) = if r < 38 then
  (if inR u v (κ + 1 + 2 * (d + r)) then some (xe u v (κ + 1 + 2 * (d + r))) else none).map
    (pe (36 + e) (m1N w) (pa S (81 * (w + 1)) (2 * d + κ) (2 * r + 1))) else none
def IsQ (S e w κ a z : ℕ) (Q : PL) : Prop := ∀ r d, d < w → Q.at (d + w * r) = if r < 38 then
  (if inR a z (S + 3 - (κ + 2 * w) + 2 * (w - 1 - d + r)) then some (xe a z (S + 3 - (κ + 2 * w) + 2 * (w - 1 - d + r)))
    else none).map (qe (36 + e) (m2N w) (m3N w) (qa S (81 * (w + 1)) (81 * w) (2 * (w - 1 - (w - 1 - d)) + κ) (2 * r + 1))) else none

theorem pair_sound {e : ℕ} (h : Lay S u v a z w κ) (he : 4 ≤ e) (he' : e ≤ 8) {P Q : PL} (hP : IsP S e w κ u v P)
    (hQ : IsQ S e w κ a z Q) (hr : start (Run (w + 1) (lamN w e) (36 + e) (m3N w))
      (1208925819614629174706176 * (ones 81 (w + 1 + 1) * ones (81 * (w + 1 + 1)) (w + 1 + 1))) P Q = true) :
    GapAtLeast (gridMatrix 2 2 S u v a z) 4.5579607 := by
  have hw3 := h.w0
  have hw19 := h.w19
  have hw : 0 < w := by omega
  have htop := h.top
  have hκ := h.κ1
  have hS := h.S38
  -- the tables at a site
  have hP' : ∀ k, P.at k = if k / w < 38 ∧ inR u v (xof w κ k) = true then
      some (pe (36 + e) (m1N w) (pa S (81 * (w + 1)) (iof w κ k) (cof w k)) (xe u v (xof w κ k))) else none := fun k => by
    have h1 := hP (k / w) (k % w) (Nat.mod_lt k hw)
    rw [Nat.mod_add_div] at h1
    rw [h1, show κ + 1 + 2 * (k % w + k / w) = xof w κ k by unfold xof iof cof; ring]
    by_cases h2 : k / w < 38 <;> by_cases h3 : inR u v (xof w κ k) = true
    · rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left ⟨h2, h3⟩]; rfl
    · rw [ite_eq_left h2, ite_eq_right h3, ite_eq_right fun h => h3 h.2]; rfl
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.1]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.1]
  have hQ' : ∀ k, Q.at k = if k / w < 38 ∧ inR a z (yof S w κ k) = true then
      some (qe (36 + e) (m2N w) (m3N w) (qa S (81 * (w + 1)) (81 * w) (iof w κ k) (cof w k)) (xe a z (yof S w κ k)))
        else none := fun k => by
    have h0 := Nat.mod_lt k hw
    have h1 := hQ (k / w) (k % w) h0
    rw [Nat.mod_add_div] at h1
    rw [h1, show S + 3 - (κ + 2 * w) + 2 * (w - 1 - k % w + k / w) = yof S w κ k by unfold yof iof cof; omega,
      show w - 1 - (w - 1 - k % w) = k % w by omega]
    by_cases h2 : k / w < 38 <;> by_cases h3 : inR a z (yof S w κ k) = true
    · rw [ite_eq_left h2, ite_eq_left h3, ite_eq_left ⟨h2, h3⟩]; rfl
    · rw [ite_eq_left h2, ite_eq_right h3, ite_eq_right fun h => h3 h.2]; rfl
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.1]
    · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.1]
  -- the rows
  have hrow : ∀ k, ∃ X0 X1 X2 X3 X4 : ℕ, (k / w < 38 ∧ inR u v (xof w κ k) = true ∧ inR a z (yof S w κ k) = true) →
      (X0 < 2 ^ 45 ∧ X1 < 2 ^ 45 ∧ X2 < 2 ^ 45 ∧ X3 < 2 ^ 45 ∧ X4 < 2 ^ 45) ∧ (∀ p t q r, P.at k = some (p, t) →
        Q.at k = some (q, r) → p + (q + Nat.land (Nat.shiftRight (t * r) (36 + e)) (m3N w)) =
          lan 81 (w + 1 + 1) (sp 0 w X0 X1 X2 X3 X4)) ∧
      AS 0 X0 (c0 S u v (iof w κ k) (cof w k) (xof w κ k) / 2 ^ e) 3 ∧
      AS 0 X1 (c1 S u v a z (iof w κ k) (cof w k) (xof w κ k) (yof S w κ k) / 2 ^ e) 3 ∧
      AS 0 X2 (c2 S a z (iof w κ k) (cof w k) (yof S w κ k) / 2 ^ e) 3 ∧
      AS 0 X3 (c3 S u v a z (iof w κ k) (cof w k) (xof w κ k) (yof S w κ k) / 2 ^ e) 3 ∧
      AS 0 X4 (c4 S u v a z (iof w κ k) (cof w k) (xof w κ k) (yof S w κ k) / 2 ^ e) 6 := fun k => by
    by_cases hc : k / w < 38 ∧ inR u v (xof w κ k) = true ∧ inR a z (yof S w κ k) = true
    swap
    · exact ⟨0, 0, 0, 0, 0, fun h => absurd h hc⟩
    obtain ⟨h1, h2, h3⟩ := hc
    have hi : iof w κ k ≤ S := h.i_le k
    obtain ⟨X0, X1, X2, X3, X4, hX, hsum, r0, r1, r2, r3, r4⟩ := row_site (S := S) (e := e) (w := w) (i := iof w κ k)
      (c := cof w k) hS hw3 he he' (by omega) (by unfold cof; omega) h.u38 h.v38 h.a38 h.z38 h2 h3 (by unfold xof cof; omega)
      (by unfold yof cof at *; omega)
    refine ⟨X0, X1, X2, X3, X4, fun _ => ⟨hX, fun p t q r hp hq => ?_, r0, r1, r2, r3, r4⟩⟩
    rw [hP' k, ite_eq_left ⟨h1, h2⟩] at hp
    rw [hQ' k, ite_eq_left ⟨h1, h3⟩] at hq
    have hp' := Option.some.inj hp
    have hq' := Option.some.inj hq
    rw [hp', hq'] at hsum
    exact hsum
  choose X0 X1 X2 X3 X4 hX using hrow
  obtain ⟨X, hXdef⟩ : ∃ X : ℕ → ℕ → ℕ, X = fun k => sp 0 w (X0 k) (X1 k) (X2 k) (X3 k) (X4 k) := ⟨_, rfl⟩
  have hRows : Rows (w + 1) (36 + e) (m3N w) P Q X := by
    intro k p t q r hp hq
    have h1 : k / w < 38 ∧ inR u v (xof w κ k) = true := by
      by_contra hc; rw [hP' k, ite_eq_right hc] at hp; simp at hp
    have h2 : k / w < 38 ∧ inR a z (yof S w κ k) = true := by
      by_contra hc; rw [hQ' k, ite_eq_right hc] at hq; simp at hq
    obtain ⟨⟨b0, b1, b2, b3, b4⟩, hs, -⟩ := hX k ⟨h1.1, h1.2, h2.2⟩
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [hXdef]; unfold sp; dsimp only; split_ifs <;> first | assumption | norm_num
    · rw [hXdef]; exact hs p t q r hp hq
  -- the vector
  refine gap_of_class gridMatrix_isHermitian (col := fun p => gridColour S p) gridMatrix_eq_zero_of_colour ?_ (by norm_num)
  intro y hy
  obtain ⟨f, hf⟩ : ∃ f : ℤ × ℤ → ℝ, f = fun q => if h : q ∈ gridSite S u v a z then y ⟨q, h⟩ else 0 := ⟨_, rfl⟩
  have hf0 : ∀ p, p ∉ gridSite S u v a z → f p = 0 := fun p hp => by rw [hf]; simp [hp]
  have hfy : ∀ p : gridSite S u v a z, y p = f p := fun p => by rw [hf]; simp
  have hfc : ∀ p, gridColour S p = true → f p = 0 := fun p hp => by
    by_cases h1 : p ∈ gridSite S u v a z
    · rw [← hfy ⟨p, h1⟩]; exact hy _ hp
    · exact hf0 p h1
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℕ → ℝ, ζ = fun k => f (ptk S w κ k) := ⟨_, rfl⟩
  have hpt : ∀ k, ptk S w κ k = ((xof w κ k : ℤ), (yof S w κ k : ℤ)) := fun k => rfl
  have hζ0 : ∀ k, ζ k ≠ 0 → k / w < 38 ∧ inR u v (xof w κ k) = true ∧ inR a z (yof S w κ k) = true := fun k hk => by
    have h1 : ptk S w κ k ∈ gridSite S u v a z := by
      by_contra h1; exact hk (by rw [hζ]; exact hf0 _ h1)
    obtain ⟨⟨m1, m2, m3, m4⟩, ⟨m5, m6, m7, m8⟩, -⟩ := mem_gridSite.1 h1
    rw [hpt] at m1 m2 m3 m4 m5 m6 m7 m8
    dsimp only at m1 m2 m3 m4 m5 m6 m7 m8
    have l3 := h.u38
    have l4 := h.v38
    refine ⟨?_, inR_iff.2 ⟨?_, ?_, ?_⟩, inR_iff.2 ⟨?_, ?_, ?_⟩⟩ <;> [unfold xof cof at m3; skip; skip; skip; skip; skip; skip] <;> omega
  have hζN : ∀ k, 38 * w ≤ k → ζ k = 0 := fun k hk => by
    by_contra h1
    have h2 := (hζ0 k h1).1
    rw [Nat.div_lt_iff_lt_mul hw] at h2
    omega
  have hmain := start_sound (n := w + 1) (lam := lamN w e) (by omega) (by omega) P Q X ζ (38 * w) hr hRows (fun k hk => by
    obtain ⟨h1, h2, h3⟩ := hζ0 k hk
    rw [hP' k, hQ' k, ite_eq_left ⟨h1, h2⟩, ite_eq_left ⟨h1, h3⟩]; exact ⟨rfl, rfl⟩) hζN
  -- the norms
  have n1 : ∑ p, y p ^ 2 = ∑ k ∈ range (38 * w), ζ k ^ 2 := by
    have e1 : ∑ p, y p ^ 2 = ∑ p ∈ gridSite S u v a z, f p ^ 2 := by
      rw [← Finset.sum_coe_sort (gridSite S u v a z) (fun p => f p ^ 2)]
      exact sum_congr rfl fun p _ => congrArg (· ^ 2) (hfy p)
    rw [e1, sum_class h (F := fun p => f p ^ 2) (fun p hp => by simp [hf0 p hp]) (fun p hp => by simp [hfc p hp]), hζ]
  have n2 : ∑ p, (gridMatrix 2 2 S u v a z *ᵥ y) p ^ 2 = ∑ k ∈ range (38 * w),
      gramF (fun p => 2 * gridX S u v p) (fun p => 2 * gridD S a z p) f (ptk S w κ k) := by
    have hop : ∀ p, gridOp 2 2 S u v a z f p = 2 * gridX S u v (p.1 + 2, p.2) * f (p.1 + 2, p.2) +
        2 * gridX S u v p * f (p.1 - 2, p.2) + 2 * gridD S a z (p.1, p.2 + 2) * f (p.1, p.2 + 2) +
        2 * gridD S a z p * f (p.1, p.2 - 2) := fun p => by rw [gridOp_apply, abs_two]
    have e1 : ∑ p, (gridMatrix 2 2 S u v a z *ᵥ y) p ^ 2 = ∑ p ∈ gridSite S u v a z, gridOp 2 2 S u v a z f p ^ 2 := by
      rw [← Finset.sum_coe_sort (gridSite S u v a z) (fun p => gridOp 2 2 S u v a z f p ^ 2)]
      exact sum_congr rfl fun p _ => congrArg (· ^ 2) (by rw [hf]; exact gridMatrix_mulVec y p)
    rw [e1, ← sum_class h (F := gramF (fun p => 2 * gridX S u v p) (fun p => 2 * gridD S a z p) f)
      (fun p hp => by unfold gramF; rw [hf0 p hp]; ring) (fun p hp => by unfold gramF; rw [hfc p hp]; ring)]
    have hG : ∀ p, p ∉ gridSite S u v a z → 2 * gridX S u v (p.1 + 2, p.2) * f (p.1 + 2, p.2) +
        2 * gridX S u v p * f (p.1 - 2, p.2) + 2 * gridD S a z (p.1, p.2 + 2) * f (p.1, p.2 + 2) +
        2 * gridD S a z p * f (p.1, p.2 - 2) = 0 := fun p hp => by rw [← hop]; exact gridOp_support hf0 hp
    rw [sum_congr rfl fun p _ => congrArg (· ^ 2) (hop p)]
    exact gram_sum (X := fun p => 2 * gridX S u v p) (D := fun p => 2 * gridD S a z p) hf0 hG
  rw [n1, n2]
  -- the comparison at a site
  have hsite : ∀ k ∈ range (38 * w), rowF (w + 1) X ζ k ≤
      4 / 2 ^ e * gramF (fun p => 2 * gridX S u v p) (fun p => 2 * gridD S a z p) f (ptk S w κ k) +
        3 * (4 * ζ k ^ 2 + ζ (k + w + 1) ^ 2 + ζ (k + w) ^ 2 + ζ (k + w - 1) ^ 2 + ζ (k + 1) ^ 2) := by
    intro k _
    by_cases hk : ζ k = 0
    · have h1 : f (ptk S w κ k) = 0 := by rw [hζ] at hk; exact hk
      have h2 : rowF (w + 1) X ζ k = 0 := by unfold rowF; rw [hk]; ring
      have h3 : gramF (fun p => 2 * gridX S u v p) (fun p => 2 * gridD S a z p) f (ptk S w κ k) = 0 := by
        unfold gramF; rw [h1]; ring
      rw [h2, h3]; positivity
    · have hin := hζ0 k hk
      obtain ⟨-, -, r0, r1, r2, r3, r4⟩ := hX k hin
      have hi : iof w κ k ≤ S := h.i_le k
      have hm := Nat.mod_lt k hw
      have hcoef := gram_coef (S := S) (u := u) (v := v) (a := a) (z := z) (i := iof w κ k) (c := cof w k) (x := xof w κ k)
        (y := yof S w κ k) rfl (by unfold yof; omega) hin.2.1 hin.2.2 (by unfold xof cof; omega) (by unfold yof cof; omega) f
      have z0 : ζ k = f ((xof w κ k : ℤ), (yof S w κ k : ℤ)) := by rw [hζ]; exact congrArg f (hpt k)
      have fz : fN S 0 = 0 := Nat.zero_mul _
      have ft : ∀ j, S + 1 ≤ j → fN S j = 0 := fun j hj => by
        change j * (S + 1 - j) = 0; rw [Nat.sub_eq_zero_of_le hj, mul_zero]
      have ff0 : ¬k % w + 1 < w → √(fN S (iof w κ k + 1) : ℝ) * √(fN S (iof w κ k + 2) : ℝ) = 0 := fun hd => by
        rcases htop with h1 | h1
        · rw [ft (iof w κ k + 2) (by unfold iof; omega)]; simp
        · rw [ft (iof w κ k + 1) (by unfold iof; omega)]; simp
      have z1 : c1 S u v a z (iof w κ k) (cof w k) (xof w κ k) (yof S w κ k) * f ((xof w κ k : ℤ) + 2, (yof S w κ k : ℤ) + 2) =
          c1 S u v a z (iof w κ k) (cof w k) (xof w κ k) (yof S w κ k) * ζ (k + w) := by
        have : ζ (k + w) = f ((xof w κ k : ℤ) + 2, (yof S w κ k : ℤ) + 2) := by rw [hζ]; dsimp only; rw [ptk_up h, hpt]
        rw [this]
      have z3 : c3 S u v a z (iof w κ k) (cof w k) (xof w κ k) (yof S w κ k) * f ((xof w κ k : ℤ) + 2, (yof S w κ k : ℤ) - 2) =
          c3 S u v a z (iof w κ k) (cof w k) (xof w κ k) (yof S w κ k) * ζ (k + 1) := by
        by_cases hd : k % w + 1 < w
        · have : ζ (k + 1) = f ((xof w κ k : ℤ) + 2, (yof S w κ k : ℤ) - 2) := by rw [hζ]; dsimp only; rw [ptk_right h hd, hpt]
          rw [this]
        · unfold c3; rw [ff0 hd]; ring
      have z4 : c0 S u v (iof w κ k) (cof w k) (xof w κ k) * f ((xof w κ k : ℤ) + 4, (yof S w κ k : ℤ)) =
          c0 S u v (iof w κ k) (cof w k) (xof w κ k) * ζ (k + w + 1) := by
        by_cases hd : k % w + 1 < w
        · have : ζ (k + w + 1) = f ((xof w κ k : ℤ) + 4, (yof S w κ k : ℤ)) := by rw [hζ]; dsimp only; rw [ptk_diag h hd, hpt]
          rw [this]
        · unfold c0; rw [ff0 hd]; ring
      have z2 : c2 S a z (iof w κ k) (cof w k) (yof S w κ k) * f ((xof w κ k : ℤ), (yof S w κ k : ℤ) + 4) =
          c2 S a z (iof w κ k) (cof w k) (yof S w κ k) * ζ (k + w - 1) := by
        by_cases hd : k % w = 0
        · have : √(fN S (iof w κ k - 1) : ℝ) = 0 := by
            rw [show iof w κ k - 1 = 0 by unfold iof; omega, fz]; simp
          unfold c2; rw [this]; ring
        · have : ζ (k + w - 1) = f ((xof w κ k : ℤ), (yof S w κ k : ℤ) + 4) := by rw [hζ]; dsimp only; rw [ptk_left h hd, hpt]
          rw [this]
      rw [z1, z2, z3, z4, ← z0] at hcoef
      rw [rowF_sp hw3 (X := X) (X0 := X0 k) (X1 := X1 k) (X2 := X2 k) (X3 := X3 k) (X4 := X4 k) (by rw [hXdef]), hpt]
      have q0 := r0.low (q := ζ k * ζ (k + w + 1))
      have q1 := r1.low (q := ζ k * ζ (k + w))
      have q2 := r2.low (q := ζ k * ζ (k + w - 1))
      have q3 := r3.low (q := ζ k * ζ (k + 1))
      have q4 := r4.lo
      rw [pow_zero, div_one] at q4
      replace q4 := mul_le_mul_of_nonneg_right q4 (sq_nonneg (ζ k))
      have a0 := two_abs_le (ζ k) (ζ (k + w + 1))
      have a1 := two_abs_le (ζ k) (ζ (k + w))
      have a2 := two_abs_le (ζ k) (ζ (k + w - 1))
      have a3 := two_abs_le (ζ k) (ζ (k + 1))
      have e1 : 4 / 2 ^ e * gramF (fun p => 2 * gridX S u v p) (fun p => 2 * gridD S a z p) f ((xof w κ k : ℤ), (yof S w κ k : ℤ)) =
        (4 * gramF (fun p => 2 * gridX S u v p) (fun p => 2 * gridD S a z p) f ((xof w κ k : ℤ), (yof S w κ k : ℤ))) / 2 ^ e := by ring
      rw [e1, hcoef]
      have e2 : ∀ d0 d1 d2 d3 d4 g0 g1 g2 g3 g4 E : ℝ, (d4 * g4 ^ 2 + 2 * g4 * (d0 * g0 + d1 * g1 + d2 * g2 + d3 * g3)) / E =
          d4 / E * g4 ^ 2 + 2 * (d0 / E * (g4 * g0) + d1 / E * (g4 * g1) + d2 / E * (g4 * g2) + d3 / E * (g4 * g3)) := by
        intros; ring
      rw [e2]
      linarith
  have hs := sum_le_sum hsite
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum] at hs
  have t1 := shift_le hζN (w + 1)
  have t2 := shift_le hζN w
  have t3 := shift_le hζN (w - 1)
  have t4 := shift_le hζN 1
  simp only [← add_assoc] at t1
  simp only [← Nat.add_sub_assoc (show 1 ≤ w by omega)] at t3
  rw [sum_add_distrib, ← mul_sum] at hmain
  set Z := ∑ k ∈ range (38 * w), ζ k ^ 2 with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun _ _ => sq_nonneg _
  set T := ∑ k ∈ range (38 * w), gramF (fun p => 2 * gridX S u v p) (fun p => 2 * gridD S a z p) f (ptk S w κ k) with hT
  have hlam : (lamN w e : ℝ) = ((84 >>> e : ℕ) : ℝ) + 1 + (w + 2) * (w + 2) + 60 := by
    unfold lamN; push_cast; rfl
  rw [hlam] at hmain
  have h84 : (84 : ℝ) / 2 ^ e ≤ ((84 >>> e : ℕ) : ℝ) + 1 := by
    have := (floor_div 84 (2 ^ e) (by positivity)).2
    rw [Nat.shiftRight_eq_div_pow]; push_cast at this ⊢; exact this
  have h85 := mul_le_mul_of_nonneg_right h84 hZ0
  have hwZ : 0 ≤ (w : ℝ) * Z := mul_nonneg (Nat.cast_nonneg w) hZ0
  push_cast at hmain
  have hfin : 84 / 2 ^ e * Z ≤ 4 / 2 ^ e * T := by nlinarith
  have h2e : (0 : ℝ) < 2 ^ e := by positivity
  have hfin' : 84 * Z ≤ 4 * T := by
    have := mul_le_mul_of_nonneg_right hfin h2e.le
    have e3 : ∀ s : ℝ, s / 2 ^ e * Z * 2 ^ e = s * Z := fun s => by field_simp
    have e4 : ∀ s : ℝ, s / 2 ^ e * T * 2 ^ e = s * T := fun s => by field_simp
    rwa [e3, e4] at this
  norm_num
  linarith

end VolumeGap.SmallRange

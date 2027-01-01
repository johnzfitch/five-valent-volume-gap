/-
"Two Reflections at Fixed Common Spin", the low levels, part 4: on one diagonal, the outputs on the two diagonals next to it have the same norm up to a small multiple
of the mass near the high end.
-/
import TwoReflections.LowStep

namespace TwoReflections.Low

open Finset Real VolumeGap Mode

variable {S m dn x y z w : ℕ} {lam : ℤ} {M D : ℝ}

/-- The correction of a link in the row. -/
noncomputable def rho (J u : ℝ) : ℝ := (u + J + 1) * (u - J) / (u * (u + 1))

/-- The square of a link without the correction in the row. -/
noncomputable def lsq (A t L : ℝ) : ℝ := (A ^ 2 - L ^ 2) * (4 * ((L ^ 2 - t ^ 2) / (4 * L ^ 2 - 1)))

lemma factor_nonneg {t L : ℝ} (hL : 1 ≤ L) (ht : |t| ≤ L) : 0 ≤ 4 * ((L ^ 2 - t ^ 2) / (4 * L ^ 2 - 1)) := by
  have h1 : t ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith [(abs_le.1 ht).1]) (abs_le.1 ht).2
  have h2 : 0 < 4 * L ^ 2 - 1 := by nlinarith
  have := div_nonneg (sub_nonneg.2 h1) h2.le
  linarith

/-- The products of two links. -/
lemma links_sq {A A' t t' L c J u : ℝ} (hL : 1 ≤ L) (hc : 1 ≤ c) (ht : |t| ≤ L) (ht' : |t'| ≤ c) (hA : L ^ 2 ≤ A ^ 2) (hA' : c ^ 2 ≤ A' ^ 2) (hJ0 : 0 ≤ J) (hu : J < u) :
    (sd A L * om t L J (u + 1)) ^ 2 = lsq A t L * rho J (u + 1) ∧ (sd A L * om t L J u) ^ 2 = lsq A t L * rho J u ∧
      (sd A' c * om t' c J (u + 1)) ^ 2 = lsq A' t' c * rho J (u + 1) ∧ (sd A' c * om t' c J u) ^ 2 = lsq A' t' c * rho J u ∧
      sd A L * om t L J (u + 1) * (sd A' c * om t' c J u) = sd A L * om t L J u * (sd A' c * om t' c J (u + 1)) := by
  have f1 := factor_nonneg hL ht
  have f2 := factor_nonneg hc ht'
  have r : ∀ v, J < v → 0 ≤ rho J v := fun v hv => by
    unfold rho
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have r1 := r u hu
  have r2 := r (u + 1) (by linarith)
  have gen : ∀ {A t L v : ℝ}, L ^ 2 ≤ A ^ 2 → 0 ≤ 4 * ((L ^ 2 - t ^ 2) / (4 * L ^ 2 - 1)) → 0 ≤ rho J v → (sd A L * om t L J v) ^ 2 = lsq A t L * rho J v := fun {A t L v} h1 h2 h3 => by
    unfold sd om lsq rho at *
    rw [mul_pow, sq_sqrt (by linarith), sq_sqrt (mul_nonneg h2 h3)]; ring
  refine ⟨gen hA f1 r2, gen hA f1 r1, gen hA' f2 r2, gen hA' f2 r1, ?_⟩
  have e : ∀ t L v, 0 ≤ 4 * ((L ^ 2 - t ^ 2) / (4 * L ^ 2 - 1)) → om t L J v = √(4 * ((L ^ 2 - t ^ 2) / (4 * L ^ 2 - 1))) * √(rho J v) := fun t L v h => by
    unfold om rho; rw [sqrt_mul h]
  rw [e _ _ _ f1, e _ _ _ f1, e _ _ _ f2, e _ _ _ f2]; ring

/-- The square of a link at the high end is a quadratic function up to `O(1)`. -/
lemma lsq_near {A t L : ℝ} (hD : 1 ≤ D) (hM : 8 ≤ M) (hL : M / 4 ≤ L) (hA : L ≤ A) (hA2 : A ≤ 2 * M) (ht : |t| ≤ D) : |lsq A t L - (A ^ 2 - L ^ 2)| ≤ 128 * D ^ 2 := by
  have hL2 : M ^ 2 / 16 ≤ L ^ 2 := by nlinarith
  have h1 : 0 < 4 * L ^ 2 - 1 := by nlinarith
  have e : lsq A t L - (A ^ 2 - L ^ 2) = (A ^ 2 - L ^ 2) * ((1 - 4 * t ^ 2) / (4 * L ^ 2 - 1)) := by
    have k : 4 * ((L ^ 2 - t ^ 2) / (4 * L ^ 2 - 1)) = 1 + (1 - 4 * t ^ 2) / (4 * L ^ 2 - 1) := by
      rw [one_add_div h1.ne', ← mul_div_assoc]; congr 1; ring
    unfold lsq; rw [k]; ring
  have h2 : 0 ≤ A ^ 2 - L ^ 2 := by nlinarith
  have h3 : A ^ 2 - L ^ 2 ≤ 4 * M ^ 2 := by nlinarith [sq_nonneg L]
  have h4 : |1 - 4 * t ^ 2| ≤ 4 * D ^ 2 := by
    have : t ^ 2 ≤ D ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    exact abs_le.2 ⟨by nlinarith, by nlinarith [sq_nonneg t]⟩
  rw [e, abs_mul, abs_div, abs_of_nonneg h2, abs_of_pos h1, ← mul_div_assoc, div_le_iff₀ h1]
  have h5 := mul_le_mul h3 h4 (abs_nonneg _) (by positivity)
  have h6 : M ^ 2 / 8 ≤ 4 * L ^ 2 - 1 := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 128 * D ^ 2 by positivity)
  linarith

/-- Summation by parts. -/
lemma abel (H s₁ s₀ B : ℕ → ℝ) (K n : ℕ) : ∑ i ∈ range n, H (K + i) * (s₁ (K + i) * B (K + i + 1) - s₀ (K + i) * B (K + i)) =
    ∑ i ∈ range n, B (K + i + 1) * (H (K + i) * s₁ (K + i) - H (K + i + 1) * s₀ (K + i + 1)) - H K * s₀ K * B K + H (K + n) * s₀ (K + n) * B (K + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih, show K + (n + 1) = K + n + 1 by ring]; ring

/-- The difference of the squares of the two links between two rows. -/
noncomputable def Hk (S x y z w n k : ℕ) : ℝ := lsq (((x : ℝ) + y) / 2 + 1) (((x : ℝ) - y) / 2) (pl n k) - lsq (((z : ℝ) + w) / 2 + 1) (((z : ℝ) - w) / 2) (ql S n k)

/-- The bounds of `Hk` at a source of the grid near the high end. -/
lemma Hk_bounds (P : Pat S lam x y z w M D) (hM : 64 * D ≤ M) {n k : ℕ} (hn : n ≤ S) (hk : M / 2 ≤ rk S k) (h1 : pl n k ≤ ((x : ℝ) + y) / 2 + 1)
    (h2 : ql S n k ≤ ((z : ℝ) + w) / 2 + 1) : |Hk S x y z w n k| ≤ 20 * D ^ 2 * M ∧
      |Hk S x y z w n k - ((((x : ℝ) + y) / 2 + 1) ^ 2 - (((z : ℝ) + w) / 2 + 1) ^ 2 - (pl n k ^ 2 - ql S n k ^ 2))| ≤ 256 * D ^ 2 := by
  have hD := P.one
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have sp := P.spin
  have r1 := abs_le.1 P.left
  have r2 := abs_le.1 P.right
  have r3 := abs_le.1 P.lam
  have r4 := P.diff
  have l1 : M / 4 ≤ pl n k := by unfold pl; unfold rk at hk; linarith
  have l2 : M / 4 ≤ ql S n k := by unfold ql; unfold rk at hk; linarith
  have l3 : |pl n k - ql S n k| ≤ D := abs_le.2 ⟨by unfold pl ql; linarith, by unfold pl ql; linarith⟩
  have n1 := lsq_near hD (by linarith) l1 h1 (by linarith) P.pair
  have n2 := lsq_near hD (by linarith) l2 h2 (by linarith) P.pair'
  have key : |Hk S x y z w n k - ((((x : ℝ) + y) / 2 + 1) ^ 2 - (((z : ℝ) + w) / 2 + 1) ^ 2 - (pl n k ^ 2 - ql S n k ^ 2))| ≤ 256 * D ^ 2 := by
    unfold Hk
    generalize lsq (((x : ℝ) + y) / 2 + 1) (((x : ℝ) - y) / 2) (pl n k) = v1 at *
    generalize lsq (((z : ℝ) + w) / 2 + 1) (((z : ℝ) - w) / 2) (ql S n k) = v2 at *
    have a1 := abs_le.1 n1
    have a2 := abs_le.1 n2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, key⟩
  have hPl := P.lam
  generalize Hk S x y z w n k = h at *
  generalize ((x : ℝ) + y) / 2 + 1 = A at *
  generalize ((z : ℝ) + w) / 2 + 1 = A' at *
  generalize pl n k = L at *
  generalize ql S n k = c at *
  have k1 : |A ^ 2 - A' ^ 2| ≤ D * (4 * M) := by
    rw [show A ^ 2 - A' ^ 2 = (A - A') * (A + A') by ring, abs_mul, r4]
    exact mul_le_mul hPl (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)
  have k2 : |L ^ 2 - c ^ 2| ≤ D * (4 * M) := by
    rw [show L ^ 2 - c ^ 2 = (L - c) * (L + c) by ring, abs_mul]
    exact mul_le_mul l3 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)
  have a1 := abs_le.1 k1
  have a2 := abs_le.1 k2
  have a3 := abs_le.1 key
  have a4 : D * (4 * M) ≤ 4 * D ^ 2 * M := by nlinarith [mul_nonneg (show 0 ≤ D - 1 by linarith) (show 0 ≤ D * M by nlinarith)]
  have a5 : 256 * D ^ 2 ≤ 4 * D ^ 2 * M := by nlinarith [mul_nonneg (sq_nonneg D) (show 0 ≤ M - 64 by linarith)]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The weights of the sources in the summation by parts. -/
noncomputable def s₀ (S k : ℕ) : ℝ := (uk S k + 1) / 2 * rho (S / 2) (uk S k)

noncomputable def s₁ (S k : ℕ) : ℝ := (uk S k + 1) / 2 * rho (S / 2) (uk S k + 1)

lemma s_facts (S k : ℕ) : s₁ S k = s₀ S (k + 1) - 1 ∧ 0 ≤ s₀ S k ∧ s₀ S k ≤ uk S k := by
  obtain ⟨u1, -, u0⟩ := uk_facts S k
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have e : uk S (k + 1) = uk S k + 2 := by unfold uk; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold s₀ s₁ rho; rw [e]; generalize uk S k = u at *
    have h1 : u + 1 ≠ 0 := by positivity
    have h2 : u + 1 + 1 ≠ 0 := by positivity
    have h3 : u + 2 ≠ 0 := by positivity
    have h4 : u + 2 + 1 ≠ 0 := by positivity
    rw [show u + 1 + 1 = u + 2 by ring]
    field_simp; ring
  · unfold s₀ rho
    exact mul_nonneg (by linarith) (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))
  · unfold s₀ rho
    generalize uk S k = u at *
    rw [show (u + 1) / 2 * ((u + S / 2 + 1) * (u - S / 2) / (u * (u + 1))) = (u + S / 2 + 1) * (u - S / 2) / (2 * u) by field_simp, div_le_iff₀ (by positivity)]
    nlinarith

/-- A source of the grid is below the two ends. -/
lemma src_le {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {n i : ℕ} (h : amp S F n i ≠ 0) : pl n i ≤ ((x : ℝ) + y) / 2 + 1 ∧ ql S n i ≤ ((z : ℝ) + w) / 2 + 1 := by
  have h1 := mem_gridSite.1 (show srcSite S n i ∈ gridSite S x y z w by by_contra h'; exact h (amp_zero_of F hF h'))
  unfold srcSite at h1; dsimp only at h1
  have h2 : ((n : ℝ) + 1 + 2 * i) ≤ x + y := by exact_mod_cast h1.1.2.2.1
  have h3 : ((S : ℝ) - n + 1 + 2 * i) ≤ z + w := by exact_mod_cast h1.2.1.2.2.1
  exact ⟨by unfold pl; linarith, by unfold ql; linarith⟩

lemma pl_succ (S n i : ℕ) : pl n (i + 1) = pl n i + 1 ∧ ql S n (i + 1) = ql S n i + 1 := ⟨by unfold pl; push_cast; ring, by unfold ql; push_cast; ring⟩

/-- The identity in one row. -/
lemma flux_row (P : Pat S lam x y z w M D) (hM : 64 * D ≤ M) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {n : ℕ} (hn : n ≤ S) {i : ℕ} (hr : M / 2 ≤ rk S i) :
    (rk S i + 1 / 2) * (Tm S x y z w (amp S F) n i ^ 2 - Tp S x y z w (amp S F) n i ^ 2) =
      Hk S x y z w n i * (s₁ S i * amp S F n (i + 1) ^ 2 - s₀ S i * amp S F n i ^ 2) := by
  have hD := P.one
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have sp := P.spin
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  by_cases h0 : amp S F n i = 0 ∧ amp S F n (i + 1) = 0
  · unfold Tm Tp; rw [h0.1, h0.2]; ring
  · have hs : pl n i ≤ ((x : ℝ) + y) / 2 + 1 ∧ ql S n i ≤ ((z : ℝ) + w) / 2 + 1 := by
      by_cases h1 : amp S F n i = 0
      · have h2 := src_le hF fun h => h0 ⟨h1, h⟩
        rw [(pl_succ S n i).1, (pl_succ S n i).2] at h2
        exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
      · exact src_le hF h1
    obtain ⟨u1, u2, u0⟩ := uk_facts S i
    have l1 : D ≤ pl n i := by unfold pl; unfold rk at hr; linarith
    have l2 : D ≤ ql S n i := by unfold ql; unfold rk at hr; linarith
    obtain ⟨q1, q2, q3, q4, q5⟩ := links_sq (A := ((x : ℝ) + y) / 2 + 1) (A' := ((z : ℝ) + w) / 2 + 1) (t := ((x : ℝ) - y) / 2) (t' := ((z : ℝ) - w) / 2) (J := S / 2)
      (u := uk S i) (hD.trans l1) (hD.trans l2) (P.pair.trans l1) (P.pair'.trans l2) (pow_le_pow_left₀ (by linarith) hs.1 2) (pow_le_pow_left₀ (by linarith) hs.2 2)
      (by positivity) (by linarith)
    have e1 : rk S i + 1 / 2 = (uk S i + 1) / 2 := by rw [u2]; ring
    unfold Tm Tp Hk s₀ s₁
    rw [e1]
    unfold lk
    generalize amp S F n i = A at *
    generalize amp S F n (i + 1) = A' at *
    linear_combination ((uk S i + 1) / 2) * (A' ^ 2 * q1 - A ^ 2 * q2 - A' ^ 2 * q3 + A ^ 2 * q4 - 2 * A * A' * q5)

/-- The coefficients after the summation by parts. -/
lemma flux_coeff (P : Pat S lam x y z w M D) (hM : 64 * D ≤ M) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {n : ℕ} (hn : n ≤ S) {i : ℕ} (hr : M / 2 ≤ rk S i) :
    |amp S F n (i + 1) ^ 2 * (Hk S x y z w n i * s₁ S i - Hk S x y z w n (i + 1) * s₀ S (i + 1))| ≤ 2100 * D ^ 2 * M * amp S F n (i + 1) ^ 2 := by
  have hD := P.one
  have hM0 : 0 < M := by linarith
  have sp := P.spin
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have r1 := abs_le.1 P.left
  by_cases h0 : amp S F n (i + 1) = 0
  · rw [h0]; simp
  have h1 := src_le hF h0
  obtain ⟨e1, e2⟩ := pl_succ S n i
  have hr' : M / 2 ≤ rk S (i + 1) := by unfold rk at *; push_cast; linarith
  obtain ⟨b1, b2⟩ := Hk_bounds P hM hn hr (by rw [e1] at h1; linarith [h1.1]) (by rw [e2] at h1; linarith [h1.2])
  obtain ⟨-, b3⟩ := Hk_bounds P hM hn hr' h1.1 h1.2
  obtain ⟨f1, -, -⟩ := s_facts S i
  obtain ⟨-, f2, f3⟩ := s_facts S (i + 1)
  have f4 : uk S (i + 1) ≤ 4 * M := by have h3 := h1.1; unfold pl at h3; unfold uk; linarith
  have hs0 : s₀ S (i + 1) ≤ 4 * M := f3.trans f4
  have l3 : |pl n i - ql S n i| ≤ D := abs_le.2 ⟨by unfold pl ql; linarith, by unfold pl ql; linarith⟩
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [f1]
  rw [e1, e2] at b3
  generalize Hk S x y z w n i = h at *
  generalize Hk S x y z w n (i + 1) = h' at *
  generalize s₀ S (i + 1) = s at *
  generalize pl n i = L at *
  generalize ql S n i = c at *
  have b4 : |h - h'| ≤ 514 * D ^ 2 := by
    have c1 := abs_le.1 b2
    have c2 := abs_le.1 b3
    have c3 := abs_le.1 l3
    have c4 : D ≤ D ^ 2 := by nlinarith
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [show h * (s - 1) - h' * s = (h - h') * s - h by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg f2]
  have h5 := mul_le_mul b4 hs0 f2 (by positivity)
  have h6 : 0 ≤ D ^ 2 * M := by positivity
  linarith

/-- **The flux identity** near the high end. -/
theorem flux (P : Pat S lam x y z w M D) (hM : 64 * D ≤ M) {F : ℤ × ℤ → ℝ} (hF : IsSrc S x y z w F) {n : ℕ} (hn : n ≤ S) {K : ℕ} (hK : M / 2 ≤ rk S K)
    {Z : ℕ} (hZ : amp S F n (K + Z) = 0) :
    ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * Tp S x y z w (amp S F) n (K + i) ^ 2 ≤ ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * Tm S x y z w (amp S F) n (K + i) ^ 2 +
      2100 * D ^ 2 * M * (∑ i ∈ range Z, amp S F n (K + i + 1) ^ 2 + M * amp S F n K ^ 2) := by
  have hD := P.one
  have hM0 : 0 < M := by linarith
  have hrow : ∀ i, M / 2 ≤ rk S (K + i) := fun i => hK.trans (by unfold rk; push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have sum := abel (fun k => Hk S x y z w n k) (s₁ S) (s₀ S) (fun k => amp S F n k ^ 2) K Z
  rw [hZ, zero_pow two_ne_zero, mul_zero, add_zero, ← sum_congr rfl fun i _ => flux_row P hM hF hn (hrow i)] at sum
  have split : ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * (Tm S x y z w (amp S F) n (K + i) ^ 2 - Tp S x y z w (amp S F) n (K + i) ^ 2) =
      ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * Tm S x y z w (amp S F) n (K + i) ^ 2 - ∑ i ∈ range Z, (rk S (K + i) + 1 / 2) * Tp S x y z w (amp S F) n (K + i) ^ 2 := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [split] at sum
  have h1 : |∑ i ∈ range Z, amp S F n (K + i + 1) ^ 2 * (Hk S x y z w n (K + i) * s₁ S (K + i) - Hk S x y z w n (K + i + 1) * s₀ S (K + i + 1))| ≤
      2100 * D ^ 2 * M * ∑ i ∈ range Z, amp S F n (K + i + 1) ^ 2 := by
    rw [mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => flux_coeff P hM hF hn (hrow i))
  have h2 : Hk S x y z w n K * s₀ S K * amp S F n K ^ 2 ≤ 2100 * D ^ 2 * M * (M * amp S F n K ^ 2) := by
    by_cases h0 : amp S F n K = 0
    · rw [h0]; simp
    have h3 := src_le hF h0
    obtain ⟨b1, -⟩ := Hk_bounds P hM hn hK h3.1 h3.2
    obtain ⟨-, f2, f3⟩ := s_facts S K
    have f4 : uk S K ≤ 4 * M := by
      have h4 := h3.1
      have r1 := abs_le.1 P.left
      have sp := P.spin
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      unfold pl at h4; unfold uk; linarith
    have h5 : Hk S x y z w n K * s₀ S K ≤ 20 * D ^ 2 * M * (4 * M) := mul_le_mul ((le_abs_self _).trans b1) (f3.trans f4) f2 (by positivity)
    have h6 : 20 * D ^ 2 * M * (4 * M) ≤ 2100 * D ^ 2 * M * M := by nlinarith [show 0 ≤ D ^ 2 * M * M by positivity]
    have := mul_le_mul_of_nonneg_right (h5.trans h6) (sq_nonneg (amp S F n K))
    linarith
  have h3 := (abs_le.1 h1).1
  linarith

end TwoReflections.Low

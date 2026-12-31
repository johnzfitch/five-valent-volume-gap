/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: the norm of the image under the grid as
a quadratic form on one colour class, and its coefficients.
-/
import VolumeGap.SmallRangeApprox
import VolumeGap.SpinOneGrid
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace VolumeGap.SmallRange

open Finset

/-! ### The Gram form on the lattice -/

/-- The form at the point `p`: the diagonal, and the four links with larger number. -/
noncomputable def gramF (X D v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  (X p ^ 2 + X (p.1 + 2, p.2) ^ 2 + (D p ^ 2 + D (p.1, p.2 + 2) ^ 2)) * v p ^ 2 +
    2 * v p * (X (p.1 + 2, p.2) * X (p.1 + 4, p.2) * v (p.1 + 4, p.2) +
      (X (p.1 + 2, p.2) * D (p.1 + 2, p.2 + 2) + D (p.1, p.2 + 2) * X (p.1 + 2, p.2 + 2)) * v (p.1 + 2, p.2 + 2) +
      D (p.1, p.2 + 2) * D (p.1, p.2 + 4) * v (p.1, p.2 + 4) +
      (X (p.1 + 2, p.2) * D (p.1 + 2, p.2) + D p * X (p.1 + 2, p.2 - 2)) * v (p.1 + 2, p.2 - 2))

lemma term_sum {v : ℤ × ℤ → ℝ} (hv : (Function.support v).Finite) (F : ℤ × ℤ → ℝ) (h : ∀ p, v p = 0 → F p = 0) (a b : ℤ) :
    ∃ s, HasSum F s ∧ HasSum (fun p : ℤ × ℤ => F (p.1 + a, p.2 + b)) s := by
  have h1 : Summable F := summable_of_ne_finset_zero (s := hv.toFinset) fun p hp => h p (by simpa using hp)
  refine ⟨_, h1.hasSum, ?_⟩
  have := (Equiv.addRight ((a, b) : ℤ × ℤ)).hasSum_iff.2 h1.hasSum
  exact this

/-- The square of the norm of the image is the sum of the form. -/
theorem gram_sum {A : Finset (ℤ × ℤ)} {X D v : ℤ × ℤ → ℝ} (hv : ∀ p, p ∉ A → v p = 0)
    (hG : ∀ p, p ∉ A → X (p.1 + 2, p.2) * v (p.1 + 2, p.2) + X p * v (p.1 - 2, p.2) + D (p.1, p.2 + 2) * v (p.1, p.2 + 2) +
      D p * v (p.1, p.2 - 2) = 0) :
    ∑ p ∈ A, (X (p.1 + 2, p.2) * v (p.1 + 2, p.2) + X p * v (p.1 - 2, p.2) + D (p.1, p.2 + 2) * v (p.1, p.2 + 2) +
      D p * v (p.1, p.2 - 2)) ^ 2 = ∑ p ∈ A, gramF X D v p := by
  have hf : (Function.support v).Finite := (Finset.finite_toSet A).subset fun p hp => by
    by_contra h; exact hp (hv p h)
  obtain ⟨s1, a1, b1⟩ := term_sum hf (fun p => X p ^ 2 * v p ^ 2) (fun p h => by simp [h]) 2 0
  obtain ⟨s2, a2, b2⟩ := term_sum hf (fun p => X (p.1 + 2, p.2) ^ 2 * v p ^ 2) (fun p h => by simp [h]) (-2) 0
  obtain ⟨s3, a3, b3⟩ := term_sum hf (fun p => D p ^ 2 * v p ^ 2) (fun p h => by simp [h]) 0 2
  obtain ⟨s4, a4, b4⟩ := term_sum hf (fun p => D (p.1, p.2 + 2) ^ 2 * v p ^ 2) (fun p h => by simp [h]) 0 (-2)
  obtain ⟨s5, a5, b5⟩ := term_sum hf (fun p => 2 * v p * (X (p.1 + 2, p.2) * X (p.1 + 4, p.2) * v (p.1 + 4, p.2)))
    (fun p h => by simp [h]) (-2) 0
  obtain ⟨s6, a6, b6⟩ := term_sum hf (fun p => 2 * v p * (D (p.1, p.2 + 2) * D (p.1, p.2 + 4) * v (p.1, p.2 + 4)))
    (fun p h => by simp [h]) 0 (-2)
  obtain ⟨s7, a7, b7⟩ := term_sum hf (fun p => 2 * v p * (X (p.1 + 2, p.2) * D (p.1 + 2, p.2 + 2) * v (p.1 + 2, p.2 + 2)))
    (fun p h => by simp [h]) (-2) 0
  obtain ⟨s8, a8, b8⟩ := term_sum hf (fun p => 2 * v p * (D (p.1, p.2 + 2) * X (p.1 + 2, p.2 + 2) * v (p.1 + 2, p.2 + 2)))
    (fun p h => by simp [h]) 0 (-2)
  obtain ⟨s9, a9, b9⟩ := term_sum hf (fun p => 2 * v p * (X (p.1 + 2, p.2) * D (p.1 + 2, p.2) * v (p.1 + 2, p.2 - 2)))
    (fun p h => by simp [h]) (-2) 0
  obtain ⟨s0, a0, b0⟩ := term_sum hf (fun p => 2 * v p * (D p * X (p.1 + 2, p.2 - 2) * v (p.1 + 2, p.2 - 2)))
    (fun p h => by simp [h]) 0 2
  have hA := (((((((((a1.add a2).add a3).add a4).add a5).add a6).add a7).add a8).add a9).add a0)
  have hB := (((((((((b1.add b2).add b3).add b4).add b5).add b6).add b7).add b8).add b9).add b0)
  have e1 : HasSum (fun p => gramF X D v p) (∑ p ∈ A, gramF X D v p) :=
    hasSum_sum_of_ne_finset_zero fun p hp => by unfold gramF; rw [hv p hp]; ring
  have e2 : HasSum (fun p : ℤ × ℤ => (X (p.1 + 2, p.2) * v (p.1 + 2, p.2) +
      X p * v (p.1 - 2, p.2) + D (p.1, p.2 + 2) * v (p.1, p.2 + 2) + D p * v (p.1, p.2 - 2)) ^ 2) (∑ p ∈ A,
        (X (p.1 + 2, p.2) * v (p.1 + 2, p.2) + X p * v (p.1 - 2, p.2) + D (p.1, p.2 + 2) * v (p.1, p.2 + 2) +
          D p * v (p.1, p.2 - 2)) ^ 2) :=
    hasSum_sum_of_ne_finset_zero fun p hp => by rw [hG p hp]; ring
  have f1 : HasSum (fun p => gramF X D v p) (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s0) := by
    convert hA using 1
    funext p
    unfold gramF; ring
  have f2 : HasSum (fun p : ℤ × ℤ => (X (p.1 + 2, p.2) * v (p.1 + 2, p.2) +
      X p * v (p.1 - 2, p.2) + D (p.1, p.2 + 2) * v (p.1, p.2 + 2) + D p * v (p.1, p.2 - 2)) ^ 2)
      (s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s0) := by
    convert hB using 1
    funext p
    obtain ⟨x, y⟩ := p
    ring_nf
  rw [e1.unique f1, e2.unique f2]

/-! ### The coefficients -/

lemma pairLinkSq_hR (a b x : ℕ) : pairLinkSq a b (((x : ℤ) : ℝ) / 2) = hR a b x / 16 := by
  unfold pairLinkSq hR
  rcases eq_or_ne ((x : ℝ) ^ 2 - 1) 0 with h | h
  · have h2 : 4 * (((x : ℤ) : ℝ) / 2) ^ 2 - 1 = 0 := by push_cast; linarith
    rw [h, h2]; simp
  · have h2 : 4 * (((x : ℤ) : ℝ) / 2) ^ 2 - 1 = (x : ℝ) ^ 2 - 1 := by push_cast; ring
    rw [h2]; push_cast; field_simp; ring

lemma sqrt_16 (t : ℝ) : √(t / 16) = √t / 4 := by
  rw [Real.sqrt_div' _ (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The factor `f` at an integer. -/
lemma sqrt_fN {S : ℕ} {j : ℤ} : √((j : ℝ) * (S + 1 - j)) = √(fN S j.toNat) := by
  rcases lt_or_ge j 0 with h | h
  · have h1 : (j : ℝ) < 0 := by exact_mod_cast h
    have h3 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
    rw [Int.toNat_of_nonpos h.le, Real.sqrt_eq_zero_of_nonpos (by nlinarith)]
    have : fN S 0 = 0 := Nat.zero_mul _
    rw [this]; simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have e : fN S n = n * (S + 1 - n) := rfl
    rw [Int.toNat_natCast, e]
    rcases le_or_gt n (S + 1) with h1 | h1
    · rw [Nat.cast_mul, Nat.cast_sub h1]; push_cast; rfl
    · rw [Nat.sub_eq_zero_of_le h1.le, mul_zero, Nat.cast_zero, Real.sqrt_zero]
      refine Real.sqrt_eq_zero_of_nonpos ?_
      have h2 : (S : ℝ) + 1 < n := by exact_mod_cast h1
      push_cast
      nlinarith

lemma sqrt_gN {S c : ℕ} : √((c : ℝ) * (c + S + 1)) = √(gN S c) := by
  have e : gN S c = c * (c + (S + 1)) := rfl
  rw [e]; push_cast; ring_nf

/-- An `X`-link at the upper end `x`, `y` with `x - y + S = 2 j`, `x + y - S = 2 c`. -/
lemma gridX_val {S a b x c : ℕ} {y j : ℤ} (h1 : (x : ℤ) - y + S = 2 * j) (h2 : (x : ℤ) + y - S = 2 * c) :
    2 * gridX S a b (x, y) = √(hR a b x) * (√(fN S j.toNat) * √(gN S c)) / 2 := by
  have h1' : (x : ℝ) - y + S = 2 * j := by exact_mod_cast h1
  have h2' : (x : ℝ) + y - S = 2 * c := by exact_mod_cast h2
  have hg : (0 : ℝ) ≤ (c : ℝ) * (c + S + 1) := by positivity
  have e1 : gridF (S / 2) ((((x : ℤ) : ℝ) - y) / 2 - 1 / 2) * gridG (S / 2) ((((x : ℤ) : ℝ) + y) / 2) =
      (j : ℝ) * (S + 1 - j) * ((c : ℝ) * (c + S + 1)) := by
    have e2 : (((x : ℤ) : ℝ) - y) = 2 * j - S := by push_cast; linarith
    have e3 : (((x : ℤ) : ℝ) + y) = 2 * c + S := by push_cast; linarith
    rw [e2, e3]; unfold gridF gridG; ring
  unfold gridX
  dsimp only
  rw [e1, pairLinkSq_hR, sqrt_16, Real.sqrt_mul' _ hg, sqrt_fN, sqrt_gN]; ring

lemma gridD_val {S a b y c : ℕ} {x j : ℤ} (h1 : x - y + S = 2 * j) (h2 : x + (y : ℤ) - S = 2 * c) :
    2 * gridD S a b (x, y) = √(hR a b y) * (√(fN S (j + 1).toNat) * √(gN S c)) / 2 := by
  have h1' : (x : ℝ) - y + S = 2 * j := by exact_mod_cast h1
  have h2' : (x : ℝ) + y - S = 2 * c := by exact_mod_cast h2
  have hg : (0 : ℝ) ≤ (c : ℝ) * (c + S + 1) := by positivity
  have e1 : gridF (S / 2) (((x : ℝ) - ((y : ℤ) : ℝ)) / 2 + 1 / 2) * gridG (S / 2) (((x : ℝ) + ((y : ℤ) : ℝ)) / 2) =
      ((j + 1 : ℤ) : ℝ) * (S + 1 - (j + 1 : ℤ)) * ((c : ℝ) * (c + S + 1)) := by
    have e2 : ((x : ℝ) - ((y : ℤ) : ℝ)) = 2 * j - S := by push_cast; linarith
    have e3 : ((x : ℝ) + ((y : ℤ) : ℝ)) = 2 * c + S := by push_cast; linarith
    rw [e2, e3]; unfold gridF gridG; push_cast; ring
  unfold gridD
  dsimp only
  rw [e1, pairLinkSq_hR, sqrt_16, Real.sqrt_mul' _ hg, sqrt_fN, sqrt_gN]; ring

lemma hR_nonneg {a b x : ℕ} (h1 : x ≤ a + b + 2) (h2 : a ≤ x + b) (h3 : b ≤ x + a) (h0 : 1 ≤ x) : 0 ≤ hR a b x :=
  (hN_spec (g := 0) h1 h2 h3 h0).nonneg

end VolumeGap.SmallRange

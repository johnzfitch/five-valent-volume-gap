/-
"The Other Conserved Quantity" (`conserved.tex`), Lemma "The quartic operator in the middle" (`act_near`): on a function `φ(N) o(d)` the operator `𝒬` is
`(∂_N N² ∂_N + 1/4 + J_x²)` up to a small error.
-/
import ConservedQuantity.MiddleNear

namespace ConservedQuantity.Middle

open VolumeGap Set

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The function `φ(N) o(d)` on the sites. -/
noncomputable def pk (φ : ℝ → ℂ) (o : ℤ → ℂ) (p : ℤ × ℤ) : ℂ := φ (nu p) * o (p.1 - p.2)

theorem nu_nonneg (p : gridSite S a₂ a₃ a₄ a₅) : 0 < nu p := by
  have := (mem_gridSite.1 p.2).2.2.2.2.1
  have h1 : (0 : ℝ) ≤ p.1.1 + p.1.2 := by exact_mod_cast le_trans (Int.natCast_nonneg S) this
  unfold nu; linarith

/-- The algebra of the main terms. -/
theorem main_terms (N d C m n : ℝ) (φ φm φp φ₁ φ₂ : ℂ) :
    ((-2 * N ^ 2 + 1 / 2 - 1 / 2 * d ^ 2 + C + m ^ 2 + n ^ 2 - 1 : ℝ) : ℂ) * φ + ((N ^ 2 - N + beta m n C : ℝ) : ℂ) * φm + (((N + 1) ^ 2 - (N + 1) + beta m n C : ℝ) : ℂ) * φp =
      ((N : ℂ) ^ 2 * φ₂ + 2 * N * φ₁ + φ / 4) + ((C - d ^ 2) / 2 : ℝ) * φ +
        ((N ^ 2 - N : ℝ) * (φm - φ + φ₁ - φ₂ / 2) + (N ^ 2 + N : ℝ) * (φp - φ - φ₁ - φ₂ / 2) + (beta m n C : ℝ) * ((φm - φ) + (φp - φ))) := by
  unfold beta; push_cast; ring

/-- The sum of the five terms, from bounds for the coefficients and Taylor's formula. -/
theorem combine {N C m n d dg l0 l1 X B₀ B₁ B₃ W K : ℝ} {φ φm φp φ₁ φ₂ o T₃ T₄ J₃ J₄ : ℂ} (hN : 1 ≤ N) (hX : 0 ≤ X) (hK : 0 ≤ K)
    (h0 : |dg - (-2 * N ^ 2 + 1 / 2 - 1 / 2 * d ^ 2 + C + m ^ 2 + n ^ 2 - 1)| ≤ K * X) (h1 : |l0 - (N ^ 2 - N + beta m n C)| ≤ K * X)
    (h2 : |l1 - ((N + 1) ^ 2 - (N + 1) + beta m n C)| ≤ K * (16 * X)) (h3 : ‖T₃ - φ * J₃‖ ≤ K * X * (B₀ * W)) (h4 : ‖T₄ - φ * J₄‖ ≤ K * X * (B₀ * W))
    (bo : ‖o‖ ≤ W) (b0 : ‖φ‖ ≤ B₀) (bm : ‖φm‖ ≤ B₀) (bp : ‖φp‖ ≤ B₀) (lm : ‖φm - φ‖ ≤ B₁) (lp : ‖φp - φ‖ ≤ B₁)
    (tm : ‖φm - φ + φ₁ - φ₂ / 2‖ ≤ B₃) (tp : ‖φp - φ - φ₁ - φ₂ / 2‖ ≤ B₃) :
    ‖(dg : ℂ) * (φ * o) + (l0 : ℂ) * (φm * o) + (l1 : ℂ) * (φp * o) + T₃ + T₄ -
      (((N : ℂ) ^ 2 * φ₂ + 2 * N * φ₁ + φ / 4) * o + φ * (((C - d ^ 2) / 2 : ℝ) * o + J₃ + J₄))‖ ≤ (20 * K + 4 + 2 * |beta m n C|) * W * (X * B₀ + B₁ + N ^ 2 * B₃) := by
  have mt := main_terms N d C m n φ φm φp φ₁ φ₂
  have hW : 0 ≤ W := (norm_nonneg _).trans bo
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans b0
  have hB₁ : 0 ≤ B₁ := (norm_nonneg _).trans lm
  have hB₃ : 0 ≤ B₃ := (norm_nonneg _).trans tm
  set β := beta m n C
  set r₁ := φm - φ + φ₁ - φ₂ / 2
  set r₂ := φp - φ - φ₁ - φ₂ / 2
  have fin : (dg : ℂ) * (φ * o) + (l0 : ℂ) * (φm * o) + (l1 : ℂ) * (φp * o) + T₃ + T₄ -
      (((N : ℂ) ^ 2 * φ₂ + 2 * N * φ₁ + φ / 4) * o + φ * (((C - d ^ 2) / 2 : ℝ) * o + J₃ + J₄)) =
      ((dg - (-2 * N ^ 2 + 1 / 2 - 1 / 2 * d ^ 2 + C + m ^ 2 + n ^ 2 - 1) : ℝ) : ℂ) * (φ * o) + ((l0 - (N ^ 2 - N + β) : ℝ) : ℂ) * (φm * o) +
        ((l1 - ((N + 1) ^ 2 - (N + 1) + β) : ℝ) : ℂ) * (φp * o) + (T₃ - φ * J₃) + (T₄ - φ * J₄) +
        ((N ^ 2 - N : ℝ) * r₁ + (N ^ 2 + N : ℝ) * r₂ + (β : ℝ) * ((φm - φ) + (φp - φ))) * o := by
    push_cast at mt ⊢
    linear_combination o * mt
  rw [fin]
  have bd : ∀ (x Y : ℝ) (z : ℂ), |x| ≤ Y → ‖z‖ ≤ B₀ → 0 ≤ Y → ‖(x : ℂ) * (z * o)‖ ≤ Y * (B₀ * W) := fun x Y z h1 h2 h3 => by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
  have b1 := bd _ _ _ h0 b0 (by positivity)
  have b2 := bd _ _ _ h1 bm (by positivity)
  have b3 := bd _ _ _ h2 bp (by positivity)
  have hβ := abs_nonneg β
  have b6 : ‖((N ^ 2 - N : ℝ) * r₁ + (N ^ 2 + N : ℝ) * r₂ + (β : ℝ) * ((φm - φ) + (φp - φ))) * o‖ ≤ (N ^ 2 * B₃ + 2 * N ^ 2 * B₃ + |β| * (B₁ + B₁)) * W := by
    rw [norm_mul]
    have c1 : 0 ≤ N ^ 2 - N := by nlinarith
    gcongr
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c1]; gcongr; linarith
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; gcongr; nlinarith
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr; exact (norm_add_le _ _).trans (add_le_add lm lp)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add b1 b2)) b3)) h3)) h4)) b6).trans ?_)
  have u1 : 0 ≤ W * (X * B₀) := by positivity
  have u2 : 0 ≤ W * B₁ := by positivity
  have u3 : 0 ≤ W * (N ^ 2 * B₃) := by positivity
  nlinarith [mul_nonneg hK u1, mul_nonneg hK u2, mul_nonneg hK u3, mul_nonneg hβ u1, mul_nonneg hβ u2, mul_nonneg hβ u3]

/-- The neighbours of a site in the middle. -/
theorem neighbours {m n h : ℝ} (hp : IsPat m n h a₂ a₃ a₄ a₅) {x y : ℤ} (hxy : (x, y) ∈ gridSite S a₂ a₃ a₄ a₅) (hN : 1 + |m| + |n| + |h| + S + 4 ≤ nu (x, y))
    (hA : 10 * (nu (x, y) + 1) ≤ scA a₂ a₃ a₄ a₅) (hD : |((x - y : ℤ) : ℝ) / 2| ≤ S / 2) :
    (x - 2, y - 2) ∈ gridSite S a₂ a₃ a₄ a₅ ∧ (x + 2, y + 2) ∈ gridSite S a₂ a₃ a₄ a₅ ∧ ((x - 2, y + 2) ∉ gridSite S a₂ a₃ a₄ a₅ → jl S (x - y) = 0) ∧
      ((x + 2, y - 2) ∉ gridSite S a₂ a₃ a₄ a₅ → jl S (x - y + 4) = 0) := by
  have q1 := abs_nonneg m
  have q2 := abs_nonneg n
  have q3 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have q4 := abs_nonneg h
  have hg := mem_gridSite.1 hxy
  simp only at hg
  set A := scA a₂ a₃ a₄ a₅ with hAd
  have hNxy : nu (x, y) = ((x : ℝ) + y + 2) / 4 := rfl
  set N := nu (x, y)
  have hD' := abs_le.1 hD
  have xN : (x : ℝ) = 2 * N - 1 + ((x - y : ℤ) : ℝ) / 2 := by rw [hNxy]; push_cast; ring
  have yN : (y : ℝ) = 2 * N - 1 - ((x - y : ℤ) : ℝ) / 2 := by rw [hNxy]; push_cast; ring
  have a23 : (a₂ : ℝ) + a₃ = 2 * A + 2 * h - 2 := by rw [hAd, ← hp.2.2]; unfold scA; ring
  have a45 : (a₄ : ℝ) + a₅ = 2 * A - 2 * h - 2 := by rw [hAd, ← hp.2.2]; unfold scA; ring
  have m1 : (a₂ : ℝ) - a₃ = 2 * m := by linarith [hp.1]
  have n1 : (a₄ : ℝ) - a₅ = 2 * n := by linarith [hp.2.1]
  have m2 := abs_le.1 (le_refl |m|)
  have n2 := abs_le.1 (le_refl |n|)
  have h2 := abs_le.1 (le_refl |h|)
  have i1 : (a₂ : ℤ) - a₃ ≤ x - 2 := by exact_mod_cast (by linarith : (a₂ : ℝ) - a₃ ≤ x - 2)
  have i2 : (a₃ : ℤ) - a₂ ≤ x - 2 := by exact_mod_cast (by linarith : (a₃ : ℝ) - a₂ ≤ x - 2)
  have i3 : (a₄ : ℤ) - a₅ ≤ y - 2 := by exact_mod_cast (by linarith : (a₄ : ℝ) - a₅ ≤ y - 2)
  have i4 : (a₅ : ℤ) - a₄ ≤ y - 2 := by exact_mod_cast (by linarith : (a₅ : ℝ) - a₄ ≤ y - 2)
  have i5 : x + 2 ≤ (a₂ : ℤ) + a₃ := by exact_mod_cast (by linarith : (x : ℝ) + 2 ≤ a₂ + a₃)
  have i6 : y + 2 ≤ (a₄ : ℤ) + a₅ := by exact_mod_cast (by linarith : (y : ℝ) + 2 ≤ a₄ + a₅)
  have i7 : (S : ℤ) + 4 ≤ x + y := by exact_mod_cast (by linarith : (S : ℝ) + 4 ≤ x + y)
  refine ⟨mem_gridSite.2 (by simp only; omega), mem_gridSite.2 (by simp only; omega), fun hr => jl_zero (by omega) (by
    by_contra h0; exact hr (mem_gridSite.2 (by simp only; omega))) (by omega), fun hr => jl_zero' (by omega) (by
    by_contra h0; exact hr (mem_gridSite.2 (by simp only; omega))) (by omega)⟩

theorem act_near (S : ℕ) (m n h : ℝ) : ∃ K N₀ : ℝ, 0 ≤ K ∧ 1 ≤ N₀ ∧ ∀ a₂ a₃ a₄ a₅ : ℕ, IsPat m n h a₂ a₃ a₄ a₅ → ∀ p : gridSite S a₂ a₃ a₄ a₅, N₀ ≤ nu p →
    2 * (S / 2 + 5) * (nu p + 1) ≤ scA a₂ a₃ a₄ a₅ → ∀ (φ φ₁ φ₂ φ₃ : ℝ → ℂ) (o : ℤ → ℂ) (B₀ B₁ B₃ W : ℝ),
      (∀ x ∈ Icc (nu p - 1) (nu p + 1), HasDerivAt φ (φ₁ x) x ∧ HasDerivAt φ₁ (φ₂ x) x ∧ HasDerivAt φ₂ (φ₃ x) x ∧ ‖φ x‖ ≤ B₀ ∧ ‖φ₁ x‖ ≤ B₁ ∧ ‖φ₃ x‖ ≤ B₃) → (∀ D, ‖o D‖ ≤ W) →
        ‖act S a₂ a₃ a₄ a₅ (pk φ o) p - (((nu p : ℂ) ^ 2 * φ₂ (nu p) + 2 * nu p * φ₁ (nu p) + φ (nu p) / 4) * o (p.1.1 - p.1.2) + φ (nu p) * jx2 S o (p.1.1 - p.1.2))‖ ≤
          K * W * (err (scA a₂ a₃ a₄ a₅) (nu p) * B₀ + B₁ + nu p ^ 2 * B₃) := by
  obtain ⟨K, N₀, hK, hN₀, hl⟩ := links_near S m n h
  set β := beta m n (casR S)
  refine ⟨20 * K + 4 + 2 * |β|, N₀ + |m| + |n| + |h| + S + 4, by positivity, by nlinarith [abs_nonneg m, abs_nonneg n, abs_nonneg h, Nat.cast_nonneg (α := ℝ) S], ?_⟩
  intro a₂ a₃ a₄ a₅ hp p hN hA φ φ₁ φ₂ φ₃ o B₀ B₁ B₃ W hφ ho
  have q1 := abs_nonneg m
  have q2 := abs_nonneg n
  have q3 : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  have q4 := abs_nonneg h
  set A := scA a₂ a₃ a₄ a₅ with hAd
  set N := nu p with hNd
  have hN1 : N₀ ≤ N := by linarith
  have hN2 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hA0 : 0 < A := by rw [hAd]; unfold scA; positivity
  have hE := err_nonneg hA0 hN0
  have hW : 0 ≤ W := (norm_nonneg _).trans (ho 0)
  have mN : N ∈ Icc (N - 1) (N + 1) := ⟨by linarith, by linarith⟩
  have hB₀ : 0 ≤ B₀ := (norm_nonneg _).trans (hφ N mN).2.2.2.1
  have hB₁ : 0 ≤ B₁ := (norm_nonneg _).trans (hφ N mN).2.2.2.2.1
  have hB₃ : 0 ≤ B₃ := (norm_nonneg _).trans (hφ N mN).2.2.2.2.2
  obtain ⟨⟨x, y⟩, hxy⟩ := p
  have hg := mem_gridSite.1 hxy
  simp only at hN hA hφ hg ⊢
  have hNxy : N = ((x : ℝ) + y + 2) / 4 := rfl
  have hD : |((x - y : ℤ) : ℝ) / 2| ≤ S / 2 := by
    have h1 : ((x - y : ℤ) : ℝ) ≤ S := by exact_mod_cast hg.2.2.1
    have h2 : -(S : ℝ) ≤ ((x - y : ℤ) : ℝ) := by exact_mod_cast (by omega : -(S : ℤ) ≤ x - y)
    rw [abs_le]; constructor <;> linarith
  -- the five links
  obtain ⟨s0, o0, d0⟩ := hl a₂ a₃ a₄ a₅ hp (x, y) (by linarith) hN1 (by linarith)
  have np : nu (x + 2, y + 2) = N + 1 := by rw [hNxy]; unfold nu; push_cast; ring
  have no : nu (x + 2, y - 2) = N := by rw [hNxy]; unfold nu; push_cast; ring
  have no' : nu (x - 2, y + 2) = N := by rw [hNxy]; unfold nu; push_cast; ring
  have nm : nu (x - 2, y - 2) = N - 1 := by rw [hNxy]; unfold nu; push_cast; ring
  obtain ⟨s1, -, -⟩ := hl a₂ a₃ a₄ a₅ hp (x + 2, y + 2) (by simpa using hD.trans (by linarith)) (by rw [np]; linarith) (by rw [np]; exact hA)
  obtain ⟨-, o1, -⟩ := hl a₂ a₃ a₄ a₅ hp (x + 2, y - 2) (by
    have e : (((x + 2 - (y - 2) : ℤ) : ℝ)) / 2 = ((x - y : ℤ) : ℝ) / 2 + 2 := by push_cast; ring
    simp only [e]; refine (abs_add_le _ _).trans ?_; rw [abs_two]; linarith) (by rw [no]; exact hN1) (by rw [no]; linarith)
  rw [np] at s1
  rw [no] at o1
  simp only at s0 o0 d0 s1 o1
  rw [show x + 2 - (y - 2) = x - y + 4 by ring] at o1
  replace s1 := s1.trans (mul_le_mul_of_nonneg_left (err_succ hA0 hN2) hK)
  obtain ⟨c1, c2, c3, c4⟩ := neighbours hp hxy (by linarith) (by nlinarith) hD
  have g1 : ext S a₂ a₃ a₄ a₅ (pk φ o) (x - 2, y - 2) = φ (N - 1) * o (x - y) := by
    unfold ext pk
    rw [ite_eq_left c1, nm]; congr 2; ring
  have g2 : ext S a₂ a₃ a₄ a₅ (pk φ o) (x + 2, y + 2) = φ (N + 1) * o (x - y) := by
    unfold ext pk
    rw [ite_eq_left c2, np]; congr 2; ring
  obtain ⟨-, -, -, bN, bN1, bN3⟩ := hφ N mN
  have mm : N - 1 ∈ Icc (N - 1) (N + 1) := ⟨le_rfl, by linarith⟩
  have mp : N + 1 ∈ Icc (N - 1) (N + 1) := ⟨by linarith, le_rfl⟩
  have opp : ∀ (c : ℝ) (j : ℝ) (r : ℤ × ℤ) (D : ℤ), nu r = N → r.1 - r.2 = D → (r ∉ gridSite S a₂ a₃ a₄ a₅ → j = 0) → |c - 1 / 4 * j| ≤ K * err A N →
      ‖(c : ℂ) * ext S a₂ a₃ a₄ a₅ (pk φ o) r - φ N * (1 / 4 * (j * o D))‖ ≤ K * err A N * (B₀ * W) := fun c j r D e1 e2 e3 e4 => by
    by_cases hr : r ∈ gridSite S a₂ a₃ a₄ a₅
    · unfold ext pk
      rw [ite_eq_left hr, e1, e2, show (c : ℂ) * (φ N * o D) - φ N * (1 / 4 * (j * o D)) = ((c - 1 / 4 * j : ℝ) : ℂ) * (φ N * o D) by push_cast; ring, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      have := ho D
      gcongr
    · unfold ext
      rw [ite_eq_right hr, e3 hr]; simp only [mul_zero, Complex.ofReal_zero, zero_mul, sub_zero, norm_zero]; positivity
  have t3 := opp _ _ (x - 2, y + 2) (x - y - 4) no' (by simp only; ring) c3 o0
  have t4 := opp _ _ (x + 2, y - 2) (x - y + 4) no (by simp only; ring) c4 o1
  have ty := taylor3 (fun x hx => (hφ x hx).1) (fun x hx => (hφ x hx).2.1) (fun x hx => (hφ x hx).2.2.1) (fun x hx => (hφ x hx).2.2.2.2.2)
  have ty1 := ty _ mm
  have ty2 := ty _ mp
  have lip : ∀ z ∈ Icc (N - 1) (N + 1), ‖φ z - φ N‖ ≤ B₁ := fun z hz => by
    have := (convex_Icc (N - 1) (N + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun y hy => (hφ y hy).1.hasDerivWithinAt) (fun y hy => (hφ y hy).2.2.2.2.1) mN hz
    refine this.trans (mul_le_of_le_one_right hB₁ ?_)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hz.1, hz.2]
  have e0 : act S a₂ a₃ a₄ a₅ (pk φ o) ⟨(x, y), hxy⟩ = ((8 / A ^ 2 * (diagQ a₂ a₃ a₄ a₅ (x, y) - (casR a₂ + casR a₃) * (casR a₄ + casR a₅) / 4) +
      (casR S + m ^ 2 + n ^ 2 - 1) : ℝ) : ℂ) * (φ N * o (x - y)) + ((8 / A ^ 2 * linkSame S a₂ a₃ a₄ a₅ (x, y) : ℝ) : ℂ) * (φ (N - 1) * o (x - y)) +
      ((8 / A ^ 2 * linkSame S a₂ a₃ a₄ a₅ (x + 2, y + 2) : ℝ) : ℂ) * (φ (N + 1) * o (x - y)) +
      ((8 / A ^ 2 * linkOpp S a₂ a₃ a₄ a₅ (x, y) : ℝ) : ℂ) * ext S a₂ a₃ a₄ a₅ (pk φ o) (x - 2, y + 2) +
      ((8 / A ^ 2 * linkOpp S a₂ a₃ a₄ a₅ (x + 2, y - 2) : ℝ) : ℂ) * ext S a₂ a₃ a₄ a₅ (pk φ o) (x + 2, y - 2) := by
    unfold act
    rw [links_sum, hp.1, hp.2.1, ← hAd]
    simp only [g1, g2]
    rw [show pk φ o (x, y) = φ N * o (x - y) from rfl]
    push_cast; ring
  rw [e0]
  refine combine (d := ((x - y : ℤ) : ℝ) / 2) (C := casR S) (m := m) (n := n) hN2 hE hK d0 s0 s1 t3 t4 (ho _) bN (hφ _ mm).2.2.2.1 (hφ _ mp).2.2.2.1 (lip _ mm) (lip _ mp) ?_ ?_
  · refine le_of_eq_of_le ?_ ty1; congr 1; push_cast; ring
  · refine le_of_eq_of_le ?_ ty2; congr 1; push_cast; ring

end ConservedQuantity.Middle

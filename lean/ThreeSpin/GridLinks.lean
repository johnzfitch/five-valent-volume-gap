/-
Lemma 2.1 of "The Three-Spin Limit of the Five-Valent Volume Operator", the horizontal links: a matrix
on the labels `(2ℓ, 2k)` of a pair of spins with the relations `PairRel` of the component
`(J_B × J_C)³` is, up to phases that depend on `ℓ` only, half the matrix of the links `rayX`
(`exists_pair_phases`).
-/
import ThreeSpin.GridFrame
import VolumeGap.SpinGauge

namespace ThreeSpin

open Matrix Finset VolumeGap

variable {b c : ℕ}

/-- The relations of the matrix `X` of `(J_B × J_C)³` in the frame of the pair. -/
structure PairRel (b c : ℕ) (X : Matrix (pairSite b c) (pairSite b c) ℂ) : Prop where
  herm : X.IsHermitian
  weight : diagonal (fun p : pairSite b c => (p.1.2 : ℂ) / 2) * X =
    X * diagonal (fun p : pairSite b c => (p.1.2 : ℂ) / 2)
  double : diagonal (fun p : pairSite b c => casZ p.1.1) * (diagonal (fun p => casZ p.1.1) * X -
      X * diagonal (fun p => casZ p.1.1)) - (diagonal (fun p => casZ p.1.1) * X -
      X * diagonal (fun p => casZ p.1.1)) * diagonal (fun p => casZ p.1.1) =
    (2 : ℂ) • (diagonal (fun p => casZ p.1.1) * X + X * diagonal (fun p => casZ p.1.1))
  ladder : plusMat b c * X * (plusMat b c)ᴴ - (plusMat b c)ᴴ * X * plusMat b c =
    (4 : ℂ) • (X * diagonal (fun p : pairSite b c => (p.1.2 : ℂ) / 2))
  zero : ∀ p q : pairSite b c, p.1.1 = 0 → q.1.1 = 0 → X p q = 0
  length : X * X + (X * plusMat b c - plusMat b c * X)ᴴ * (X * plusMat b c - plusMat b c * X) =
    diagonal fun p : pairSite b c => cas b * cas c -
      (casZ p.1.1 - cas b - cas c) / 2 * ((casZ p.1.1 - cas b - cas c) / 2) -
      (casZ p.1.1 - cas b - cas c) / 2 - (casZ p.1.1 - cas b - cas c) / 2 * ((p.1.2 : ℂ) / 2)

/-- A matrix on the labels, extended by zero. -/
noncomputable def xe (Y : Matrix (pairSite b c) (pairSite b c) ℂ) (P Q : ℤ × ℤ) : ℂ :=
  if h : P ∈ pairSite b c ∧ Q ∈ pairSite b c then Y ⟨P, h.1⟩ ⟨Q, h.2⟩ else 0

variable {X Y : Matrix (pairSite b c) (pairSite b c) ℂ}

lemma xe_coe (p q : pairSite b c) : xe Y p.1 q.1 = Y p q := by
  rw [xe, dite_eq_left ⟨p.2, q.2⟩]

lemma xe_left {P Q : ℤ × ℤ} (h : P ∉ pairSite b c) : xe Y P Q = 0 := dite_eq_right fun h' => h h'.1
lemma xe_right {P Q : ℤ × ℤ} (h : Q ∉ pairSite b c) : xe Y P Q = 0 := dite_eq_right fun h' => h h'.2

/-- A sum with one term. -/
lemma sum_label {f : pairSite b c → ℂ} {z : ℂ} (Q : ℤ × ℤ) (h1 : ∀ r, r.1 ≠ Q → f r = 0)
    (h2 : ∀ h : Q ∈ pairSite b c, f ⟨Q, h⟩ = z) (h3 : Q ∉ pairSite b c → z = 0) : ∑ r, f r = z := by
  by_cases h : Q ∈ pairSite b c
  · rw [Finset.sum_eq_single ⟨Q, h⟩ (fun r _ hr => h1 r fun h' => hr (Subtype.ext h')) (by simp), h2]
  · rw [h3 h]
    exact sum_eq_zero fun r _ => h1 r fun h' => h (h' ▸ r.2)

lemma xe_plus_mul (p : pairSite b c) (Q : ℤ × ℤ) :
    xe (plusMat b c * Y) p.1 Q = lam p.1 * xe Y (p.1.1, p.1.2 - 2) Q := by
  by_cases hQ : Q ∈ pairSite b c
  · rw [show xe (plusMat b c * Y) p.1 Q = (plusMat b c * Y) p ⟨Q, hQ⟩ from xe_coe p ⟨Q, hQ⟩, mul_apply]
    refine sum_label (p.1.1, p.1.2 - 2) (fun r hr => ?_) (fun h => ?_) fun h => ?_
    · rw [plusMat, ite_eq_right, zero_mul]
      exact fun h => hr (Prod.ext h.1.symm (by dsimp only; omega))
    · rw [plusMat, ite_eq_left ⟨rfl, by dsimp only; omega⟩]
      congr 1
      exact (xe_coe ⟨_, h⟩ ⟨Q, hQ⟩).symm
    · rw [xe_left h, mul_zero]
  · rw [xe_right hQ, xe_right hQ, mul_zero]

lemma xe_plusH_mul (p : pairSite b c) (Q : ℤ × ℤ) :
    xe ((plusMat b c)ᴴ * Y) p.1 Q = lam (p.1.1, p.1.2 + 2) * xe Y (p.1.1, p.1.2 + 2) Q := by
  by_cases hQ : Q ∈ pairSite b c
  · rw [show xe ((plusMat b c)ᴴ * Y) p.1 Q = ((plusMat b c)ᴴ * Y) p ⟨Q, hQ⟩ from xe_coe p ⟨Q, hQ⟩,
      mul_apply]
    refine sum_label (p.1.1, p.1.2 + 2) (fun r hr => ?_) (fun h => ?_) fun h => ?_
    · rw [conjTranspose_apply, plusMat, ite_eq_right, star_zero, zero_mul]
      exact fun h => hr (Prod.ext h.1 h.2)
    · rw [conjTranspose_apply, plusMat, ite_eq_left ⟨rfl, rfl⟩, Complex.star_def, Complex.conj_ofReal]
      congr 1
      exact (xe_coe ⟨_, h⟩ ⟨Q, hQ⟩).symm
    · rw [xe_left h, mul_zero]
  · rw [xe_right hQ, xe_right hQ, mul_zero]

lemma xe_conj (P Q : ℤ × ℤ) : xe Yᴴ P Q = star (xe Y Q P) := by
  unfold xe
  by_cases h : P ∈ pairSite b c ∧ Q ∈ pairSite b c
  · rw [dite_eq_left h, dite_eq_left h.symm, conjTranspose_apply]
  · rw [dite_eq_right h, dite_eq_right fun h' => h h'.symm, star_zero]

lemma xe_mul_plusH (P : ℤ × ℤ) (q : pairSite b c) :
    xe (Y * (plusMat b c)ᴴ) P q.1 = xe Y P (q.1.1, q.1.2 - 2) * lam q.1 := by
  have h := congrArg star (xe_plus_mul (Y := Yᴴ) q P)
  rw [← xe_conj, conjTranspose_mul, conjTranspose_conjTranspose, xe_conj, star_mul, star_star,
    Complex.star_def, Complex.conj_ofReal] at h
  exact h

lemma xe_mul_plus (P : ℤ × ℤ) (q : pairSite b c) :
    xe (Y * plusMat b c) P q.1 = xe Y P (q.1.1, q.1.2 + 2) * lam (q.1.1, q.1.2 + 2) := by
  have h := congrArg star (xe_plusH_mul (Y := Yᴴ) q P)
  rw [← xe_conj, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, xe_conj,
    star_mul, star_star, Complex.star_def, Complex.conj_ofReal] at h
  exact h

/-- The selection rule. -/
lemma PairRel.support (h : PairRel b c X) {P Q : ℤ × ℤ} (hne : xe X P Q ≠ 0) :
    P.2 = Q.2 ∧ (P.1 = Q.1 + 2 ∨ Q.1 = P.1 + 2) := by
  have hP : P ∈ pairSite b c := by by_contra h'; exact hne (xe_left h')
  have hQ : Q ∈ pairSite b c := by by_contra h'; exact hne (xe_right h')
  have hne' : X ⟨P, hP⟩ ⟨Q, hQ⟩ ≠ 0 := by rwa [← xe_coe (Y := X)]
  have h1 := congrFun (congrFun h.weight ⟨P, hP⟩) ⟨Q, hQ⟩
  have h2 := congrFun (congrFun h.double ⟨P, hP⟩) ⟨Q, hQ⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal,
    smul_eq_mul] at h1 h2
  have h3 : P.2 = Q.2 := by
    have : ((P.2 : ℂ) - Q.2) * X ⟨P, hP⟩ ⟨Q, hQ⟩ = 0 := by linear_combination 2 * h1
    exact_mod_cast sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hne')
  have h4 : ((((P.1 : ℂ) - Q.1) ^ 2 - 4) * (((P.1 : ℂ) + Q.1 + 2) ^ 2 - 4)) *
      X ⟨P, hP⟩ ⟨Q, hQ⟩ = 0 := by
    unfold casZ at h2; linear_combination 16 * h2
  have h5 : ((P.1 - Q.1) ^ 2 - 4) * ((P.1 + Q.1 + 2) ^ 2 - 4) = 0 := by
    exact_mod_cast (mul_eq_zero.1 h4).resolve_right hne'
  rw [mem_pairSite] at hP hQ
  rcases mul_eq_zero.1 h5 with h6 | h6
  · have : (P.1 - Q.1 - 2) * (P.1 - Q.1 + 2) = 0 := by linear_combination h6
    rcases mul_eq_zero.1 this with h7 | h7
    · exact ⟨h3, by omega⟩
    · exact ⟨h3, by omega⟩
  · have : (P.1 + Q.1) * (P.1 + Q.1 + 4) = 0 := by linear_combination h6
    rcases mul_eq_zero.1 this with h7 | h7
    · exact absurd (h.zero _ _ (by dsimp only; omega) (by dsimp only; omega)) hne'
    · omega

/-- The recursion along the weights. -/
lemma PairRel.step (h : PairRel b c X) {x k : ℤ} (h1 : (x - 2, k) ∈ pairSite b c)
    (h2 : (x, k) ∈ pairSite b c) :
    lam (x - 2, k) * lam (x, k) * xe X (x - 2, k - 2) (x, k - 2) -
      lam (x - 2, k + 2) * lam (x, k + 2) * xe X (x - 2, k + 2) (x, k + 2) =
      2 * k * xe X (x - 2, k) (x, k) := by
  have h3 := congrFun (congrFun h.ladder ⟨_, h1⟩) ⟨_, h2⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, mul_diagonal, ← xe_coe (Y := X),
    ← xe_coe (Y := _ * _), ← xe_coe (Y := _ * _), Matrix.mul_assoc, xe_plus_mul, xe_mul_plusH, Matrix.mul_assoc, xe_plusH_mul, xe_mul_plus] at h3
  dsimp only at h3
  rw [smul_eq_mul] at h3
  linear_combination h3

/-- The factor `√(ℓ² - k²)`. -/
noncomputable def wt (x k : ℤ) : ℝ := √(((x : ℝ) / 2) ^ 2 - ((k : ℝ) / 2) ^ 2)

lemma wt_step {x k : ℤ} (h1 : k ≤ x - 2) (h2 : -k ≤ x - 2) :
    lam (x - 2, k) * lam (x, k) * wt x (k - 2) - lam (x - 2, k + 2) * lam (x, k + 2) * wt x (k + 2) =
      2 * k * wt x k := by
  have h1' : (k : ℝ) ≤ x - 2 := by exact_mod_cast h1
  have h2' : -(k : ℝ) ≤ x - 2 := by exact_mod_cast h2
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (x + k) / 2 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (x - k) / 2 := ⟨_, rfl⟩
  have hp1 : 0 ≤ p - 1 := by rw [hp]; linarith
  have hm1 : 0 ≤ m - 1 := by rw [hm]; linarith
  have hp0 : 0 ≤ p := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hp2 : 0 ≤ p + 1 := by linarith
  have hm2 : 0 ≤ m + 1 := by linarith
  have e1 : lam (x - 2, k) = √(p - 1) * √m := by
    rw [← Real.sqrt_mul hp1, lam, hp, hm]; congr 1; push_cast; ring
  have e2 : lam (x, k) = √p * √(m + 1) := by
    rw [← Real.sqrt_mul hp0, lam, hp, hm]
  have e3 : wt x (k - 2) = √(p - 1) * √(m + 1) := by
    rw [← Real.sqrt_mul hp1, wt, hp, hm]; congr 1; push_cast; ring
  have e4 : lam (x - 2, k + 2) = √p * √(m - 1) := by
    rw [← Real.sqrt_mul hp0, lam, hp, hm]; congr 1; push_cast; ring
  have e5 : lam (x, k + 2) = √(p + 1) * √m := by
    rw [← Real.sqrt_mul hp2, lam, hp, hm]; congr 1; push_cast; ring
  have e6 : wt x (k + 2) = √(p + 1) * √(m - 1) := by
    rw [← Real.sqrt_mul hp2, wt, hp, hm]; congr 1; push_cast; ring
  have e7 : wt x k = √p * √m := by
    rw [← Real.sqrt_mul hp0, wt, hp, hm]; congr 1; ring
  have e8 : (k : ℝ) = p - m := by rw [hp, hm]; ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  linear_combination √p * √m * (√(m + 1) ^ 2 * Real.sq_sqrt hp1 + (p - 1) * Real.sq_sqrt hm2 -
    √(m - 1) ^ 2 * Real.sq_sqrt hp2 - (p + 1) * Real.sq_sqrt hm1)

/-- The reduced element between `ℓ - 1` and `ℓ`. -/
noncomputable def red (X : Matrix (pairSite b c) (pairSite b c) ℂ) (x : ℤ) : ℂ :=
  xe X (x - 2, x - 2) (x, x - 2) / wt x (x - 2)

lemma wt_top (x : ℤ) : wt x (x - 2) = √((x : ℝ) - 1) := by
  unfold wt; congr 1; push_cast; ring

/-- The dependence on the weight (Wigner and Eckart). -/
lemma PairRel.along (h : PairRel b c X) {x : ℤ} (h1 : (x - 2, x - 2) ∈ pairSite b c)
    (h2 : (x, x - 2) ∈ pairSite b c) (n : ℕ) : ((n : ℤ) ≤ x - 1 →
      xe X (x - 2, x - 2 * n) (x, x - 2 * n) = red X x * wt x (x - 2 * n)) ∧
      (((n + 1 : ℕ) : ℤ) ≤ x - 1 →
      xe X (x - 2, x - 2 * (n + 1 : ℕ)) (x, x - 2 * (n + 1 : ℕ)) =
        red X x * wt x (x - 2 * (n + 1 : ℕ))) := by
  rw [mem_pairSite] at h1 h2
  dsimp only at h1 h2
  induction n with
  | zero =>
    constructor
    · intro _
      rw [xe_left (by rw [mem_pairSite]; dsimp only; omega)]
      simp [wt]
    · intro _
      have : wt x (x - 2) ≠ 0 := by
        rw [wt_top]
        have : (2 : ℝ) ≤ x := by exact_mod_cast (by omega : (2 : ℤ) ≤ x)
        exact (Real.sqrt_pos.2 (by linarith)).ne'
      have : (wt x (x - 2) : ℂ) ≠ 0 := by exact_mod_cast this
      simp only [zero_add, Nat.cast_one, mul_one, red]
      rw [div_mul_cancel₀ _ this]
  | succ n ih =>
    refine ⟨ih.2, fun hn => ?_⟩
    push_cast at hn
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k = x - 2 * (n + 1 : ℕ) := ⟨_, rfl⟩
    have e1 : x - 2 * (n + 1 + 1 : ℕ) = k - 2 := by rw [hk]; push_cast; ring
    have e2 : x - 2 * (n : ℤ) = k + 2 := by rw [hk]; push_cast; ring
    have i1 := ih.1 (by omega)
    have i2 := ih.2 (by push_cast; omega)
    rw [e2] at i1
    rw [← hk] at i2
    rw [e1]
    push_cast at hk
    have s := h.step (x := x) (k := k) (by rw [mem_pairSite]; dsimp only; omega)
      (by rw [mem_pairSite]; dsimp only; omega)
    have w : ((lam (x - 2, k) * lam (x, k) * wt x (k - 2) -
        lam (x - 2, k + 2) * lam (x, k + 2) * wt x (k + 2) : ℝ) : ℂ) = ((2 * k * wt x k : ℝ) : ℂ) :=
      congrArg _ (wt_step (by omega) (by omega))
    push_cast at w
    rw [i1, i2] at s
    have k1 : (k : ℝ) ≤ x - 2 := by exact_mod_cast (by omega : k ≤ x - 2)
    have k2 : -(k : ℝ) + 2 ≤ x - 2 := by exact_mod_cast (by omega : -k + 2 ≤ x - 2)
    have l1 : (lam (x - 2, k) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos ?_ ?_)).ne' <;> push_cast <;> linarith
    have l2 : (lam (x, k) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos ?_ ?_)).ne' <;> dsimp only <;> linarith
    refine mul_left_cancel₀ (mul_ne_zero l1 l2) ?_
    linear_combination s - red X x * w

/-- The modulus of the reduced element. -/
lemma PairRel.modulus (h : PairRel b c X) {x : ℤ} (h1 : (x - 2, x - 2) ∈ pairSite b c)
    (h2 : (x, x - 2) ∈ pairSite b c) : ‖2 * red X x‖ = √(pairLinkSq b c ((x : ℝ) / 2)) := by
  have h1' := mem_pairSite.1 h1
  have h2' := mem_pairSite.1 h2
  dsimp only at h1' h2'
  have hx : (2 : ℝ) ≤ x := by exact_mod_cast (by omega : (2 : ℤ) ≤ x)
  have h3 : (x, x) ∈ pairSite b c := by rw [mem_pairSite]; dsimp only; omega
  obtain ⟨p, hp⟩ : ∃ p : pairSite b c, p.1 = (x - 2, x - 2) := ⟨⟨_, h1⟩, rfl⟩
  set v := xe X (x - 2, x - 2) (x, x - 2) with hv
  have hsymm : ∀ P Q, xe X P Q = star (xe X Q P) := fun P Q => by
    rw [← xe_conj, h.herm.eq]
  have hnv : ∀ z : ℂ, star z * z = (Complex.normSq z : ℂ) := fun z => by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  have e1 : (X * X) p p = (Complex.normSq v : ℂ) := by
    rw [mul_apply]
    refine sum_label (x, x - 2) (fun r hr => ?_) (fun h' => ?_) fun h' => absurd h2 h'
    · have : X p r = 0 := by
        by_contra hne
        rw [← xe_coe (Y := X)] at hne
        have hr' := mem_pairSite.1 r.2
        have h4 := h.support hne
        rw [hp] at h4
        exact hr (Prod.ext (by dsimp only at h4 ⊢; omega) (by dsimp only at h4 ⊢; omega))
      rw [this, zero_mul]
    · rw [← xe_coe (Y := X), ← xe_coe (Y := X), hp]
      dsimp only
      rw [hsymm (x, x - 2), mul_comm]
      exact hnv v
  have hD : ∀ r : pairSite b c, (X * plusMat b c - plusMat b c * X) r p =
      -(lam r.1 * xe X (r.1.1, r.1.2 - 2) (x - 2, x - 2)) := by
    intro r
    rw [Matrix.sub_apply, ← xe_coe (Y := X * _), ← xe_coe (Y := _ * X), xe_mul_plus, xe_plus_mul, hp,
      xe_right (P := r.1) (by rw [mem_pairSite]; dsimp only; omega)]
    ring
  have hl : lam (x, x) * lam (x, x) = x := by
    rw [lam, Real.mul_self_sqrt]
    · dsimp only; ring
    · dsimp only; rw [sub_self]; linarith
  have e2 : ((X * plusMat b c - plusMat b c * X)ᴴ * (X * plusMat b c - plusMat b c * X)) p p =
      ((x * Complex.normSq v : ℝ) : ℂ) := by
    rw [mul_apply]
    refine sum_label (x, x) (fun r hr => ?_) (fun h' => ?_) fun h' => absurd h3 h'
    · rw [hD]
      have : xe X (r.1.1, r.1.2 - 2) (x - 2, x - 2) = 0 := by
        by_contra hne
        have h4 := h.support hne
        have hr' := mem_pairSite.1 r.2
        dsimp only at h4
        exact hr (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
      rw [this, mul_zero, neg_zero, mul_zero]
    · rw [conjTranspose_apply, hD]
      dsimp only
      rw [hsymm (x, x - 2), ← hv, star_neg, star_mul, star_star, Complex.star_def, Complex.conj_ofReal,
        ← hl, Complex.ofReal_mul, ← hnv, Complex.star_def, Complex.ofReal_mul]
      ring
  have hL := congrFun (congrFun h.length p) p
  rw [Matrix.add_apply, e1, e2, diagonal_apply_eq, hp] at hL
  have hR : Complex.normSq v + x * Complex.normSq v = rcas b * rcas c -
      (rcas ((x : ℝ) - 2) - rcas b - rcas c) / 2 * ((rcas ((x : ℝ) - 2) - rcas b - rcas c) / 2) -
      (rcas ((x : ℝ) - 2) - rcas b - rcas c) / 2 -
      (rcas ((x : ℝ) - 2) - rcas b - rcas c) / 2 * (((x : ℝ) - 2) / 2) := by
    apply Complex.ofReal_injective
    unfold casZ cas at hL
    unfold rcas
    push_cast at hL ⊢
    exact hL
  have hr : Complex.normSq (red X x) * (x - 1) = Complex.normSq v := by
    rw [red, ← hv, wt_top, Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by linarith)]
    exact div_mul_cancel₀ _ (by linarith)
  have hf : pairLinkSq b c ((x : ℝ) / 2) = ‖2 * red X x‖ ^ 2 := by
    have q1 : (x : ℝ) - 1 ≠ 0 := by linarith
    have q2 : (x : ℝ) + 1 ≠ 0 := by linarith
    have q3 : 4 * ((x : ℝ) / 2) ^ 2 - 1 = (x - 1) * (x + 1) := by ring
    rw [norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq (red X x), pairLinkSq, q3,
      div_eq_iff (mul_ne_zero q1 q2)]
    rw [← hr] at hR
    unfold rcas at hR
    norm_num
    linear_combination (-4) * hR
  rw [hf, Real.sqrt_sq (norm_nonneg _)]

/-- The phases, along `ℓ`. -/
noncomputable def ga (C : ℤ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | n + 2 => if C (n + 2 : ℕ) = 0 then 1 else ga C n * star (ph (C (n + 2 : ℕ)))

lemma ga_norm (C : ℤ → ℂ) (n : ℕ) : star (ga C n) * ga C n = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ga]
  | one => simp [ga]
  | more n ih _ =>
    rw [ga]
    split_ifs with h
    · simp
    · have : star (ph (C (n + 2 : ℕ))) * ph (C (n + 2 : ℕ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ph h]; simp
      rw [star_mul, star_star]
      linear_combination ga C n * star (ga C n) * this + ih

lemma ga_step (C : ℤ → ℂ) (n : ℕ) :
    star (ga C n) * C (n + 2 : ℕ) * ga C (n + 2) = (‖C (n + 2 : ℕ)‖ : ℂ) := by
  rw [ga]
  split_ifs with h
  · rw [h]; simp
  · rw [← star_ph_mul]
    linear_combination C (n + 2 : ℕ) * star (ph (C (n + 2 : ℕ))) * ga_norm C n

/-- **The horizontal links.** -/
theorem exists_pair_phases (h : PairRel b c X) : ∃ θ : ℤ → ℂ, (∀ x, star (θ x) * θ x = 1) ∧
    ∀ p q : pairSite b c, star (θ p.1.1) * (2 * X p q) * θ q.1.1 =
      ((linkKernel (rayX b c) (fun _ => 0) p.1 q.1 : ℝ) : ℂ) := by
  let θ : ℤ → ℂ := fun x => ga (fun x => 2 * red X x) x.toNat
  have hθ : ∀ x, star (θ x) * θ x = 1 := fun x => ga_norm _ _
  have up : ∀ p q : pairSite b c, q.1.1 = p.1.1 + 2 → q.1.2 = p.1.2 →
      star (θ p.1.1) * (2 * X p q) * θ q.1.1 = ((rayX b c q.1 : ℝ) : ℂ) := by
    intro p q h1 h2
    have hp := mem_pairSite.1 p.2
    have hq := mem_pairSite.1 q.2
    obtain ⟨x, hx⟩ : ∃ x : ℕ, p.1.1 = x := ⟨p.1.1.toNat, by omega⟩
    have hx2 : q.1.1 = (x + 2 : ℕ) := by push_cast; omega
    obtain ⟨n, hn⟩ : ∃ n : ℕ, q.1.2 = q.1.1 - 2 * n := ⟨((q.1.1 - q.1.2) / 2).toNat, by omega⟩
    have m1 : (q.1.1 - 2, q.1.1 - 2) ∈ pairSite b c := by rw [mem_pairSite]; dsimp only; omega
    have m2 : (q.1.1, q.1.1 - 2) ∈ pairSite b c := by rw [mem_pairSite]; dsimp only; omega
    have h3 := (h.along m1 m2 n).1 (by omega)
    have h4 := h.modulus m1 m2
    have h5 := ga_step (fun x => 2 * red X x) x
    have e1 : (q.1.1 - 2, q.1.1 - 2 * (n : ℤ)) = p.1 := Prod.ext (by dsimp only; omega)
      (by dsimp only; omega)
    have e2 : (q.1.1, q.1.1 - 2 * (n : ℤ)) = q.1 := Prod.ext rfl hn.symm
    rw [e1, e2, xe_coe, ← hn] at h3
    rw [← hx2, h4] at h5
    have e3 : θ p.1.1 = ga (fun x => 2 * red X x) x := by
      simp only [θ]; rw [hx]; rfl
    have e4 : θ q.1.1 = ga (fun x => 2 * red X x) (x + 2) := by
      simp only [θ]; rw [hx2]; rfl
    rw [e3, e4, h3, rayX, Complex.ofReal_mul, ← h5, wt]
    ring
  refine ⟨θ, hθ, fun p q => ?_⟩
  unfold linkKernel
  split_ifs with c1 c2 c3 c4
  · exact up p q c1.1 c1.2
  · have := congrArg star (up q p c2.1 c2.2)
    rw [Complex.star_def, Complex.conj_ofReal] at this
    rw [← this, ← h.herm.apply p q]
    simp only [Complex.star_def, map_mul, Complex.conj_conj, map_ofNat]
    ring
  all_goals
    have : X p q = 0 := by
      by_contra hne
      rw [← xe_coe (Y := X)] at hne
      have := h.support hne
      omega
    rw [this]; simp

end ThreeSpin

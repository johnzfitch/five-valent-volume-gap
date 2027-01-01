/-
The leading coefficients at the two corners do not vanish: a polynomial solution of the equation on the diagonal that vanished there would be
divisible by too high a power of `X`, `1 - X` and `1 + X` for its degree.
-/
import ZeroWaves.RationalGamma

namespace ZeroWaves

open Polynomial

/-- The coefficients of a polynomial solution of the equation on the diagonal. -/
def Rec (m dn : ℕ) (ρ : ℚ) (P : ℚ[X]) : Prop :=
  (∀ i : ℕ, (((i : ℚ) - (m + dn / 2 - 1)) ^ 2 - ρ) * P.coeff i = (i + 2) * (i + 2 - dn) * P.coeff (i + 2)) ∧ (1 - (dn : ℚ)) * P.coeff 1 = 0

lemma coeff_theta (P : ℚ[X]) (i : ℕ) : (X * derivative P).coeff i = i * P.coeff i := by
  rcases i with _ | i
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

lemma rec_of_lOp {m dn : ℕ} {ρ : ℚ} {P : ℚ[X]} (h : lOp m dn P = C ρ * X * P) : Rec m dn ρ P := by
  have e : X ^ 2 * (X * derivative (X * derivative P) - C (2 * ((m : ℚ) + dn / 2 - 1)) * (X * derivative P) + C (((m : ℚ) + dn / 2 - 1) ^ 2 - ρ) * P) =
      X * derivative (X * derivative P) - C (dn : ℚ) * (X * derivative P) := by
    have h2 : C (3 - 2 * (m : ℚ) - dn) = (1 : ℚ[X]) - C (2 * ((m : ℚ) + dn / 2 - 1)) := by rw [← C_1, ← C_sub]; congr 1; ring
    rw [lOp, h2, show C ((dn : ℚ) - 1) = C (dn : ℚ) - 1 by rw [C_sub, C_1]] at h
    rw [show C (((m : ℚ) + dn / 2 - 1) ^ 2 - ρ) = C (((m : ℚ) + dn / 2 - 1) ^ 2) - C ρ from C_sub, derivative_mul, derivative_X]
    linear_combination X * h
  have hc : ∀ i : ℕ, (X * derivative (X * derivative P) - C (2 * ((m : ℚ) + dn / 2 - 1)) * (X * derivative P) + C (((m : ℚ) + dn / 2 - 1) ^ 2 - ρ) * P).coeff i =
      (((i : ℚ) - (m + dn / 2 - 1)) ^ 2 - ρ) * P.coeff i := by
    intro i; rw [coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_theta, coeff_theta]; ring
  have hd : ∀ i : ℕ, (X * derivative (X * derivative P) - C (dn : ℚ) * (X * derivative P)).coeff i = i * (i - dn) * P.coeff i := by
    intro i; rw [coeff_sub, coeff_C_mul, coeff_theta, coeff_theta]; ring
  constructor
  · intro i
    have h3 := congrArg (fun q => coeff q (i + 2)) e
    simp only [coeff_X_pow_mul, hc, hd] at h3
    rw [h3]; push_cast; ring
  · have h3 := congrArg (fun q => coeff q 1) e
    simp only [hd] at h3
    rw [coeff_X_pow_mul', ite_eq_right (by norm_num)] at h3
    push_cast at h3; linear_combination -h3

lemma Rec.dvd {m dn : ℕ} {ρ : ℚ} {P : ℚ[X]} (h : Rec m dn ρ P) (h0 : P.coeff 0 = 0) : X ^ dn ∣ P := by
  rw [X_pow_dvd_iff]
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    rcases d with _ | _ | d
    · exact h0
    · refine (mul_eq_zero.mp h.2).resolve_left ?_
      have : ((1 : ℕ) : ℚ) < dn := by exact_mod_cast hd
      push_cast at this; linarith
    · have h1 := h.1 d
      rw [ih d (by omega) (by omega), mul_zero] at h1
      refine (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (by positivity) ?_)
      have : ((d + 2 : ℕ) : ℚ) < dn := by exact_mod_cast hd
      push_cast at this; linarith

lemma Rec.degree {m dn R : ℕ} {P : ℚ[X]} (h : Rec m dn (((R : ℚ) / 2) ^ 2) P) (hP : P ≠ 0) :
    2 * (P.natDegree : ℤ) - (2 * m + dn - 2) = R ∨ 2 * (P.natDegree : ℤ) - (2 * m + dn - 2) = -R := by
  have h1 := h.1 P.natDegree
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < P.natDegree + 2 by omega), mul_zero] at h1
  have h2 := (mul_eq_zero.mp h1).resolve_right (leadingCoeff_ne_zero.mpr hP)
  have h3 : ((2 * (P.natDegree : ℤ) - (2 * m + dn - 2) : ℤ) : ℚ) ^ 2 = ((R : ℤ) : ℚ) ^ 2 := by push_cast; linear_combination 4 * h2
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by exact_mod_cast h3)

lemma freeFreq_le {m dn R : ℕ} (hR : R ∈ freeFreq m dn) : (R : ℤ) ≤ 2 * m + dn - 2 := by
  simp only [freeFreq, Finset.mem_image, Finset.mem_range] at hR
  obtain ⟨j, _, rfl⟩ := hR
  omega

lemma isCoprime_lin {a b : ℚ} (h : a ≠ b) (i j : ℕ) : IsCoprime ((X - C a : ℚ[X]) ^ i) ((X - C b) ^ j) :=
  (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit).pow

/-- No solution is divisible by all three powers. -/
lemma Rec.eq_zero {m dn R : ℕ} (hR : R ∈ freeFreq m dn) {P : ℚ[X]} (h : Rec m dn (((R : ℚ) / 2) ^ 2) P) (h0 : P.coeff 0 = 0)
    (h1 : (X - C 1) ^ m ∣ P) (h2 : (X - C (-1)) ^ m ∣ P) : P = 0 := by
  by_contra hP
  have h3 := h.dvd h0
  rw [show (X : ℚ[X]) = X - C 0 by simp] at h3
  have h4 := (isCoprime_lin (show (1 : ℚ) ≠ -1 by norm_num) m m).mul_dvd h1 h2
  have h5 := (IsCoprime.mul_left (isCoprime_lin (show (1 : ℚ) ≠ 0 by norm_num) m dn)
    (isCoprime_lin (show (-1 : ℚ) ≠ 0 by norm_num) m dn)).mul_dvd h4 h3
  have h6 := natDegree_le_of_dvd h5 hP
  have hn : ∀ (a : ℚ) (k : ℕ), ((X - C a : ℚ[X]) ^ k).Monic := fun a k => (monic_X_sub_C a).pow k
  rw [((hn 1 m).mul (hn (-1) m)).natDegree_mul (hn 0 dn), (hn 1 m).natDegree_mul (hn (-1) m)] at h6
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at h6
  have := freeFreq_le hR
  rcases h.degree hP with h | h <;> omega

lemma Rec.add {m dn : ℕ} {ρ : ℚ} {P Q : ℚ[X]} (h : Rec m dn ρ P) (h' : Rec m dn ρ Q) : Rec m dn ρ (P + Q) :=
  ⟨fun i => by simp only [coeff_add]; linear_combination h.1 i + h'.1 i, by simp only [coeff_add]; linear_combination h.2 + h'.2⟩

lemma Rec.smul {m dn : ℕ} {ρ : ℚ} {P : ℚ[X]} (h : Rec m dn ρ P) (a : ℚ) : Rec m dn ρ (C a * P) :=
  ⟨fun i => by simp only [coeff_C_mul]; linear_combination a * h.1 i, by simp only [coeff_C_mul]; linear_combination a * h.2⟩

lemma coeff_comp_neg (P : ℚ[X]) (i : ℕ) : (P.comp (-X)).coeff i = (-1) ^ i * P.coeff i := by
  rw [show (-X : ℚ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff]; ring

lemma Rec.neg {m dn : ℕ} {ρ : ℚ} {P : ℚ[X]} (h : Rec m dn ρ P) : Rec m dn ρ (P.comp (-X)) :=
  ⟨fun i => by simp only [coeff_comp_neg, pow_add]; linear_combination (-1) ^ i * h.1 i, by simp only [coeff_comp_neg]; linear_combination -h.2⟩

lemma dvd_comp_neg {P : ℚ[X]} {a : ℚ} {m : ℕ} (h : (X - C a) ^ m ∣ P) : (X - C (-a)) ^ m ∣ P.comp (-X) := by
  obtain ⟨Q, rfl⟩ := h
  refine ⟨C ((-1) ^ m) * Q.comp (-X), ?_⟩
  simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, C_neg, C_pow, C_1]
  rw [← mul_assoc, ← mul_pow]; ring_nf

/-- The exponents at `X = -1` are `0` and `m`. -/
lemma dvd_of_root {m dn : ℕ} {ρ : ℚ} {P : ℚ[X]} (h : lOp m dn P = C ρ * X * P) (hP : P ≠ 0) (h1 : P.eval (-1) = 0) : (X - C (-1)) ^ m ∣ P := by
  obtain ⟨g, hg, hg'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP (-1)
  have hk : 0 < rootMultiplicity (-1) P := (rootMultiplicity_pos hP).mpr h1
  obtain ⟨k, hk⟩ : ∃ k, rootMultiplicity (-1) P = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hk).symm⟩
  rw [hk] at hg
  have hgr : g.eval (-1) ≠ 0 := fun h => hg' (dvd_iff_isRoot.mpr h)
  obtain ⟨Y, hY⟩ : ∃ Y : ℚ[X], Y = X - C (-1) := ⟨_, rfl⟩
  rw [← hY] at hg hg' ⊢
  have hYd : derivative Y = 1 := by rw [hY]; simp
  have hY0 : Y ≠ 0 := by rw [hY]; exact X_sub_C_ne_zero _
  have p1 := pow_deriv1 Y (k + 1)
  have p2 := pow_deriv2 Y (k + 1)
  rw [hYd] at p1 p2
  rw [derivative_one] at p2
  push_cast at p1 p2
  have p1' : derivative (Y ^ (k + 1)) = ((k : ℚ[X]) + 1) * Y ^ k := by
    apply mul_left_cancel₀ hY0; rw [p1, pow_succ]; ring
  rw [p1'] at p2
  rw [lOp, hg, derivative_mul, derivative_add, derivative_mul, derivative_mul, p1'] at h
  have key : (X * (X - 1) * ((k : ℚ[X]) * ((k : ℚ[X]) + 1) * g + 2 * ((k : ℚ[X]) + 1) * Y * derivative g + Y ^ 2 * derivative (derivative g)) +
      (C (3 - 2 * (m : ℚ) - dn) * X ^ 2 + C ((dn : ℚ) - 1)) * (((k : ℚ[X]) + 1) * g + Y * derivative g) +
      C (((m : ℚ) + dn / 2 - 1) ^ 2) * X * (Y * g) - C ρ * X * (Y * g)) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero k hY0)
    have hX2 : (X ^ 2 - 1 : ℚ[X]) = Y * (X - 1) := by rw [hY]; simp; ring
    rw [hX2] at h
    linear_combination h - X * (X - 1) * g * p2
  have h2 := congrArg (eval (-1)) key
  have hYe : Y.eval (-1) = 0 := by rw [hY]; simp
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_natCast, hYe, eval_zero, mul_zero, zero_mul, add_zero, sub_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
  have h3 : (2 * ((k : ℚ) + 1) * (k + 1 - m)) * g.eval (-1) = 0 := by linear_combination h2
  have h4 := (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hgr)).resolve_left (by positivity)
  have h5 : k + 1 = m := by
    have : ((k + 1 : ℕ) : ℚ) = m := by push_cast; linarith
    exact_mod_cast this
  exact ⟨g, by rw [← h5]; exact hg⟩

/-! ### The polynomial of one source solution -/

lemma tP_eval_one (m dn : ℕ) {j : ℕ} (hj : j ≠ 0) : (tP m dn j).eval 1 = 0 := by simp [tP, bP_one, hj]

lemma thP_one {m dn R : ℕ} (hn : 1 ≤ dn) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn) : 0 < R ∧ (thP dn R).eval 1 ≠ 0 := by
  simp only [freeFreq, Finset.mem_image, Finset.mem_range] at hR
  obtain ⟨i, him, hR⟩ := hR
  by_cases he : Even dn
  · have := hi he
    have hR0 : 0 < R := by omega
    refine ⟨hR0, ?_⟩
    obtain ⟨r, hr⟩ : ∃ r : ℕ, R = 2 * r := by obtain ⟨n, rfl⟩ := he; exact ⟨R / 2, by omega⟩
    simp only [thP, he, ite_true, Chebyshev.U_eval_one]
    rw [show (R : ℤ) / 2 - 1 = (r : ℤ) - 1 by omega]
    have : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    push_cast; simpa using this
  · obtain ⟨n, hn⟩ := Nat.not_even_iff_odd.mp he
    obtain ⟨r, hr⟩ : ∃ r : ℕ, R = 2 * r + 1 := ⟨R / 2, by omega⟩
    refine ⟨by omega, ?_⟩
    simp only [thP, he, ite_false, eval_add, Chebyshev.U_eval_one]
    rw [show (R : ℤ) / 2 = r by omega]
    have : (2 * (r : ℚ) + 1) ≠ 0 := by positivity
    push_cast; intro h; apply this; linarith

/-- The coefficient of the smallest separation constant does not vanish. -/
lemma coeff_zero_ne {m dn R : ℕ} (hn : 1 ≤ dn) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn) {c : ℕ → ℚ}
    (hc : ∑ j ∈ Finset.range m, C (c j) * tP m dn j = thP dn R) : c 0 ≠ 0 := by
  intro h0
  apply (thP_one hn hi hR).2
  rw [← hc, eval_finsetSum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [h0]
  · rw [eval_mul, tP_eval_one m dn hj.ne', mul_zero]

/-- The polynomial on the diagonal. -/
noncomputable def gS (m dn : ℕ) (c : ℕ → ℚ) : ℚ[X] := ∑ j ∈ Finset.range m, C (c j) * gP m dn j

lemma gS_ode {m dn R : ℕ} (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn) {c : ℕ → ℚ}
    (hc : ∑ j ∈ Finset.range m, C (c j) * tP m dn j = thP dn R) : lOp m dn (gS m dn c) = C (((R : ℚ) / 2) ^ 2) * X * gS m dn c := by
  have hlin : lOp m dn (gS m dn c) = ∑ j ∈ Finset.range m, C (c j) * lOp m dn (gP m dn j) := by
    simp only [gS, lOp, derivative_sum, derivative_C_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h := transfer hi hR hc (gP m dn)
  rw [hlin, mul_right_comm, gS, ← h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  have : lOp m dn (gP m dn j) = X * (C (xc m dn j) * gP m dn (j + 1) + C (yc m dn j) * gP m dn j + C (zc m dn j) * gP m dn (j - 1)) := by
    by_cases he : Even dn
    · obtain ⟨n, hn⟩ := he
      obtain rfl : dn = 2 * n := by omega
      exact gP_tri_int (by have := hi ⟨n, hn⟩; omega) hj
    · exact gP_tri_half he hj
  rw [this]; ring

/-- `P` is `(X - 1)^m` times a polynomial that does not vanish at `1`. -/
lemma gS_one {m dn : ℕ} (hm : 1 ≤ m) {c : ℕ → ℚ} (h0 : c 0 ≠ 0) : ∃ Q : ℚ[X], gS m dn c = (X - C 1) ^ m * Q ∧ Q.eval 1 ≠ 0 := by
  refine ⟨∑ j ∈ Finset.range m, C (c j) * (C (aL m j) * (if Even dn then (X - 1) ^ j * (X + 1) ^ (m + j) * hP (dn / 2 - 1 - j) (cP dn j)
    else (X - 1) ^ j * (X + 1) ^ (m - 1 - j) * hP (dn / 2) (cP dn j))), ?_, ?_⟩
  · rw [gS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [gP, C_1]
    split_ifs
    · rw [show (X ^ 2 - 1 : ℚ[X]) = (X - 1) * (X + 1) by ring, mul_pow, pow_add (X - 1 : ℚ[X])]; ring
    · rw [pow_add]; ring
  · rw [eval_finsetSum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm)]
    · have h1 := aL_ne m 0
      have h2 := cP_one dn 0
      have h3 := cP_natDegree dn 0
      split_ifs with he
      · rw [ite_eq_left he] at h3
        simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, pow_zero, hP_eval h3 one_ne_zero]
        norm_num; exact ⟨h0, h1, h2⟩
      · rw [ite_eq_right he] at h3
        simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, pow_zero, hP_eval h3 one_ne_zero]
        norm_num; exact ⟨h0, h1, h2⟩
    · intro j _ hj
      split_ifs <;> simp [hj]

lemma gS_ne {m dn : ℕ} (hm : 1 ≤ m) {c : ℕ → ℚ} (h0 : c 0 ≠ 0) : gS m dn c ≠ 0 := by
  obtain ⟨Q, h, h1⟩ := gS_one (dn := dn) hm h0
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (by rintro rfl; simp at h1)

/-- The value at `X = 0`. -/
lemma gS_zero {m dn R : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ dn) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn) {c : ℕ → ℚ}
    (hc : ∑ j ∈ Finset.range m, C (c j) * tP m dn j = thP dn R) : (gS m dn c).eval 0 ≠ 0 := by
  intro hz
  have h0 := coeff_zero_ne hn hi hR hc
  have hode := gS_ode hi hR hc
  have hrec := rec_of_lOp hode
  obtain ⟨Q, hQ, _⟩ := gS_one (dn := dn) hm h0
  have h1 : (X - C 1) ^ m ∣ gS m dn c := ⟨Q, hQ⟩
  have hz' : (gS m dn c).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; exact hz
  refine gS_ne (dn := dn) hm h0 (hrec.eq_zero hR hz' h1 ?_)
  by_cases he : Even dn
  · refine Finset.dvd_sum fun j _ => Dvd.dvd.mul_left ?_ _
    rw [gP, ite_eq_left he]
    refine Dvd.dvd.mul_left (Dvd.dvd.mul_right ?_ _) _
    rw [show (X ^ 2 - 1 : ℚ[X]) = (X - C (-1)) * (X - 1) by simp; ring, mul_pow, pow_add]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _
  · -- the even part vanishes, so the polynomial is odd
    have hodd : ∀ k, (gS m dn c).coeff (2 * k) = 0 := by
      intro k
      induction k with
      | zero => exact hz'
      | succ k ih =>
        have h := hrec.1 (2 * k)
        rw [ih, mul_zero] at h
        refine (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (by positivity) ?_)
        intro h3
        have : ((2 * k + 2 : ℕ) : ℚ) = dn := by push_cast at h3 ⊢; linarith
        have : 2 * k + 2 = dn := by exact_mod_cast this
        exact he ⟨k + 1, by omega⟩
    have hneg : (gS m dn c).comp (-X) = -gS m dn c := by
      ext i
      rw [coeff_comp_neg, coeff_neg]
      rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
      · rw [hodd]; simp
      · rw [pow_succ, pow_mul]; norm_num
    have h2 := dvd_comp_neg h1
    rw [hneg, dvd_neg] at h2
    exact h2

/-- The value at `X = -1`, half-odd case. -/
lemma gS_neg_one {m dn R : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ dn) (he : ¬Even dn) (hR : R ∈ freeFreq m dn) {c : ℕ → ℚ}
    (hc : ∑ j ∈ Finset.range m, C (c j) * tP m dn j = thP dn R) : (gS m dn c).eval (-1) ≠ 0 := by
  intro hz
  have hi : Even dn → 2 * m ≤ dn := fun h => absurd h he
  have h0 := coeff_zero_ne hn hi hR hc
  have hne := gS_ne (dn := dn) hm h0
  have hode := gS_ode hi hR hc
  have hrec := rec_of_lOp hode
  obtain ⟨Q, hQ, _⟩ := gS_one (dn := dn) hm h0
  have h1 : (X - C 1) ^ m ∣ gS m dn c := ⟨Q, hQ⟩
  have h2 := dvd_of_root hode hne hz
  have h1' := dvd_comp_neg h1
  have h2' := dvd_comp_neg h2
  rw [neg_neg] at h2'
  -- the odd part vanishes
  have hodd : gS m dn c + C (-1) * (gS m dn c).comp (-X) = 0 := by
    refine (hrec.add (hrec.neg.smul (-1))).eq_zero hR ?_ (dvd_add h1 (Dvd.dvd.mul_left h2' _)) (dvd_add h2 (Dvd.dvd.mul_left h1' _))
    rw [coeff_add, coeff_C_mul, coeff_comp_neg]; ring
  have hD : Even (gS m dn c).natDegree := by
    by_contra h
    have h3 := congrArg (fun p => coeff p (gS m dn c).natDegree) hodd
    simp only [coeff_add, coeff_C_mul, coeff_comp_neg, coeff_zero, (Nat.not_even_iff_odd.mp h).neg_one_pow] at h3
    exact leadingCoeff_ne_zero.mpr hne (by rw [leadingCoeff]; linarith)
  have h4 := natDegree_le_of_dvd ((isCoprime_lin (show (1 : ℚ) ≠ -1 by norm_num) m m).mul_dvd h1 h2) hne
  have hmo : ∀ (a : ℚ) (k : ℕ), ((X - C a : ℚ[X]) ^ k).Monic := fun a k => (monic_X_sub_C a).pow k
  rw [(hmo 1 m).natDegree_mul (hmo (-1) m)] at h4
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at h4
  have h5 := hrec.degree hne
  obtain ⟨n, rfl⟩ := Nat.not_even_iff_odd.mp he
  obtain ⟨D, hD⟩ := hD
  simp only [freeFreq, Finset.mem_image, Finset.mem_range] at hR
  obtain ⟨i, him, hR⟩ := hR
  omega

/-- The coefficient at the corner `(0, 0)`. -/
lemma corner_zero {m dn R : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ dn) (hi : Even dn → 2 * m ≤ dn) (hR : R ∈ freeFreq m dn) {c : ℕ → ℚ}
    (hc : ∑ j ∈ Finset.range m, C (c j) * tP m dn j = thP dn R) :
    ∑ j ∈ Finset.range m, c j * ((-1) ^ j * (aL m j * (cP dn j).coeff (if Even dn then dn / 2 - 1 - j else dn / 2))) ≠ 0 := by
  intro h
  apply gS_zero hm hn hi hR hc
  have : (gS m dn c).eval 0 = (-1) ^ m * ∑ j ∈ Finset.range m, c j * ((-1) ^ j * (aL m j * (cP dn j).coeff (if Even dn then dn / 2 - 1 - j else dn / 2))) := by
    rw [gS, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold gP
    split_ifs <;> simp [hP_eval_zero, pow_add] <;> ring
  rw [this, h, mul_zero]

/-- The coefficient at the corner `(-1, -1)`, half-odd case. -/
lemma corner_neg_one {m dn R : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ dn) (he : ¬Even dn) (hR : R ∈ freeFreq m dn) {c : ℕ → ℚ}
    (hc : ∑ j ∈ Finset.range m, C (c j) * tP m dn j = thP dn R) : c (m - 1) ≠ 0 ∧ (cP dn (m - 1)).eval (-1) ≠ 0 := by
  have h := gS_neg_one hm hn he hR hc
  have h3 := cP_natDegree dn (m - 1)
  rw [ite_eq_right he] at h3
  rw [gS, eval_finsetSum, Finset.sum_eq_single_of_mem (m - 1) (Finset.mem_range.mpr (by omega))] at h
  · simp only [gP, he, ite_false, eval_mul, eval_C, hP_eval h3 (show (-1 : ℚ) ≠ 0 by norm_num)] at h
    rw [show (1 + (-1 : ℚ) ^ 2) / (2 * -1) = -1 by norm_num] at h
    constructor <;> intro h4 <;> simp [h4] at h
  · intro j hj hj'
    have : m - 1 - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
    simp [gP, he, this]

end ZeroWaves

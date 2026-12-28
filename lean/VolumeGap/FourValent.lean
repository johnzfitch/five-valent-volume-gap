/-
"The Volume Gap at Five-Valent Vertices", Section 3 and Theorem 5.4: the sharp four-valent law.

* The certificate (`stark_weighted_cert`, `stark_sum_sq_le`): explicit numbers `a_i + b_i = 1` with
  `a_i b_{i-1} = h_i²` for the links `h_i` of the Stark matrix `H(n, m)`, real `m ≥ 0`. They give
  `‖H x‖ ≥ ‖x‖` for an even number of sites, and the same bound for links stretched by weights.
* Lemma 3.3 (`Sorted4.fourSq_eq`): the four-valent link (4) is a Stark link times `f(k)/16`.
* Lemma 3.5 (`Sorted4.multiplier_F`, `…_F_eq_iff`, `…_logConcave`, `…_unimodal`, `…_C0`, `…_C2`,
  `…_C3`): the properties of the multiplier `f`.
* Theorem 3.1 (`four_valent_law`, `four_valent_law_eq_iff`): `λ² ≥ ¼ j_max(j_max + 1)` for every
  nonzero eigenvalue, with equality exactly at the sorted spins `(½, ½, j, j)`.
* Theorem 5.4 = Theorem 1.3 (`one_product_gap`, `one_product_gap_eq_iff`): one triple product keeps
  the gap `2√3`.

Lemma 3.4 (site scaling) is `jacobi_site_scaling`, `site_scaling`, `site_scaling_qmin` in
`VolumeGap.Basic`. Here its weights are built into the certificate, which also gives the equality
case: the eigenvalue `1` or `2` of the Stark matrix (Lemma 3.2) is not used.

Everything is at the level of the explicit matrices: the four-valent matrix is the zero-diagonal
Jacobi matrix with the links of eq. (4). That this matrix is `J₁·(J₂×J₃)` in the recoupling basis
is cited in the paper and not proved here.
-/
import VolumeGap.Basic

namespace VolumeGap

open Matrix Finset Module.End

/-! ### The Stark matrix and its certificate -/

/-- (5): the squared link `h_L² = (n² - L²)(L² - m²)/(4L² - 1)` of the Stark matrix. -/
noncomputable def starkSq (n m L : ℝ) : ℝ := (n ^ 2 - L ^ 2) * (L ^ 2 - m ^ 2) / (4 * L ^ 2 - 1)

/-- **Definition 3.1.** The Stark matrix `H(m + N, m)`: the zero-diagonal Jacobi matrix on the `N`
labels `L = m, …, m + N - 1`. Site `i` carries the label `m + i`. -/
noncomputable def stark (N : ℕ) (m : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  jacobi N fun i => √(starkSq (m + N) m (m + i))

lemma starkSq_self (n m : ℝ) : starkSq n m m = 0 := by simp [starkSq]

lemma starkSq_pos {N : ℕ} {m : ℝ} (hm : 0 ≤ m) {i : ℕ} (hi : 1 ≤ i) (hiN : i < N) :
    0 < starkSq (m + N) m (m + i) := by
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h2 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hiN
  have e1 : (m + N) ^ 2 - (m + i) ^ 2 = (N - i) * (2 * m + N + i) := by ring
  have e2 : (m + i) ^ 2 - m ^ 2 = i * (2 * m + i) := by ring
  have e3 : 4 * (m + i) ^ 2 - 1 = (2 * m + 2 * i - 1) * (2 * m + 2 * i + 1) := by ring
  rw [starkSq, e1, e2, e3]
  have : 0 < (N : ℝ) - i := by linarith
  have : 0 < 2 * m + 2 * i - 1 := by linarith
  positivity

/-- For two sites the Stark link is `1`. -/
lemma starkSq_two {m : ℝ} (hm : 0 ≤ m) : starkSq (m + 2) m (m + 1) = 1 := by
  have e : (((m + 2) ^ 2 - (m + 1) ^ 2) * ((m + 1) ^ 2 - m ^ 2)) = 4 * (m + 1) ^ 2 - 1 := by ring
  rw [starkSq, e, div_self (by nlinarith)]

/-- For more than two sites the first Stark link exceeds `1`. -/
lemma one_lt_starkSq_one {N : ℕ} (hN : 3 ≤ N) {m : ℝ} (hm : 0 ≤ m) :
    1 < starkSq (m + N) m (m + 1) := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have e : 4 * (m + 1) ^ 2 - 1 = (2 * m + 1) * (2 * m + 3) := by ring
  rw [starkSq, e, lt_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hm (sub_nonneg.mpr h3), mul_nonneg hm hm]

/-- One row of the certificate: if `a + b = 1`, `a > 0 ≥ b`, `p² = a P`, `q² = b Q` and `Q ≤ 0`,
then `P + Q ≤ (p + q)²`. For `b < 0` the difference is `-(b p - a q)²/(a b)`. -/
lemma cert_row {a b p q P Q : ℝ} (hab : a + b = 1) (ha : 0 < a) (hb : b ≤ 0)
    (hP : p ^ 2 = a * P) (hQ : q ^ 2 = b * Q) (hQ0 : Q ≤ 0) : P + Q ≤ (p + q) ^ 2 := by
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · have ha1 : a = 1 := by linarith
    have hq : q = 0 := by
      have : q ^ 2 = 0 := by rw [hQ, hb0, zero_mul]
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    rw [hq, add_zero, hP, ha1, one_mul]
    linarith
  · have key : (-(a * b)) * ((p + q) ^ 2 - P - Q) = (b * p - a * q) ^ 2 := by
      linear_combination (-b) * hP + (-a) * hQ - (b * p ^ 2 + a * q ^ 2) * hab
    have hpos : 0 < -(a * b) := by nlinarith
    by_contra hneg
    nlinarith [sq_nonneg (b * p - a * q)]

/-- The coefficients `a_i` of the certificate for `H(m + N, m)`; `b_i = 1 - a_i`. For odd `i`,
`a_i = (N - i)(N + 2m + i)/(2m + 2i + 1)`, and for even `i`, `a_i = -i(2m + i)/(2m + 2i + 1)`. -/
noncomputable def certA (N : ℕ) (m : ℝ) (i : ℕ) : ℝ :=
  ((if Odd i then (N : ℝ) * (N + 2 * m) else 0) - i * (2 * m + i)) / (2 * m + 2 * i + 1)

lemma certA_zero (N : ℕ) (m : ℝ) : certA N m 0 = 0 := by simp [certA]

/-- `a_{i+1} b_i = h²_{m+i+1}`. -/
lemma certA_mul (N : ℕ) {m : ℝ} (hm : 0 ≤ m) (i : ℕ) :
    certA N m (i + 1) * (1 - certA N m i) = starkSq (m + N) m (m + (i + 1 : ℕ)) := by
  have h1 : (2 * m + 2 * (i : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * m + 2 * ((i : ℝ) + 1) + 1) ≠ 0 := by positivity
  have h3 : 4 * (m + ((i : ℝ) + 1)) ^ 2 - 1
      = (2 * m + 2 * (i : ℝ) + 1) * (2 * m + 2 * ((i : ℝ) + 1) + 1) := by ring
  rcases Nat.even_or_odd i with hi | hi
  · have hi' : ¬ Odd i := Nat.not_odd_iff_even.mpr hi
    have hi1 : Odd (i + 1) := hi.add_one
    simp only [certA, starkSq, hi1, hi', ite_true, ite_false, Nat.cast_add, Nat.cast_one, h3]
    field_simp
    ring
  · have hi1 : ¬ Odd (i + 1) := Nat.not_odd_iff_even.mpr hi.add_one
    simp only [certA, starkSq, hi, hi1, ite_true, ite_false, Nat.cast_add, Nat.cast_one, h3]
    field_simp
    ring

lemma certA_nonpos (N : ℕ) {m : ℝ} (hm : 0 ≤ m) {i : ℕ} (hi : Even i) : certA N m i ≤ 0 := by
  simp only [certA, Nat.not_odd_iff_even.mpr hi, ite_false, zero_sub]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

lemma one_le_certA {N : ℕ} {m : ℝ} (hm : 0 ≤ m) {i : ℕ} (hi : Odd i) (hiN : i < N) :
    1 ≤ certA N m i := by
  have hN : ((i : ℝ) + 1) ≤ N := by exact_mod_cast hiN
  simp only [certA, hi, ite_true]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg hm (sub_nonneg.mpr hN), mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hm]

/-- At the last site of a chain of even length `b = 0`. -/
lemma certA_last {n : ℕ} (hn : Odd n) {m : ℝ} (hm : 0 ≤ m) : certA (n + 1) m n = 1 := by
  simp only [certA, hn, ite_true, Nat.cast_add, Nat.cast_one]
  rw [div_eq_one_iff_eq (by positivity)]
  ring

lemma cert_sum (a Y : ℕ → ℝ) (n : ℕ) :
    a 1 * Y 1 + ∑ i ∈ range n, ((1 - a i) * Y i + a (i + 2) * Y (i + 2))
      = ∑ i ∈ range n, Y i + a n * Y n + a (n + 1) * Y (n + 1) - a 0 * Y 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ← add_assoc, ih]; ring

/-- **The certificate.** Let the links of a chain on the sites `0, …, n` be Stark links of
`H(m + n + 1, m)` times `κ δ_{i-1} δ_i` with all `δ_i ≥ 1`. Then `κ ∑ δ_i z_i² ≤ ‖J z‖²` for every
vector `z`, if the chain has even length or `z` vanishes at the last site. Row `i` contributes
`κ (b_{i-1} δ_{i-1} z_{i-1}² + a_{i+1} δ_{i+1} z_{i+1}²)`, and the sum telescopes. -/
theorem stark_weighted_cert {n : ℕ} {m κ : ℝ} (hm : 0 ≤ m) (hκ : 0 ≤ κ) {c δ z : ℕ → ℝ}
    (hδ : ∀ i ≤ n, 1 ≤ δ i) (hc0 : c 0 = 0)
    (hc : ∀ i < n, c (i + 1) ^ 2
      = starkSq (m + (n + 1 : ℕ)) m (m + (i + 1 : ℕ)) * (κ * (δ i * δ (i + 1))))
    (hzn : Odd n ∨ z n = 0) (hzn1 : z (n + 1) = 0) :
    κ * ∑ i ∈ range (n + 1), δ i * z i ^ 2
      ≤ ∑ i ∈ range (n + 1), (c i * z (i - 1) + c (i + 1) * z (i + 1)) ^ 2 := by
  set a := certA (n + 1) m with ha
  set Y : ℕ → ℝ := fun i => δ i * z i ^ 2 with hY
  have hY0 : ∀ i ≤ n, 0 ≤ Y i := fun i hi => mul_nonneg (by linarith [hδ i hi]) (sq_nonneg _)
  -- row `0`
  have row0 : κ * (a 1 * Y 1) ≤ (c 0 * z (0 - 1) + c (0 + 1) * z (0 + 1)) ^ 2 := by
    rw [hc0, zero_mul, zero_add, zero_add, mul_pow]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [hY, h0 ▸ hzn1]
    · rw [hc 0 h0, ← certA_mul _ hm, certA_zero, sub_zero, mul_one]
      have h1 : 1 ≤ a 1 := one_le_certA hm odd_one (by omega)
      have h2 : 0 ≤ κ * (a 1 * Y 1) := mul_nonneg hκ (mul_nonneg (by linarith) (hY0 1 h0))
      have h3 : certA (n + 1) m (0 + 1) * (κ * (δ 0 * δ (0 + 1))) * z 1 ^ 2
          = δ 0 * (κ * (a 1 * Y 1)) := by simp only [hY, ha]; ring
      rw [h3]
      nlinarith [hδ 0 (Nat.zero_le _)]
  -- the other rows
  have row : ∀ i < n, κ * ((1 - a i) * Y i + a (i + 2) * Y (i + 2))
      ≤ (c (i + 1) * z (i + 1 - 1) + c (i + 1 + 1) * z (i + 1 + 1)) ^ 2 := by
    intro i hi
    rw [Nat.add_sub_cancel]
    have hP : (c (i + 1) * z i) ^ 2 = a (i + 1) * (κ * δ (i + 1) * ((1 - a i) * Y i)) := by
      rw [mul_pow, hc i hi, ← certA_mul _ hm]; simp only [hY, ha]; ring
    have hQ : (c (i + 1 + 1) * z (i + 1 + 1)) ^ 2
        = (1 - a (i + 1)) * (κ * δ (i + 1) * (a (i + 2) * Y (i + 2))) := by
      rcases Nat.lt_or_ge (i + 1) n with h | h
      · rw [mul_pow, hc (i + 1) h, ← certA_mul _ hm]; simp only [hY, ha]; ring
      · have : i + 1 + 1 = n + 1 := by omega
        simp [hY, this, hzn1]
    have hκδ : 0 ≤ κ * δ (i + 1) := mul_nonneg hκ (by linarith [hδ (i + 1) hi])
    have main : κ * δ (i + 1) * ((1 - a i) * Y i + a (i + 2) * Y (i + 2))
        ≤ (c (i + 1) * z i + c (i + 1 + 1) * z (i + 1 + 1)) ^ 2 := by
      rw [mul_add]
      have hY2 : 0 ≤ Y (i + 2) := by
        rcases Nat.lt_or_ge (i + 1) n with h | h
        · exact hY0 _ h
        · have : i + 2 = n + 1 := by omega
          simp [hY, this, hzn1]
      rcases Nat.even_or_odd i with hi2 | hi2
      · -- the row index `i + 1` is odd
        have h1 : 1 ≤ a (i + 1) := one_le_certA hm hi2.add_one (by omega)
        have h2 : a (i + 2) ≤ 0 := certA_nonpos _ hm (by simpa [Nat.even_add_one] using hi2)
        exact cert_row (add_sub_cancel _ _) (by linarith) (by linarith) hP hQ
          (mul_nonpos_of_nonneg_of_nonpos hκδ (mul_nonpos_of_nonpos_of_nonneg h2 hY2))
      · -- the row index `i + 1` is even
        have h1 : a (i + 1) ≤ 0 := certA_nonpos _ hm hi2.add_one
        have h2 : 1 ≤ a i := one_le_certA hm hi2 (by omega)
        rw [add_comm (κ * δ (i + 1) * ((1 - a i) * Y i)), add_comm (c (i + 1) * z i)]
        exact cert_row (sub_add_cancel _ _) (by linarith) h1 hQ hP
          (mul_nonpos_of_nonneg_of_nonpos hκδ
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hY0 i hi.le)))
    rcases le_or_gt 0 ((1 - a i) * Y i + a (i + 2) * Y (i + 2)) with hB | hB
    · refine le_trans ?_ main
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB (hδ (i + 1) hi)) hκ
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hκ hB.le) (sq_nonneg _)
  have hlast : a n * Y n = Y n := by
    rcases hzn with h | h
    · rw [ha, certA_last h hm, one_mul]
    · simp [hY, h]
  calc κ * ∑ i ∈ range (n + 1), δ i * z i ^ 2
      = κ * (a 1 * Y 1) + ∑ i ∈ range n, κ * ((1 - a i) * Y i + a (i + 2) * Y (i + 2)) := by
        rw [← mul_sum, ← mul_add, cert_sum, sum_range_succ, hlast]
        simp [hY, ha, certA_zero, hzn1]
    _ ≤ _ := by
        rw [sum_range_succ' (fun i => (c i * z (i - 1) + c (i + 1) * z (i + 1)) ^ 2), add_comm]
        exact add_le_add (sum_le_sum fun i hi => row i (mem_range.mp hi)) row0

/-! ### From eigenvalues to vectors on the sites -/

/-- The product of a Jacobi matrix whose link `0` vanishes with a vector, in terms of the
extension of the vector by zero. -/
lemma jacobi_mulVec_ext {N : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) {X : ℕ → ℝ}
    (hX : ∀ k, N ≤ k → X k = 0) (i : Fin N) :
    (jacobi N c *ᵥ fun j : Fin N => X j) i = c i * X (i - 1) + c (i + 1) * X (i + 1) := by
  rw [jacobi_mulVec_apply c hX]
  split_ifs with h
  · rw [h, hc0, zero_mul]
  · rfl

/-- A nonzero eigenvalue `μ` of a Jacobi matrix on the sites `0, …, n` has a vector `z` that is
supported on the sites of the parity of `n + 1`, so that it vanishes at the last site, with
`‖J z‖² = μ² ‖z‖²`. -/
lemma exists_class_seq {n : ℕ} {c : ℕ → ℝ} (hc0 : c 0 = 0) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (jacobi (n + 1) c)) μ) (h0 : μ ≠ 0) :
    ∃ z : ℕ → ℝ, z n = 0 ∧ z (n + 1) = 0 ∧ 0 < ∑ i ∈ range (n + 1), z i ^ 2 ∧
      ∑ i ∈ range (n + 1), (c i * z (i - 1) + c (i + 1) * z (i + 1)) ^ 2
        = μ ^ 2 * ∑ i ∈ range (n + 1), z i ^ 2 := by
  let col : Fin (n + 1) → Bool := fun i => decide ((i : ℕ) % 2 = n % 2)
  have hcol : ∀ i j, col i = col j → jacobi (n + 1) c i j = 0 := by
    intro i j h
    have h' : ((i : ℕ) % 2 = n % 2) ↔ ((j : ℕ) % 2 = n % 2) := by simpa [col] using h
    simp only [jacobi]
    split_ifs with h1 h2
    · omega
    · omega
    · rfl
  obtain ⟨x, hx0, hx, hxx⟩ := exists_class_vector hcol hμ h0
  obtain ⟨X, hX, rfl⟩ := exists_extension x
  refine ⟨X, ?_, hX _ le_rfl, ?_, ?_⟩
  · exact hx ⟨n, Nat.lt_succ_self n⟩ (by simp [col])
  · rw [← Fin.sum_univ_eq_sum_range (fun i => X i ^ 2), sum_sq_eq_dotProduct]
    exact dotProduct_self_pos hx0
  · rw [← Fin.sum_univ_eq_sum_range (fun i => (c i * X (i - 1) + c (i + 1) * X (i + 1)) ^ 2),
      ← Fin.sum_univ_eq_sum_range (fun i => X i ^ 2)]
    simp only [← jacobi_mulVec_ext hc0 hX]
    rw [sum_sq_eq_dotProduct, sum_sq_eq_dotProduct,
      ← dotProduct_mulVec_symm (jacobi_isHermitian (n + 1) c), hxx, dotProduct_smul, smul_eq_mul]

/-- **The Stark certificate.** For even `N` and real `m ≥ 0` the Stark matrix `H(m + N, m)`
satisfies `‖x‖ ≤ ‖H x‖` for every vector `x`. So every eigenvalue has modulus at least `1`, the
bound for even `N` in Lemma 3.2. -/
theorem stark_sum_sq_le {N : ℕ} (hN : Even N) {m : ℝ} (hm : 0 ≤ m) (x : Fin N → ℝ) :
    ∑ i, x i ^ 2 ≤ ∑ i, (stark N m *ᵥ x) i ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨X, hX, rfl⟩ := exists_extension x
  have hc0 : √(starkSq (m + (n + 1 : ℕ)) m (m + (0 : ℕ))) = 0 := by
    rw [Nat.cast_zero, add_zero, starkSq_self, Real.sqrt_zero]
  have key := stark_weighted_cert (n := n) (κ := 1) hm zero_le_one
    (c := fun i => √(starkSq (m + (n + 1 : ℕ)) m (m + i))) (δ := fun _ => 1) (z := X)
    (fun _ _ => le_rfl) hc0
    (fun i hi => by
      rw [Real.sq_sqrt (starkSq_pos hm (Nat.succ_pos i) (by omega)).le]; ring)
    (Or.inl (by rcases hN with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩)) (hX _ le_rfl)
  simp only [one_mul] at key
  rw [Fin.sum_univ_eq_sum_range (fun i => X i ^ 2)]
  refine key.trans (le_of_eq ?_)
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => (√(starkSq (m + (n + 1 : ℕ)) m (m + i)) * X (i - 1)
      + √(starkSq (m + (n + 1 : ℕ)) m (m + (i + 1 : ℕ))) * X (i + 1)) ^ 2)]
  exact sum_congr rfl fun i _ => by rw [stark, jacobi_mulVec_ext hc0 hX]

/-! ### The weights of the site scaling -/

/-- The weights of the site scaling (Lemma 3.4, `site_scaling`) normalised by `δ₀ = 1`:
`δ_{i+1} = w_{i+1}/δ_i`, so that `δ_i δ_{i+1} = w_{i+1}`. -/
noncomputable def scaleWeight (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => w (i + 1) / scaleWeight w i

section scale

variable {w : ℕ → ℝ} {L : ℕ}

lemma scaleWeight_pos (hpos : ∀ i, 1 ≤ i → i ≤ L → 0 < w i) : ∀ i ≤ L, 0 < scaleWeight w i
  | 0, _ => one_pos
  | i + 1, h => div_pos (hpos _ (by omega) h) (scaleWeight_pos hpos i (by omega))

lemma scaleWeight_mul (hpos : ∀ i, 1 ≤ i → i ≤ L → 0 < w i) {i : ℕ} (hi : i + 1 ≤ L) :
    scaleWeight w i * scaleWeight w (i + 1) = w (i + 1) := by
  have := scaleWeight_pos hpos i (by omega)
  rw [scaleWeight, mul_div_cancel₀ _ this.ne']

lemma scaleWeight_add_two (hpos : ∀ i, 1 ≤ i → i ≤ L → 0 < w i) {i : ℕ} (hi : i + 2 ≤ L) :
    scaleWeight w (i + 2) = w (i + 2) / w (i + 1) * scaleWeight w i := by
  have h1 := scaleWeight_pos hpos i (by omega)
  have h2 := hpos (i + 1) (by omega) (by omega)
  rw [scaleWeight, scaleWeight]
  field_simp

/-- Pairing each step of the recursion with the next one: for log-concave `w` with `w₁ = 1`,
`δ_i² ≥ w_{i+1}` at the even sites and `δ_i² w₂ ≥ w_{i+1}` at the odd sites. -/
lemma scaleWeight_sq_ge (hpos : ∀ i, 1 ≤ i → i ≤ L → 0 < w i) (h1 : w 1 = 1)
    (hlc : ∀ i, 1 ≤ i → i + 2 ≤ L → w i * w (i + 2) ≤ w (i + 1) ^ 2) (i : ℕ) :
    i + 1 ≤ L → w (i + 1) ≤ scaleWeight w i ^ 2 * (if Even i then 1 else w 2) := by
  induction i using Nat.twoStepInduction with
  | zero => intro _; simp [scaleWeight, h1]
  | one => intro _; simp [scaleWeight, h1]
  | more i ih _ =>
    intro hi
    have h0 := scaleWeight_pos hpos i (by omega)
    have p1 := hpos (i + 1) (by omega) (by omega)
    have ih' := ih (by omega)
    have hl := hlc (i + 1) (by omega) (by omega)
    have hpar : (if Even (i + 2) then (1 : ℝ) else w 2) = if Even i then 1 else w 2 := by
      simp [Nat.even_add]
    rw [scaleWeight_add_two hpos (by omega), hpar]
    set t : ℝ := if Even i then 1 else w 2
    have e : (w (i + 2) / w (i + 1) * scaleWeight w i) ^ 2 * t
        = w (i + 2) ^ 2 * (scaleWeight w i ^ 2 * t) / w (i + 1) ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    calc w (i + 2 + 1) * w (i + 1) ^ 2 = (w (i + 1) * w (i + 1 + 2)) * w (i + 1) := by ring
      _ ≤ w (i + 1 + 1) ^ 2 * w (i + 1) := mul_le_mul_of_nonneg_right hl p1.le
      _ ≤ w (i + 2) ^ 2 * (scaleWeight w i ^ 2 * t) :=
          mul_le_mul_of_nonneg_left ih' (sq_nonneg _)

/-- If `w` is log-concave with `w₁ = 1`, larger than `w₁` beyond the first link and larger than
`w₂` beyond the second, and `w_L² > w_{L-1} w₂`, then all weights beyond the first two exceed
`1`. -/
lemma one_lt_scaleWeight (hpos : ∀ i, 1 ≤ i → i ≤ L → 0 < w i) (h1 : w 1 = 1)
    (hlc : ∀ i, 1 ≤ i → i + 2 ≤ L → w i * w (i + 2) ≤ w (i + 1) ^ 2)
    (hgt1 : ∀ i, 2 ≤ i → i ≤ L → 1 < w i) (hgt2 : ∀ i, 3 ≤ i → i ≤ L → w 2 < w i)
    (hC3 : 3 ≤ L → w (L - 1) * w 2 < w L ^ 2) {i : ℕ} (hi : 2 ≤ i) (hiL : i ≤ L) :
    1 < scaleWeight w i := by
  have hδ := scaleWeight_pos hpos i hiL
  have hw2 : 1 < w 2 := hgt1 2 le_rfl (by omega)
  suffices h : 1 < scaleWeight w i ^ 2 by
    by_contra hle
    exact absurd h (not_lt.mpr (pow_le_one₀ hδ.le (not_lt.mp hle)))
  rcases Nat.lt_or_ge i L with hlt | hge
  · have key := scaleWeight_sq_ge hpos h1 hlc i hlt
    rcases Nat.even_or_odd i with he | ho
    · simp only [he, ↓reduceIte, mul_one] at key
      exact (hgt1 (i + 1) (by omega) hlt).trans_le key
    · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte] at key
      have hi3 : 3 ≤ i := by
        rcases ho with ⟨k, rfl⟩; omega
      have := (hgt2 (i + 1) (by omega) hlt).trans_le key
      nlinarith
  · obtain rfl : i = L := le_antisymm hiL hge
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    have key := scaleWeight_sq_ge hpos h1 hlc j (by omega)
    have h0 := scaleWeight_pos hpos j (by omega)
    have p1 := hpos (j + 1) (by omega) (by omega)
    set t : ℝ := if Even j then 1 else w 2
    have ht : 0 < t ∧ t ≤ w 2 := by
      simp only [t]; split_ifs <;> constructor <;> linarith
    have hend : w (j + 1) * t < w (j + 2) ^ 2 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp only [t, Even.zero, ↓reduceIte, zero_add, h1, mul_one]; nlinarith
      · exact (mul_le_mul_of_nonneg_left ht.2 p1.le).trans_lt (hC3 (by omega))
    rw [scaleWeight_add_two hpos le_rfl]
    have e : (w (j + 2) / w (j + 1) * scaleWeight w j) ^ 2
        = w (j + 2) ^ 2 * scaleWeight w j ^ 2 / w (j + 1) ^ 2 := by
      field_simp
    rw [e, lt_div_iff₀ (by positivity), one_mul]
    have : w (j + 1) * w (j + 1) ≤ w (j + 1) * (scaleWeight w j ^ 2 * t) :=
      mul_le_mul_of_nonneg_left key p1.le
    nlinarith [mul_pos (sq_pos_of_pos h0) ht.1]

end scale

/-! ### The multiplier -/

/-- The multiplier `f(k) = (k² - m_<²)(A² - k²)` of Lemma 3.3, with `A = j₃ + j₄ + 1`. -/
def mult (ml A k : ℝ) : ℝ := (k ^ 2 - ml ^ 2) * (A ^ 2 - k ^ 2)

lemma mult_sub (ml A k k' : ℝ) :
    mult ml A k' - mult ml A k = (k' ^ 2 - k ^ 2) * (A ^ 2 + ml ^ 2 - k ^ 2 - k' ^ 2) := by
  unfold mult; ring

lemma mult_pos {ml A k : ℝ} (h0 : 0 ≤ ml) (h1 : ml < k) (h2 : k < A) : 0 < mult ml A k := by
  have : 0 < k ^ 2 - ml ^ 2 := by nlinarith
  have : 0 < A ^ 2 - k ^ 2 := by nlinarith
  unfold mult; positivity

/-- Log-concavity: `f` is a product of four linear factors that are nonnegative on the range. -/
lemma mult_logConcave {ml A k : ℝ} (h0 : 0 ≤ ml) (h1 : ml + 1 ≤ k) (h2 : k + 1 ≤ A) :
    mult ml A (k - 1) * mult ml A (k + 1) ≤ mult ml A k ^ 2 := by
  have e1 : mult ml A (k - 1) * mult ml A (k + 1)
      = (((k - ml) ^ 2 - 1) * ((k + ml) ^ 2 - 1)) * (((A - k) ^ 2 - 1) * ((A + k) ^ 2 - 1)) := by
    unfold mult; ring
  have e2 : mult ml A k ^ 2 = ((k - ml) ^ 2 * (k + ml) ^ 2) * ((A - k) ^ 2 * (A + k) ^ 2) := by
    unfold mult; ring
  have a1 : 0 ≤ (k - ml) ^ 2 - 1 := by nlinarith
  have a2 : 0 ≤ (k + ml) ^ 2 - 1 := by nlinarith
  have a3 : 0 ≤ (A - k) ^ 2 - 1 := by nlinarith
  have a4 : 0 ≤ (A + k) ^ 2 - 1 := by nlinarith
  rw [e1, e2]
  apply mul_le_mul
  · exact mul_le_mul (by linarith) (by linarith) a2 (by positivity)
  · exact mul_le_mul (by linarith) (by linarith) a4 (by positivity)
  · positivity
  · positivity

/-- Unimodality: `f` is a concave quadratic in `k²`. -/
lemma mult_unimodal (ml A : ℝ) {a b c : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    min (mult ml A a) (mult ml A c) ≤ mult ml A b := by
  rcases le_or_gt (a ^ 2 + b ^ 2) (A ^ 2 + ml ^ 2) with h | h
  · refine (min_le_left _ _).trans ?_
    have := mult_sub ml A a b
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ b ^ 2 - a ^ 2)
      (by linarith : (0 : ℝ) ≤ A ^ 2 + ml ^ 2 - a ^ 2 - b ^ 2)]
  · refine (min_le_right _ _).trans ?_
    have := mult_sub ml A b c
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ c ^ 2 - b ^ 2)
      (by nlinarith : (0 : ℝ) ≤ b ^ 2 + c ^ 2 - (A ^ 2 + ml ^ 2))]

/-- `E = A² + m_<² - K² - (m_> + 2)² > 0` when the chain has at least three sites. Here `K` is
the top label and `A - 1 - K ≥ m_>`. -/
lemma mult_E_pos {ml mg A K : ℝ} (h0 : 0 ≤ ml) (h1 : ml ≤ mg) (hA : mg + K + 1 ≤ A)
    (hK : mg + 2 ≤ K) : (mg + 2) ^ 2 + K ^ 2 < A ^ 2 + ml ^ 2 := by
  have hmg : 0 ≤ mg := h0.trans h1
  nlinarith [mul_nonneg hmg hmg, mul_nonneg hmg (sub_nonneg.mpr hK), sq_nonneg ml,
    mul_nonneg (by linarith : (0 : ℝ) ≤ mg + K + 1) (sub_nonneg.mpr hA)]

/-- Beyond each of the first two links the multiplier is larger: (C0), (C2). -/
lemma mult_lt {ml mg A K k k' : ℝ} (h0 : 0 ≤ ml) (h1 : ml ≤ mg) (hA : mg + K + 1 ≤ A)
    (hk0 : 0 ≤ k) (hk : k ≤ mg + 2) (hkk : k < k') (hk' : k' ≤ K) :
    mult ml A k < mult ml A k' := by
  have hmg : 0 ≤ mg := h0.trans h1
  have h3 : 0 < k' ^ 2 - k ^ 2 := by nlinarith
  have h4 : 0 < A ^ 2 + ml ^ 2 - k ^ 2 - k' ^ 2 := by
    by_cases hK : mg + 2 ≤ K
    · nlinarith [mult_E_pos h0 h1 hA hK]
    · nlinarith
  nlinarith [mul_pos h3 h4, mult_sub ml A k k']

/-- (C3), with strict inequality. With `p = f(K-1) - f(K)` and `q = f(K) - f(m_> + 2) > 0` one
has `q ≥ p`, and `f(K)² - f(K-1) f(m_> + 2) = p q + f(K)(q - p)`. -/
lemma mult_C3 {ml mg A K : ℝ} (h0 : 0 ≤ ml) (h1 : ml ≤ mg) (hA : mg + K + 1 ≤ A)
    (hK : mg + 3 ≤ K) : mult ml A (K - 1) * mult ml A (mg + 2) < mult ml A K ^ 2 := by
  have hmg : 0 ≤ mg := h0.trans h1
  have hfK : 0 < mult ml A K := mult_pos h0 (by linarith) (by linarith)
  have hf2 : 0 < mult ml A (mg + 2) := mult_pos h0 (by linarith) (by linarith)
  have hq : mult ml A (mg + 2) < mult ml A K :=
    mult_lt h0 h1 hA (by linarith) le_rfl (by linarith) le_rfl
  rcases le_or_gt (mult ml A (K - 1)) (mult ml A K) with hp | hp
  · calc mult ml A (K - 1) * mult ml A (mg + 2) ≤ mult ml A K * mult ml A (mg + 2) :=
        mul_le_mul_of_nonneg_right hp hf2.le
      _ < mult ml A K * mult ml A K := mul_lt_mul_of_pos_left hq hfK
      _ = _ := (sq _).symm
  · have hpq : mult ml A (K - 1) - mult ml A K ≤ mult ml A K - mult ml A (mg + 2) := by
      have hE : (2 * K - 2) * (mg + 1) - 1 ≤ A ^ 2 + ml ^ 2 - K ^ 2 - (mg + 2) ^ 2 := by
        nlinarith [mul_nonneg hmg hmg, sq_nonneg ml,
          mul_nonneg (by linarith : (0 : ℝ) ≤ mg + K + 1) (sub_nonneg.mpr hA)]
      have hE' : 2 * K - 3 ≤ A ^ 2 + ml ^ 2 - K ^ 2 - (mg + 2) ^ 2 := by nlinarith
      rw [mult_sub ml A K (K - 1), mult_sub ml A (mg + 2) K]
      nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ K ^ 2 - (mg + 2) ^ 2 + 2 * K - 1)
        (sub_nonneg.mpr hE')]
    nlinarith [mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq), mul_nonneg hfK.le (sub_nonneg.mpr hpq)]

/-! ### The four-valent matrix -/

/-- `Δ(a,b;k)` of (4). -/
def heron (a b k : ℝ) : ℝ := ((a + b + 1) ^ 2 - k ^ 2) * (k ^ 2 - (a - b) ^ 2)

/-- (4): the squared link `a_k²` of the four-valent matrix. -/
noncomputable def fourSq (j₁ j₂ j₃ j₄ k : ℝ) : ℝ :=
  heron j₁ j₂ k * heron j₃ j₄ k / (16 * (4 * k ^ 2 - 1))

/-- The doubled spins `a_i = 2 j_i` of a sorted four-valent vertex: `½ ≤ j₁ ≤ j₂ ≤ j₃ ≤ j₄`, the
sum of the spins is an integer, and `dim Inv(j₁ ⊗ j₂ ⊗ j₃ ⊗ j₄) ≥ 2`. -/
structure Sorted4 where
  /-- The doubled spin `2j₁`. -/
  a₁ : ℕ
  /-- The doubled spin `2j₂`. -/
  a₂ : ℕ
  /-- The doubled spin `2j₃`. -/
  a₃ : ℕ
  /-- The doubled spin `2j₄`. -/
  a₄ : ℕ
  pos : 1 ≤ a₁
  h₁₂ : a₁ ≤ a₂
  h₂₃ : a₂ ≤ a₃
  h₃₄ : a₃ ≤ a₄
  even : Even (a₁ + a₂ + a₃ + a₄)
  dim : 2 ≤ (a₁ + a₂ - max (a₂ - a₁) (a₄ - a₃)) / 2 + 1

namespace Sorted4

variable (s : Sorted4)

/-- The dimension of the invariant space: the number of pair spins `k` with
`max(|j₁-j₂|, |j₃-j₄|) ≤ k ≤ j₁ + j₂` in steps of one. -/
def dim4 : ℕ := (s.a₁ + s.a₂ - max (s.a₂ - s.a₁) (s.a₄ - s.a₃)) / 2 + 1

/-- The spin `j₁`. -/
noncomputable def j₁ : ℝ := s.a₁ / 2

/-- The spin `j₂`. -/
noncomputable def j₂ : ℝ := s.a₂ / 2

/-- The spin `j₃`. -/
noncomputable def j₃ : ℝ := s.a₃ / 2

/-- The spin `j₄ = j_max`. -/
noncomputable def j₄ : ℝ := s.a₄ / 2

/-- `m_> = max(|j₁-j₂|, |j₃-j₄|)`, the lowest pair spin. -/
noncomputable def mg : ℝ := (max (s.a₂ - s.a₁) (s.a₄ - s.a₃) : ℕ) / 2

/-- `m_< = min(|j₁-j₂|, |j₃-j₄|)`. -/
noncomputable def ml : ℝ := (min (s.a₂ - s.a₁) (s.a₄ - s.a₃) : ℕ) / 2

/-- The multiplier along the chain, `f_i = f(m_> + i)`. -/
noncomputable def f (i : ℕ) : ℝ := mult s.ml (s.j₃ + s.j₄ + 1) (s.mg + i)

/-- The links of the four-valent chain: link `i` joins the pair spins `m_> + i - 1` and
`m_> + i` and equals `a_k` of (4) at `k = m_> + i`. -/
noncomputable def link (i : ℕ) : ℝ := √(fourSq s.j₁ s.j₂ s.j₃ s.j₄ (s.mg + i))

lemma two_le_dim4 : 2 ≤ s.dim4 := s.dim

lemma half_le_j₁ : 1 / 2 ≤ s.j₁ := by
  have : (1 : ℝ) ≤ s.a₁ := by exact_mod_cast s.pos
  rw [j₁]; linarith

lemma j₁_le_j₂ : s.j₁ ≤ s.j₂ := by
  have : (s.a₁ : ℝ) ≤ s.a₂ := by exact_mod_cast s.h₁₂
  rw [j₁, j₂]; linarith

lemma j₂_le_j₃ : s.j₂ ≤ s.j₃ := by
  have : (s.a₂ : ℝ) ≤ s.a₃ := by exact_mod_cast s.h₂₃
  rw [j₂, j₃]; linarith

lemma j₃_le_j₄ : s.j₃ ≤ s.j₄ := by
  have : (s.a₃ : ℝ) ≤ s.a₄ := by exact_mod_cast s.h₃₄
  rw [j₃, j₄]; linarith

/-- The two differences `|j₁-j₂|` and `|j₃-j₄|` in the order `m_>`, `m_<`. If they are not equal,
they differ by at least one. -/
lemma mg_ml_cases :
    (s.mg = s.j₄ - s.j₃ ∧ s.ml = s.j₂ - s.j₁ ∧ s.j₂ - s.j₁ ≤ s.j₄ - s.j₃) ∨
    (s.mg = s.j₂ - s.j₁ ∧ s.ml = s.j₄ - s.j₃ ∧ s.j₄ - s.j₃ + 1 ≤ s.j₂ - s.j₁) := by
  have h12 := s.h₁₂
  have h34 := s.h₃₄
  have hev := s.even
  rcases le_or_gt (s.a₂ - s.a₁) (s.a₄ - s.a₃) with h | h
  · left
    have hc : ((s.a₂ : ℝ) - s.a₁) ≤ (s.a₄ : ℝ) - s.a₃ := by
      rw [← Nat.cast_sub h12, ← Nat.cast_sub h34]; exact_mod_cast h
    simp only [mg, ml, max_eq_right h, min_eq_left h, Nat.cast_sub h12, Nat.cast_sub h34,
      j₁, j₂, j₃, j₄]
    exact ⟨by ring, by ring, by linarith⟩
  · right
    have h2 : s.a₄ - s.a₃ + 2 ≤ s.a₂ - s.a₁ := by
      rcases hev with ⟨t, ht⟩; omega
    have hc : ((s.a₄ : ℝ) - s.a₃) + 2 ≤ (s.a₂ : ℝ) - s.a₁ := by
      rw [← Nat.cast_sub h12, ← Nat.cast_sub h34]; exact_mod_cast h2
    simp only [mg, ml, max_eq_left h.le, min_eq_right h.le, Nat.cast_sub h12, Nat.cast_sub h34,
      j₁, j₂, j₃, j₄]
    exact ⟨by ring, by ring, by linarith⟩

/-- The sites `0, …, dim - 1` carry the pair spins `m_>, m_> + 1, …, j₁ + j₂`. -/
lemma mg_add_dim4 : s.mg + s.dim4 = s.j₁ + s.j₂ + 1 := by
  have hd := s.dim
  have hev := s.even
  have h12 := s.h₁₂
  have h34 := s.h₃₄
  set M := max (s.a₂ - s.a₁) (s.a₄ - s.a₃) with hM
  have hM1 : M + 2 ≤ s.a₁ + s.a₂ := by omega
  have h2 : 2 * ((s.a₁ + s.a₂ - M) / 2) = s.a₁ + s.a₂ - M := by
    apply Nat.mul_div_cancel'
    rcases hev with ⟨t, ht⟩
    rcases max_cases (s.a₂ - s.a₁) (s.a₄ - s.a₃) with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have h3 : (2 : ℝ) * ((s.a₁ + s.a₂ - M) / 2 : ℕ) = (s.a₁ : ℝ) + s.a₂ - M := by
    have : ((2 * ((s.a₁ + s.a₂ - M) / 2) : ℕ) : ℝ) = ((s.a₁ + s.a₂ - M : ℕ) : ℝ) := by rw [h2]
    rw [Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  simp only [mg, dim4, j₁, j₂, ← hM, Nat.cast_add, Nat.cast_one]
  linarith

lemma ml_nonneg : 0 ≤ s.ml := by rw [ml]; positivity

lemma mg_nonneg : 0 ≤ s.mg := by rw [mg]; positivity

lemma ml_le_mg : s.ml ≤ s.mg := by
  rcases s.mg_ml_cases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2] <;> linarith

/-- `j₃ + j₄ - (j₁ + j₂) ≥ m_>`. -/
lemma mg_add_le : s.mg + (s.j₁ + s.j₂) + 1 ≤ s.j₃ + s.j₄ + 1 := by
  have := s.j₁_le_j₂
  have := s.j₂_le_j₃
  have := s.j₃_le_j₄
  rcases s.mg_ml_cases with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> rw [h1] <;> linarith

lemma mg_add_le_top {i : ℕ} (hi : i < s.dim4) : s.mg + i ≤ s.j₁ + s.j₂ := by
  have h1 : (i : ℝ) + 1 ≤ s.dim4 := by exact_mod_cast hi
  linarith [s.mg_add_dim4]

lemma f_pos {i : ℕ} (hi : 1 ≤ i) (hiN : i < s.dim4) : 0 < s.f i := by
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  exact mult_pos s.ml_nonneg (by linarith [s.ml_le_mg])
    (by linarith [s.mg_add_le_top hiN, s.mg_add_le, s.mg_nonneg])

/-- **Lemma 3.3 (Factorisation).** The squared link (4) is the squared link of the Stark matrix
`H(n, m_>)`, `n = j₁ + j₂ + 1`, times `w_k² = f(k)/16`. By `mg_add_dim4` this Stark matrix lives
on exactly the range of the chain. -/
theorem fourSq_eq (k : ℝ) :
    fourSq s.j₁ s.j₂ s.j₃ s.j₄ k
      = starkSq (s.j₁ + s.j₂ + 1) s.mg k * (mult s.ml (s.j₃ + s.j₄ + 1) k / 16) := by
  have key : heron s.j₁ s.j₂ k * heron s.j₃ s.j₄ k
      = ((s.j₁ + s.j₂ + 1) ^ 2 - k ^ 2) * (k ^ 2 - s.mg ^ 2)
        * mult s.ml (s.j₃ + s.j₄ + 1) k := by
    rcases s.mg_ml_cases with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;>
    · rw [h1, h2, heron, heron, mult]
      ring
  rw [fourSq, starkSq, key, div_mul_div_comm, mul_comm 16]

lemma F_aux : (2 * s.j₄ + 1) ^ 2 - 1 ≤ s.f 1 ∧
    ((2 * s.j₄ + 1) ^ 2 - 1 = s.f 1 → s.j₁ = s.j₂ ∧ s.j₃ = s.j₄) := by
  have a1 := s.half_le_j₁
  have a2 := s.j₁_le_j₂
  have a3 := s.j₂_le_j₃
  have a4 := s.j₃_le_j₄
  rw [f, Nat.cast_one]
  rcases s.mg_ml_cases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, h2]
    have e : mult (s.j₂ - s.j₁) (s.j₃ + s.j₄ + 1) (s.j₄ - s.j₃ + 1) - ((2 * s.j₄ + 1) ^ 2 - 1)
        = 4 * (s.j₄ + 1) * (s.j₃ * ((s.j₄ - s.j₃) ^ 2 - (s.j₂ - s.j₁) ^ 2)
          + (s.j₄ - s.j₃) * (2 * s.j₃ - 1)) := by
      unfold mult; ring
    have t1 : 0 ≤ (s.j₄ - s.j₃) ^ 2 - (s.j₂ - s.j₁) ^ 2 := by nlinarith
    have t2 : 0 ≤ s.j₃ * ((s.j₄ - s.j₃) ^ 2 - (s.j₂ - s.j₁) ^ 2) := mul_nonneg (by linarith) t1
    have t3 : 0 ≤ (s.j₄ - s.j₃) * (2 * s.j₃ - 1) := mul_nonneg (by linarith) (by linarith)
    have hpos : 0 < 4 * (s.j₄ + 1) := by linarith
    refine ⟨by nlinarith [mul_nonneg hpos.le (add_nonneg t2 t3)], fun heq => ?_⟩
    have hz : s.j₃ * ((s.j₄ - s.j₃) ^ 2 - (s.j₂ - s.j₁) ^ 2)
        + (s.j₄ - s.j₃) * (2 * s.j₃ - 1) = 0 := by
      have : 4 * (s.j₄ + 1) * (s.j₃ * ((s.j₄ - s.j₃) ^ 2 - (s.j₂ - s.j₁) ^ 2)
          + (s.j₄ - s.j₃) * (2 * s.j₃ - 1)) = 0 := by rw [← e, ← heq, sub_self]
      exact (mul_eq_zero.mp this).resolve_left hpos.ne'
    have hz2 : (s.j₄ - s.j₃) ^ 2 - (s.j₂ - s.j₁) ^ 2 = 0 :=
      (mul_eq_zero.mp (by linarith : s.j₃ * ((s.j₄ - s.j₃) ^ 2 - (s.j₂ - s.j₁) ^ 2) = 0)
        ).resolve_left (by linarith)
    have hz3 : (s.j₄ - s.j₃) * (2 * s.j₃ - 1) = 0 := by linarith
    have hd : s.j₄ - s.j₃ = s.j₂ - s.j₁ := by nlinarith
    rcases mul_eq_zero.mp hz3 with h | h
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  · rw [h1, h2]
    have e : mult (s.j₄ - s.j₃) (s.j₃ + s.j₄ + 1) (s.j₂ - s.j₁ + 1)
        = ((s.j₂ - s.j₁ + 1 - (s.j₄ - s.j₃)) * (s.j₂ - s.j₁ + 1 + (s.j₄ - s.j₃)))
          * ((2 * s.j₃ + (s.j₄ - s.j₃) - (s.j₂ - s.j₁))
            * (2 * s.j₃ + (s.j₄ - s.j₃) + (s.j₂ - s.j₁) + 2)) := by
      unfold mult; ring
    have u12 : (2 : ℝ) * 2
        ≤ (s.j₂ - s.j₁ + 1 - (s.j₄ - s.j₃)) * (s.j₂ - s.j₁ + 1 + (s.j₄ - s.j₃)) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have u34 : (s.j₄ + 1 / 2) * (2 * s.j₄ + 3) ≤ (2 * s.j₃ + (s.j₄ - s.j₃) - (s.j₂ - s.j₁))
            * (2 * s.j₃ + (s.j₄ - s.j₃) + (s.j₂ - s.j₁) + 2) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have := mul_le_mul u12 u34 (by nlinarith) (by nlinarith)
    rw [e]
    exact ⟨by nlinarith, fun heq => absurd heq (by nlinarith)⟩

/-- **Lemma 3.5 (F).** `f₁ ≥ ϖ² - 1` with `ϖ = 2j₄ + 1`, that is `w₁² ≥ ¼ j₄(j₄+1)`. -/
theorem multiplier_F : (2 * s.j₄ + 1) ^ 2 - 1 ≤ s.f 1 := s.F_aux.1

/-- **Lemma 3.5 (F), equality.** `f₁ = ϖ² - 1` exactly when `j₁ = j₂` and `j₃ = j₄`. -/
theorem multiplier_F_eq_iff : (2 * s.j₄ + 1) ^ 2 - 1 = s.f 1 ↔ s.a₁ = s.a₂ ∧ s.a₃ = s.a₄ := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := s.F_aux.2 h
    simp only [j₁, j₂, j₃, j₄] at h1 h2
    have h1' : (s.a₁ : ℝ) = s.a₂ := by linarith
    have h2' : (s.a₃ : ℝ) = s.a₄ := by linarith
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
  · rintro ⟨h1, h2⟩
    have e1 : s.j₁ = s.j₂ := by rw [j₁, j₂, h1]
    have e2 : s.j₃ = s.j₄ := by rw [j₃, j₄, h2]
    rw [f, Nat.cast_one]
    rcases s.mg_ml_cases with ⟨h3, h4, -⟩ | ⟨h3, h4, h5⟩
    · rw [h3, h4, e1, e2, mult]; ring
    · rw [e1, e2] at h5; linarith

/-- **Lemma 3.5 (C), log-concavity.** `f_i f_{i+2} ≤ f_{i+1}²` along the chain. -/
theorem multiplier_logConcave {i : ℕ} (hi : 1 ≤ i) (hiN : i + 2 < s.dim4) :
    s.f i * s.f (i + 2) ≤ s.f (i + 1) ^ 2 := by
  have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h := mult_logConcave (A := s.j₃ + s.j₄ + 1) (k := s.mg + (i + 1 : ℕ)) s.ml_nonneg
    (by push_cast; linarith [s.ml_le_mg])
    (by have := s.mg_add_le_top hiN; push_cast at this ⊢; linarith [s.mg_add_le, s.mg_nonneg])
  have e1 : s.mg + ((i + 1 : ℕ) : ℝ) - 1 = s.mg + i := by push_cast; ring
  have e2 : s.mg + ((i + 1 : ℕ) : ℝ) + 1 = s.mg + (i + 2 : ℕ) := by push_cast; ring
  rwa [e1, e2] at h

/-- **Lemma 3.5 (C), unimodality.** Between two sites `f` is at least the smaller of its two
values there. -/
theorem multiplier_unimodal {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    min (s.f i) (s.f k) ≤ s.f j :=
  mult_unimodal _ _ (add_nonneg s.mg_nonneg (Nat.cast_nonneg i))
    (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
        linarith)
    (by have : (j : ℝ) ≤ k := by exact_mod_cast hjk
        linarith)

/-- Beyond each of the first two links the multiplier is larger. -/
lemma f_lt {i j : ℕ} (hi : i ≤ 2) (hij : i < j) (hj : j < s.dim4) : s.f i < s.f j := by
  have h1 : (i : ℝ) ≤ 2 := by exact_mod_cast hi
  have h2 : (i : ℝ) < j := by exact_mod_cast hij
  exact mult_lt s.ml_nonneg s.ml_le_mg s.mg_add_le
    (add_nonneg s.mg_nonneg (Nat.cast_nonneg i)) (by linarith) (by linarith) (s.mg_add_le_top hj)

/-- **Lemma 3.5 (C0).** `f₂ > f₁` if the dimension is at least three. -/
theorem multiplier_C0 (h : 3 ≤ s.dim4) : s.f 1 < s.f 2 := s.f_lt (by omega) (by omega) (by omega)

/-- **Lemma 3.5 (C2).** `f_L > f₂` for the last link `L = dim - 1`, if the dimension is at least
four. -/
theorem multiplier_C2 (h : 4 ≤ s.dim4) : s.f 2 < s.f (s.dim4 - 1) :=
  s.f_lt le_rfl (by omega) (by omega)

/-- **Lemma 3.5 (C3).** `f_L² > f_{L-1} f₂` if the dimension is at least four. The paper states
`≥`. -/
theorem multiplier_C3 (h : 4 ≤ s.dim4) : s.f (s.dim4 - 2) * s.f 2 < s.f (s.dim4 - 1) ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n, s.dim4 = n + 4 := ⟨s.dim4 - 4, by omega⟩
  have hK : s.mg + ((n + 3 : ℕ) : ℝ) = s.j₁ + s.j₂ := by
    have := s.mg_add_dim4
    rw [hn] at this
    push_cast at this ⊢
    linarith
  have key := mult_C3 (K := s.j₁ + s.j₂) s.ml_nonneg s.ml_le_mg s.mg_add_le
    (by rw [← hK]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  have e1 : s.j₁ + s.j₂ - 1 = s.mg + ((n + 2 : ℕ) : ℝ) := by rw [← hK]; push_cast; ring
  rw [e1, ← hK] at key
  rw [hn, show n + 4 - 2 = n + 2 by omega, show n + 4 - 1 = n + 3 by omega]
  simpa [f] using key

lemma link_zero : s.link 0 = 0 := by
  rw [link, Nat.cast_zero, add_zero, fourSq_eq, starkSq_self, zero_mul, Real.sqrt_zero]

lemma link_sq {i : ℕ} (hi : 1 ≤ i) (hiN : i < s.dim4) :
    s.link i ^ 2 = starkSq (s.mg + s.dim4) s.mg (s.mg + i) * (s.f i / 16) := by
  rw [link, fourSq_eq, ← s.mg_add_dim4, ← f]
  exact Real.sq_sqrt
    (mul_nonneg (starkSq_pos s.mg_nonneg hi hiN).le (div_nonneg (s.f_pos hi hiN).le (by norm_num)))

end Sorted4

/-- The matrix of `J₁·(J₂×J₃)` on `Inv(j₁ ⊗ j₂ ⊗ j₃ ⊗ j₄)` in the basis in which the edges `1`
and `2` couple to spin `k`, as given by (4): the zero-diagonal Jacobi matrix on the pair spins
`k = m_>, …, j₁ + j₂` with links `a_k`. -/
noncomputable def fourMatrix (s : Sorted4) : Matrix (Fin s.dim4) (Fin s.dim4) ℝ :=
  jacobi s.dim4 s.link

/-! ### Theorem 3.1 -/

namespace Sorted4

variable (s : Sorted4)

/-- The scaling weights of the four-valent chain, `δ₀ = δ₁ = 1` and `δ_{i-1} δ_i = f_i/f₁`. -/
noncomputable def weight : ℕ → ℝ := scaleWeight fun i => s.f i / s.f 1

lemma weight_facts : s.weight 0 = 1 ∧ s.weight 1 = 1 ∧ (∀ i, i < s.dim4 → 1 ≤ s.weight i) ∧
    (∀ i, 2 ≤ i → i < s.dim4 → 1 < s.weight i) ∧
    ∀ i, i + 1 < s.dim4 → s.weight i * s.weight (i + 1) = s.f (i + 1) / s.f 1 := by
  have hd := s.two_le_dim4
  have hf1 : 0 < s.f 1 := s.f_pos le_rfl (by omega)
  have hpos : ∀ i, 1 ≤ i → i ≤ s.dim4 - 1 → 0 < s.f i / s.f 1 :=
    fun i h1 h2 => div_pos (s.f_pos h1 (by omega)) hf1
  have h1 : s.f 1 / s.f 1 = 1 := div_self hf1.ne'
  have hw1 : s.weight 1 = 1 := by simp [weight, scaleWeight, h1]
  have hgt : ∀ i, 2 ≤ i → i < s.dim4 → 1 < s.weight i := fun i hi hiN => by
    refine one_lt_scaleWeight hpos h1 (fun i hi hiL => ?_) (fun i hi hiL => ?_)
      (fun i hi hiL => ?_) (fun hL => ?_) hi (by omega)
    · rw [div_mul_div_comm, div_pow, ← sq]
      exact div_le_div_of_nonneg_right (s.multiplier_logConcave hi (by omega)) (sq_nonneg _)
    · exact (one_lt_div hf1).mpr (s.f_lt (by omega) (by omega) (by omega))
    · exact div_lt_div_of_pos_right (s.f_lt le_rfl (by omega) (by omega)) hf1
    · rw [div_mul_div_comm, div_pow, ← sq, show s.dim4 - 1 - 1 = s.dim4 - 2 by omega]
      exact div_lt_div_of_pos_right (s.multiplier_C3 (by omega)) (sq_pos_of_pos hf1)
  refine ⟨rfl, hw1, fun i hi => ?_, hgt, fun i hi => scaleWeight_mul hpos (by omega)⟩
  rcases Nat.lt_or_ge i 2 with h | h
  · interval_cases i
    · exact le_of_eq rfl
    · exact hw1.ge
  · exact (hgt i h hi).le

/-- The lower bound `λ² ≥ f₁/16` for every nonzero eigenvalue, with strict inequality when the
dimension is at least three. -/
lemma f_one_le {μ : ℝ} (hμ : HasEigenvalue (toLin' (jacobi s.dim4 s.link)) μ) (h0 : μ ≠ 0) :
    s.f 1 / 16 ≤ μ ^ 2 ∧ (3 ≤ s.dim4 → s.f 1 / 16 < μ ^ 2) := by
  have hd := s.two_le_dim4
  obtain ⟨hw0, hw1, hw, hwlt, hwmul⟩ := s.weight_facts
  have hf1 : 0 < s.f 1 := s.f_pos le_rfl (by omega)
  have hκ : 0 < s.f 1 / 16 := by positivity
  have hcc : ∀ i, i + 1 < s.dim4 → s.link (i + 1) ^ 2
      = starkSq (s.mg + s.dim4) s.mg (s.mg + (i + 1 : ℕ))
        * (s.f 1 / 16 * (s.weight i * s.weight (i + 1))) := fun i hi => by
    rw [s.link_sq (Nat.succ_pos i) hi, hwmul i hi]
    field_simp
  obtain ⟨n, hn⟩ : ∃ n, s.dim4 = n + 1 := ⟨s.dim4 - 1, by omega⟩
  rw [hn] at hμ hw hwlt hwmul hcc ⊢
  obtain ⟨z, hzn, hzn1, hpos, hz⟩ := exists_class_seq s.link_zero hμ h0
  have cert := stark_weighted_cert s.mg_nonneg hκ.le (fun i hi => hw i (by omega)) s.link_zero
    (fun i hi => hcc i (by omega)) (Or.inr hzn) hzn1
  rw [hz] at cert
  have hle : ∑ i ∈ range (n + 1), z i ^ 2 ≤ ∑ i ∈ range (n + 1), s.weight i * z i ^ 2 :=
    sum_le_sum fun i hi =>
      le_mul_of_one_le_left (sq_nonneg _) (hw i (mem_range.mp hi))
  have hlow : s.f 1 / 16 ≤ μ ^ 2 := by
    have : s.f 1 / 16 * ∑ i ∈ range (n + 1), z i ^ 2 ≤ μ ^ 2 * ∑ i ∈ range (n + 1), z i ^ 2 :=
      (mul_le_mul_of_nonneg_left hle hκ.le).trans cert
    exact le_of_mul_le_mul_right this hpos
  refine ⟨hlow, fun h3 => lt_of_le_of_ne hlow fun heq => ?_⟩
  -- equality: `z` is supported on the first two sites
  rw [← heq] at cert hz
  have hsum : ∑ i ∈ range (n + 1), (s.weight i - 1) * z i ^ 2 = 0 := by
    have h1 : ∑ i ∈ range (n + 1), s.weight i * z i ^ 2 ≤ ∑ i ∈ range (n + 1), z i ^ 2 :=
      le_of_mul_le_mul_left cert hκ
    have h2 : ∑ i ∈ range (n + 1), (s.weight i - 1) * z i ^ 2
        = ∑ i ∈ range (n + 1), s.weight i * z i ^ 2 - ∑ i ∈ range (n + 1), z i ^ 2 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith
  have hz0 : ∀ i, 2 ≤ i → i ≤ n + 1 → z i = 0 := fun i hi hin => by
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · have := (sum_eq_zero_iff_of_nonneg fun i hi =>
        mul_nonneg (sub_nonneg.mpr (hw i (mem_range.mp hi))) (sq_nonneg _)).mp hsum i
        (mem_range.mpr hlt)
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (sub_pos.mpr (hwlt i hi hlt)).ne'
      · exact pow_eq_zero_iff two_ne_zero |>.mp h
    · exact (le_antisymm hin hge) ▸ hzn1
  have hS : ∑ i ∈ range (n + 1), z i ^ 2 = ∑ i ∈ range 2, z i ^ 2 :=
    (sum_subset (range_subset_range.mpr (by omega)) fun i hi hi' => by
      have := mem_range.mp hi
      rw [hz0 i (by have := mem_range.not.mp hi'; omega) (by omega)]
      simp).symm
  have hR : ∑ i ∈ range 2, (s.link i * z (i - 1) + s.link (i + 1) * z (i + 1)) ^ 2
      ≤ ∑ i ∈ range (n + 1), (s.link i * z (i - 1) + s.link (i + 1) * z (i + 1)) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) fun _ _ _ => sq_nonneg _
  have hl1 := hcc 0 (by omega)
  rw [hw0, hw1, mul_one, mul_one, zero_add, Nat.cast_one] at hl1
  have hσ := one_lt_starkSq_one (N := n + 1) (by omega) s.mg_nonneg
  rw [hz, hS] at hR
  rw [hS] at hpos
  simp only [sum_range_succ, sum_range_zero, zero_add, s.link_zero, zero_mul,
    hz0 2 le_rfl (by omega), mul_zero, add_zero, mul_pow, hl1] at hR hpos
  nlinarith [mul_pos hκ hpos, mul_pos (mul_pos hκ hpos) (sub_pos.mpr hσ)]

end Sorted4

/-- A chain with two sites has the eigenvalue `c₁`. -/
lemma jacobi_two_hasEigenvalue {N : ℕ} (hN : N = 2) (c : ℕ → ℝ) :
    HasEigenvalue (toLin' (jacobi N c)) (c 1) := by
  subst hN
  refine hasEigenvalue_iff_mulVec.mpr ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
  ext i
  fin_cases i <;> simp [jacobi, mulVec, dotProduct, Fin.sum_univ_two]

/-- **Theorem 3.1 (Sharp four-valent law), the bound.** Let `j₁ ≤ j₂ ≤ j₃ ≤ j₄` with
`dim Inv ≥ 2`. Every nonzero eigenvalue `λ` of the matrix (4) of `J₁·(J₂×J₃)` satisfies
`λ² ≥ ¼ j₄(j₄+1)`.

Level: the explicit matrix. The theorem is about the matrix of eq. (4); that this matrix is the
operator in the recoupling basis is cited in the paper and not proved here. The spins are sorted
and the edges `1, 2` are coupled, as in the paper's proof; that the operator for another order of
the spins has the same eigenvalues up to sign is a fact on the operator. -/
theorem four_valent_law (s : Sorted4) {μ : ℝ} (hμ : HasEigenvalue (toLin' (fourMatrix s)) μ)
    (h0 : μ ≠ 0) : s.j₄ * (s.j₄ + 1) / 4 ≤ μ ^ 2 := by
  have h1 := (s.f_one_le hμ h0).1
  have h2 := s.multiplier_F
  have hid : s.j₄ * (s.j₄ + 1) / 4 = ((2 * s.j₄ + 1) ^ 2 - 1) / 16 := by ring
  linarith

/-- **Theorem 3.1 (Sharp four-valent law), the equality case.** A nonzero eigenvalue with
`λ² = ¼ j₄(j₄+1)` exists exactly when the sorted spins are `(½, ½, j, j)`. Level: the explicit
matrix of eq. (4), as in `four_valent_law`. -/
theorem four_valent_law_eq_iff (s : Sorted4) :
    (∃ μ : ℝ, HasEigenvalue (toLin' (fourMatrix s)) μ ∧ μ ≠ 0 ∧ μ ^ 2 = s.j₄ * (s.j₄ + 1) / 4)
      ↔ s.a₁ = 1 ∧ s.a₂ = 1 ∧ s.a₃ = s.a₄ := by
  have hid : s.j₄ * (s.j₄ + 1) / 4 = ((2 * s.j₄ + 1) ^ 2 - 1) / 16 := by ring
  constructor
  · rintro ⟨μ, hμ, h0, heq⟩
    obtain ⟨hlow, hstrict⟩ := s.f_one_le hμ h0
    have hF := s.multiplier_F
    obtain ⟨h12, h34⟩ := s.multiplier_F_eq_iff.mp (by linarith)
    have hd : s.dim4 = 2 := by
      have := s.two_le_dim4
      by_contra hne
      have := hstrict (by omega)
      linarith
    simp only [Sorted4.dim4, ← h12, ← h34, Nat.sub_self, max_self, Nat.sub_zero] at hd
    exact ⟨by omega, by omega, h34⟩
  · rintro ⟨h1, h2, h34⟩
    have hd : s.dim4 = 2 := by simp [Sorted4.dim4, h1, h2, h34]
    have hFeq := s.multiplier_F_eq_iff.mpr ⟨h1.trans h2.symm, h34⟩
    have hsq : s.link 1 ^ 2 = s.j₄ * (s.j₄ + 1) / 4 := by
      rw [s.link_sq le_rfl (by omega), hd, ← hFeq, hid]
      push_cast
      rw [starkSq_two s.mg_nonneg, one_mul]
    refine ⟨s.link 1, jacobi_two_hasEigenvalue hd s.link, fun h => ?_, hsq⟩
    rw [h] at hsq
    nlinarith [s.half_le_j₁, s.j₁_le_j₂, s.j₂_le_j₃, s.j₃_le_j₄]

/-! ### Theorem 5.4: one triple product -/

/-- The eigenvalues of a multiple of a matrix. -/
lemma hasEigenvalue_smul_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) {a : ℝ}
    (ha : a ≠ 0) {μ : ℝ} :
    HasEigenvalue (toLin' (a • M)) μ ↔ HasEigenvalue (toLin' M) (μ / a) := by
  simp only [hasEigenvalue_iff_mulVec, smul_mulVec]
  refine exists_congr fun x => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ ha, one_smul]
  · rw [h, smul_smul, mul_div_cancel₀ _ ha]

lemma abs_eq_two_mul_sqrt_three_iff {μ : ℝ} : |μ| = 2 * √3 ↔ μ ^ 2 = 12 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    rw [← sq_abs, h]
    nlinarith
  · intro h
    have : |μ| ^ 2 = (2 * √3) ^ 2 := by rw [sq_abs, h]; nlinarith
    exact (sq_eq_sq₀ (abs_nonneg μ) (by positivity)).mp this

/-- The four spins `½`. -/
def Sorted4.half : Sorted4 :=
  ⟨1, 1, 1, 1, le_rfl, le_rfl, le_rfl, le_rfl, ⟨2, rfl⟩, by decide⟩

/-- The blocks of `J₁·(J₂×J₃)` on the invariant space of five spins with doubled values
`a₁, …, a₅`. The product commutes with `C = J₁ + J₂ + J₃`, so the invariant space splits over the
spin `c` of `C` into `Inv(j₁,j₂,j₃,c) ⊗ Inv(c,j₄,j₅)`, and the second factor has dimension one if
`c` occurs in `j₄ ⊗ j₅` and zero otherwise. `IsTripleBlock a₁ a₂ a₃ a₄ a₅ s` says that `s` is the
sorted tuple of `(j₁,j₂,j₃,c)` for such a `c`, with `dim Inv(j₁,j₂,j₃,c) ≥ 2`. -/
def IsTripleBlock (a₁ a₂ a₃ a₄ a₅ : ℕ) (s : Sorted4) : Prop :=
  ∃ c : ℕ, max a₄ a₅ - min a₄ a₅ ≤ c ∧ c ≤ a₄ + a₅ ∧ Even (a₄ + a₅ + c) ∧
    ({s.a₁, s.a₂, s.a₃, s.a₄} : Multiset ℕ) = {a₁, a₂, a₃, c}

/-- **Theorem 5.4 = Theorem 1.3 (One triple product), the bound.** For `t = 0` the operator is
`A = -8i J₁·(J₂×J₃)`, and every nonzero eigenvalue satisfies `q ≥ 2√3`.

Level: the blocks. On the block with total spin `c` of the first three edges `A` is `8` times the
four-valent matrix (4) of the sorted tuple of `(j₁, j₂, j₃, c)`; this splitting is cited and
taken as the definition. The bound holds for every sorted four-valent tuple, so for every
block. -/
theorem one_product_gap (s : Sorted4) : GapAtLeast ((8 : ℝ) • fourMatrix s) (2 * √3) := by
  intro μ hμ h0
  rw [hasEigenvalue_smul_iff _ (by norm_num)] at hμ
  have h := four_valent_law s hμ (div_ne_zero h0 (by norm_num))
  have hj : 1 / 2 ≤ s.j₄ :=
    s.half_le_j₁.trans (s.j₁_le_j₂.trans (s.j₂_le_j₃.trans s.j₃_le_j₄))
  have h12 : (2 * √3) ^ 2 ≤ μ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [div_pow] at h
    nlinarith
  have := sq_le_sq.mp h12
  rwa [abs_of_nonneg (by positivity)] at this

/-- **Theorem 5.4 = Theorem 1.3 (One triple product), the equality case.** Some block has an
eigenvalue of modulus `2√3` exactly when `j₁ = j₂ = j₃ = ½` and `|j₄ - j₅| = ½`. Level: the
blocks, as in `one_product_gap`. -/
theorem one_product_gap_eq_iff (a₁ a₂ a₃ a₄ a₅ : ℕ) :
    (∃ s, IsTripleBlock a₁ a₂ a₃ a₄ a₅ s ∧
        ∃ μ : ℝ, HasEigenvalue (toLin' ((8 : ℝ) • fourMatrix s)) μ ∧ μ ≠ 0 ∧ |μ| = 2 * √3)
      ↔ a₁ = 1 ∧ a₂ = 1 ∧ a₃ = 1 ∧ (a₄ = a₅ + 1 ∨ a₅ = a₄ + 1) := by
  constructor
  · rintro ⟨s, ⟨c, hc1, hc2, hc3, hms⟩, μ, hμ, h0, habs⟩
    rw [hasEigenvalue_smul_iff _ (by norm_num)] at hμ
    have h := four_valent_law s hμ (div_ne_zero h0 (by norm_num))
    rw [div_pow, abs_eq_two_mul_sqrt_three_iff.mp habs] at h
    have hj : s.j₄ ≤ 1 / 2 := by
      by_contra hlt
      nlinarith [s.half_le_j₁, s.j₁_le_j₂, s.j₂_le_j₃, s.j₃_le_j₄]
    have h4 : s.a₄ ≤ 1 := by
      have : (s.a₄ : ℝ) ≤ 1 := by rw [Sorted4.j₄] at hj; linarith
      exact_mod_cast this
    have e1 : s.a₁ = 1 := le_antisymm (s.h₁₂.trans (s.h₂₃.trans (s.h₃₄.trans h4))) s.pos
    have e2 : s.a₂ = 1 := le_antisymm (s.h₂₃.trans (s.h₃₄.trans h4)) (e1 ▸ s.h₁₂)
    have e3 : s.a₃ = 1 := le_antisymm (s.h₃₄.trans h4) (e2 ▸ s.h₂₃)
    have e4 : s.a₄ = 1 := le_antisymm h4 (e3 ▸ s.h₃₄)
    rw [e1, e2, e3, e4] at hms
    have m1 : a₁ ∈ ({1, 1, 1, 1} : Multiset ℕ) := by rw [hms]; simp
    have m2 : a₂ ∈ ({1, 1, 1, 1} : Multiset ℕ) := by rw [hms]; simp
    have m3 : a₃ ∈ ({1, 1, 1, 1} : Multiset ℕ) := by rw [hms]; simp
    have m4 : c ∈ ({1, 1, 1, 1} : Multiset ℕ) := by rw [hms]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self]
      at m1 m2 m3 m4
    subst m4
    refine ⟨m1, m2, m3, ?_⟩
    rcases hc3 with ⟨t, ht⟩
    rcases le_total a₄ a₅ with h | h
    · rw [max_eq_right h, min_eq_left h] at hc1; omega
    · rw [max_eq_left h, min_eq_right h] at hc1; omega
  · rintro ⟨rfl, rfl, rfl, h⟩
    obtain ⟨ν, hν, hν0, hνsq⟩ := (four_valent_law_eq_iff Sorted4.half).mpr ⟨rfl, rfl, rfl⟩
    refine ⟨Sorted4.half, ⟨1, ?_, by omega, ?_, rfl⟩, 8 * ν, ?_, by simpa using hν0, ?_⟩
    · rcases h with rfl | rfl <;> simp
    · rcases h with rfl | rfl
      · exact ⟨a₅ + 1, by ring⟩
      · exact ⟨a₄ + 1, by ring⟩
    · rw [hasEigenvalue_smul_iff _ (by norm_num), mul_div_cancel_left₀ _ (by norm_num)]
      exact hν
    · rw [abs_eq_two_mul_sqrt_three_iff, mul_pow, hνsq]
      norm_num [Sorted4.j₄, Sorted4.half]

end VolumeGap

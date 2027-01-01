/-
The kernel: the entries of `Ψ_m(k)`, `m = σ - α - 1`, off the diagonal in the basis of the first pair spin. The first column is known (`column`), and the commutator with the
tridiagonal operator determines the others.
-/
import PairingMeasurements.RadialGround

namespace PairingMeasurements.Radial

open Finset

namespace Dat

variable (D : Dat)

/-- An orthonormal system of all eigenfunctions, `P κ` with the spin `kay κ`. -/
structure Sys (W : ℕ → ℝ) (P : ℕ → ℕ → ℝ) : Prop where
  weight : D.Weight W
  eig : ∀ κ, κ < D.n → D.Eig (P κ) κ (D.n - 1 - κ)
  complete : ∀ i j, i < D.n → j < D.n → W j * ∑ κ ∈ range D.n, P κ i * P κ j = if i = j then 1 else 0
  orth : ∀ κ κ', κ < D.n → κ' < D.n → ∑ i ∈ range D.n, W i * (P κ i * P κ' i) = if κ = κ' then 1 else 0

/-- The entries of `f(k)`, without the weights. -/
noncomputable def ent (P : ℕ → ℕ → ℝ) (f : ℝ → ℝ) (i j : ℕ) : ℝ := ∑ κ ∈ range D.n, f (D.kay κ) * P κ i * P κ j

/-- `Γ(l + α + 1) / Γ(l - α + 1)` without a constant factor. -/
noncomputable def R (i : ℕ) : ℝ := ∏ j ∈ range i, (2 * D.al + 1 + j) / (j + 1)

/-- The kernel. -/
noncomputable def ker (W : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (2 * D.ell j + 1) * D.R j / (W j * D.R i * ((D.ell i - D.ell j) * (D.ell i + D.ell j + 1)))

lemma R_pos (i : ℕ) : 0 < D.R i := by
  have := D.al_nonneg
  exact prod_pos fun j _ => by positivity

lemma R_succ (i : ℕ) : D.R (i + 1) = D.R i * ((D.ell (i + 1) + D.al) / (D.ell (i + 1) - D.al)) := by
  unfold R ell; rw [prod_range_succ]; congr 1; push_cast; congr 1 <;> ring

lemma ell_succ (i : ℕ) : D.ell (i + 1) = D.ell i + 1 := by unfold ell; push_cast; ring

variable {D} {W : ℕ → ℝ} {P : ℕ → ℕ → ℝ}

lemma ent_symm (f : ℝ → ℝ) (i j : ℕ) : D.ent P f i j = D.ent P f j i := sum_congr rfl fun κ _ => by ring

/-- `V` acts in the same way on both indices. -/
lemma ent_comm (h : D.Sys W P) (f : ℝ → ℝ) {i j : ℕ} (hi : i < D.n) (hj : j < D.n) : D.opV (fun i => D.ent P f i j) i = D.opV (fun j => D.ent P f i j) j := by
  have e1 : D.opV (fun i => D.ent P f i j) i = ∑ κ ∈ range D.n, f (D.kay κ) * D.opV (P κ) i * P κ j := by
    unfold opV ent; rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun κ _ => by ring
  have e2 : D.opV (fun j => D.ent P f i j) j = ∑ κ ∈ range D.n, f (D.kay κ) * P κ i * D.opV (P κ) j := by
    unfold opV ent; rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun κ _ => by ring
  rw [e1, e2]
  refine sum_congr rfl fun κ hκ => ?_
  have hκ := h.eig κ (mem_range.1 hκ)
  rw [hκ.eq i hi, hκ.eq j hj]; ring

/-- The digamma function whose kernel is explicit. -/
noncomputable def psm (D : Dat) (k : ℝ) : ℝ := 2 * Psi (D.sig - (D.al + 1)) k

lemma col_eq {j : ℕ} (hj : j + 1 < D.n) (hW : 0 < W 0) : D.col (j + 1) = W 0 * D.z 0 (D.al + 1) * D.ker W (j + 1) 0 := by
  have ha := D.al_nonneg
  have h1 : D.z 0 (D.al + 1) = (∏ t ∈ range (j + 1), (D.al + 1 + (t : ℝ) + (D.al + 1))) * ∏ t ∈ Ico (j + 1) D.n, (D.al + 1 + (t : ℝ) + (D.al + 1)) := by
    unfold z; rw [range_eq_Ico, range_eq_Ico, prod_Ico_consecutive _ (Nat.zero_le _) hj.le]; simp
  have h2 : (2 * D.al + 1) * ∏ t ∈ range (j + 1), (D.al + 1 + (t : ℝ) + (D.al + 1)) = D.R (j + 1) * (j + 1).factorial * (2 * D.al + 2 + j) := by
    unfold R
    rw [prod_div_distrib]
    have h3 : ∏ t ∈ range (j + 1), ((t : ℝ) + 1) = ((j + 1).factorial : ℝ) := by rw [← prod_range_add_one_eq_factorial]; push_cast; rfl
    have h4 : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
    rw [h3, div_mul_cancel₀ _ h4, prod_range_succ (fun t : ℕ => D.al + 1 + (t : ℝ) + (D.al + 1)), prod_range_succ' (fun t : ℕ => 2 * D.al + 1 + (t : ℝ))]
    have h5 : ∏ t ∈ range j, (D.al + 1 + (t : ℝ) + (D.al + 1)) = ∏ t ∈ range j, (2 * D.al + 1 + ((t + 1 : ℕ) : ℝ)) := prod_congr rfl fun t _ => by push_cast; ring
    rw [h5]; push_cast; ring
  have hR := D.R_pos (j + 1)
  have hf : ((j + 1).factorial : ℝ) = (j + 1) * j.factorial := by rw [Nat.factorial_succ]; push_cast; ring
  have h6 : D.ell (j + 1) - D.ell 0 = j + 1 := by unfold ell; push_cast; ring
  have h7 : D.ell (j + 1) + D.ell 0 + 1 = 2 * D.al + 2 + j := by unfold ell; push_cast; ring
  have h8 : D.R 0 = 1 := by simp [R]
  have h9 : D.ell 0 = D.al := by simp [ell]
  unfold ker col
  rw [h6, h7, h8, h9, h1, Nat.add_sub_cancel]
  have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
  rw [hf] at h2
  field_simp
  linear_combination -h2

lemma ent_first (h : D.Sys W P) {i : ℕ} (hi : i + 1 < D.n) : D.ent P D.psm (i + 1) 0 = -D.ker W (i + 1) 0 := by
  obtain ⟨e, he⟩ := column h.weight
  have hW := h.weight.pos 0 D.hn
  have hz : 0 < D.z 0 (D.al + 1) := by
    unfold z
    have := D.al_nonneg
    simp only [range_zero, prod_empty, one_mul]
    exact prod_pos fun j _ => by positivity
  have h1 : ∑ κ ∈ range D.n, W 0 * P κ 0 * D.z 0 (D.al + 1) * (e - D.psm (D.kay κ)) * P κ (i + 1) = D.col (i + 1) := by
    have : ∀ κ ∈ range D.n, W 0 * P κ 0 * D.z 0 (D.al + 1) * (e - D.psm (D.kay κ)) * P κ (i + 1) = ∑ j ∈ Ico 1 D.n, D.col j * (W j * (P κ (i + 1) * P κ j)) := fun κ hκ => by
      have h2 := he (P κ) κ _ (h.eig κ (mem_range.1 hκ))
      unfold psm
      rw [h2, sum_mul]; exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl this, sum_comm]
    simp_rw [← mul_sum]
    rw [sum_eq_single_of_mem (i + 1) (mem_Ico.2 ⟨by omega, hi⟩) fun j hj hne => ?_, h.complete _ _ hi hi, ite_eq_left rfl, mul_one]
    rw [h.complete _ _ hi (mem_Ico.1 hj).2, ite_eq_right (Ne.symm hne), mul_zero]
  have h3 : ∑ κ ∈ range D.n, W 0 * P κ 0 * D.z 0 (D.al + 1) * (e - D.psm (D.kay κ)) * P κ (i + 1) =
      D.z 0 (D.al + 1) * e * (W 0 * ∑ κ ∈ range D.n, P κ (i + 1) * P κ 0) - W 0 * D.z 0 (D.al + 1) * D.ent P D.psm (i + 1) 0 := by
    unfold ent; rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun κ _ => by ring
  rw [h3, h.complete _ _ hi D.hn, ite_eq_right (by omega), mul_zero, zero_sub, col_eq hi hW] at h1
  have h4 : W 0 * D.z 0 (D.al + 1) ≠ 0 := (mul_pos hW hz).ne'
  refine mul_left_cancel₀ h4 ?_
  linarith

/-- The rational identity behind the induction, for a general quartic polynomial. -/
lemma quartic_identity {l m : ℝ} (hm : 0 < m) (hl : m + 2 ≤ l) (n₀ n₁ n₂ n₃ : ℝ) :
    (-(l * (l + 1)) / 2 + m * (m + 1) / 2 + n₀ / (2 * l * (l + 1)) - n₀ / (2 * m * (m + 1))) * ((2 * m + 1) / ((l - m) * (l + m + 1))) =
      (-l ^ 4 + n₃ * l ^ 3 + n₂ * l ^ 2 + n₁ * l + n₀) / (2 * l * (2 * l + 1)) * ((2 * m + 1) / ((l - 1 - m) * (l + m))) +
      (-(l + 1) ^ 4 - n₃ * (l + 1) ^ 3 + n₂ * (l + 1) ^ 2 - n₁ * (l + 1) + n₀) / (2 * (l + 1) * (2 * l + 1)) * ((2 * m + 1) / ((l + 1 - m) * (l + m + 2))) -
      (-m ^ 4 - n₃ * m ^ 3 + n₂ * m ^ 2 - n₁ * m + n₀) / (2 * m) * (1 / ((l - m + 1) * (l + m))) -
      (-(m + 1) ^ 4 + n₃ * (m + 1) ^ 3 + n₂ * (m + 1) ^ 2 + n₁ * (m + 1) + n₀) / (2 * (m + 1)) * (1 / ((l - m - 1) * (l + m + 2))) := by
  obtain ⟨d, rfl⟩ : ∃ d, l = m + d := ⟨l - m, by ring⟩
  have h1 : d ≠ 0 := by linarith
  have h2 : d - 1 ≠ 0 := by linarith
  have h3 : d + 1 ≠ 0 := by linarith
  have h4 : m + d ≠ 0 := by linarith
  have h5 : m + d + 1 ≠ 0 := by linarith
  have h6 : 2 * m + d ≠ 0 := by linarith
  have h7 : 2 * m + d + 1 ≠ 0 := by linarith
  have h8 : 2 * m + d + 2 ≠ 0 := by linarith
  have h9 : 2 * (m + d) + 1 ≠ 0 := by linarith
  have h10 : m + 1 ≠ 0 := by linarith
  rw [show m + d - m = d by ring, show m + d + m + 1 = 2 * m + d + 1 by ring, show m + d - 1 - m = d - 1 by ring, show m + d + m = 2 * m + d by ring,
    show m + d + 1 - m = d + 1 by ring, show 2 * m + d + 2 = 2 * m + d + 2 from rfl]
  have hm0 := hm.ne'
  have k0 : (1 / (2 * (m + d) * (m + d + 1)) - 1 / (2 * m * (m + 1))) * ((2 * m + 1) / (d * (2 * m + d + 1))) =
      1 / (2 * (m + d) * (2 * (m + d) + 1)) * ((2 * m + 1) / ((d - 1) * (2 * m + d))) + 1 / (2 * (m + d + 1) * (2 * (m + d) + 1)) * ((2 * m + 1) / ((d + 1) * (2 * m + d + 2))) -
      1 / (2 * m) * (1 / ((d + 1) * (2 * m + d))) - 1 / (2 * (m + 1)) * (1 / ((d - 1) * (2 * m + d + 2))) := by field_simp; ring
  have k1 : 0 = 1 / (2 * (2 * (m + d) + 1)) * ((2 * m + 1) / ((d - 1) * (2 * m + d))) - 1 / (2 * (2 * (m + d) + 1)) * ((2 * m + 1) / ((d + 1) * (2 * m + d + 2))) +
      1 / 2 * (1 / ((d + 1) * (2 * m + d))) - 1 / 2 * (1 / ((d - 1) * (2 * m + d + 2))) := by field_simp; ring
  have k2 : (m + d) / (2 * (2 * (m + d) + 1)) * ((2 * m + 1) / ((d - 1) * (2 * m + d))) + (m + d + 1) / (2 * (2 * (m + d) + 1)) * ((2 * m + 1) / ((d + 1) * (2 * m + d + 2))) =
      m / 2 * (1 / ((d + 1) * (2 * m + d))) + (m + 1) / 2 * (1 / ((d - 1) * (2 * m + d + 2))) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have k3 : (m + d) ^ 2 / (2 * (2 * (m + d) + 1)) * ((2 * m + 1) / ((d - 1) * (2 * m + d))) + m ^ 2 / 2 * (1 / ((d + 1) * (2 * m + d))) =
      (m + d + 1) ^ 2 / (2 * (2 * (m + d) + 1)) * ((2 * m + 1) / ((d + 1) * (2 * m + d + 2))) + (m + 1) ^ 2 / 2 * (1 / ((d - 1) * (2 * m + d + 2))) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have k5 : (-((m + d) * (m + d + 1)) / 2 + m * (m + 1) / 2) * ((2 * m + 1) / (d * (2 * m + d + 1))) = -((2 * m + 1) / 2) := by
    rw [show -((m + d) * (m + d + 1)) / 2 + m * (m + 1) / 2 = -(d * (2 * m + d + 1)) / 2 by ring, div_mul_div_comm, ← neg_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have k4 : (m + d) ^ 3 / (2 * (2 * (m + d) + 1)) * ((2 * m + 1) / ((d - 1) * (2 * m + d))) + (m + d + 1) ^ 3 / (2 * (2 * (m + d) + 1)) * ((2 * m + 1) / ((d + 1) * (2 * m + d + 2))) =
      m ^ 3 / 2 * (1 / ((d + 1) * (2 * m + d))) + (m + 1) ^ 3 / 2 * (1 / ((d - 1) * (2 * m + d + 2))) + (2 * m + 1) / 2 := by
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_add_div _ _ (by positivity) (by positivity), div_add_div _ _ (by positivity) (by positivity),
      div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
    ring
  have s1 : ∀ x e : ℝ, x ≠ 0 → e ≠ 0 → ∀ a b c : ℝ, (-x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + n₀) / (2 * x * e) = -(x ^ 3 / (2 * e)) + a * (x ^ 2 / (2 * e)) + b * (x / (2 * e)) + c * (1 / (2 * e)) + n₀ * (1 / (2 * x * e)) :=
    fun x e hx he a b c => by field_simp
  have t1 := s1 (m + d) (2 * (m + d) + 1) h4 h9 n₃ n₂ n₁
  have t2 := s1 (m + d + 1) (2 * (m + d) + 1) h5 h9 (-n₃) n₂ (-n₁)
  have t3 := s1 m 1 hm0 one_ne_zero (-n₃) n₂ (-n₁)
  have t4 := s1 (m + 1) 1 h10 one_ne_zero n₃ n₂ n₁
  rw [t1, show (-(m + d + 1) ^ 4 - n₃ * (m + d + 1) ^ 3 + n₂ * (m + d + 1) ^ 2 - n₁ * (m + d + 1) + n₀) / (2 * (m + d + 1) * (2 * (m + d) + 1)) = _ from (by ring : _ = _).trans t2,
    show (-m ^ 4 - n₃ * m ^ 3 + n₂ * m ^ 2 - n₁ * m + n₀) / (2 * m) = _ from (by ring : _ = _).trans t3,
    show (-(m + 1) ^ 4 + n₃ * (m + 1) ^ 3 + n₂ * (m + 1) ^ 2 + n₁ * (m + 1) + n₀) / (2 * (m + 1)) = _ from (by ring : _ = _).trans t4]
  linear_combination n₀ * k0 + n₁ * k1 - n₂ * k2 - n₃ * k3 + k5 + k4

/-- The rational identity behind the induction. -/
lemma kernel_core {l m : ℝ} (hm : D.al ≤ m) (hl : m + 2 ≤ l) :
    (D.vd l - D.vd m) * ((2 * m + 1) / ((l - m) * (l + m + 1))) = D.ca l * ((l + D.al) / (l - D.al)) * ((2 * m + 1) / ((l - 1 - m) * (l + m))) +
      D.cb l * ((l + 1 - D.al) / (l + 1 + D.al)) * ((2 * m + 1) / ((l + 1 - m) * (l + m + 2))) -
      (m - D.al) * (m + D.be) * (D.A - m) * (D.C + m) / (2 * m) * (1 / ((l - m + 1) * (l + m))) -
      D.ca (m + 1) * ((m + 1 + D.al) / (m + 1 - D.al)) * ((2 * m + 3) / ((l - m - 1) * (l + m + 2))) := by
  have ha := D.al_nonneg
  have a1 : l - D.al ≠ 0 := by linarith
  have a2 : l + 1 + D.al ≠ 0 := by linarith
  have a4 : m + 1 - D.al ≠ 0 := by linarith
  have c1 : D.ca l * ((l + D.al) / (l - D.al)) = (l + D.al) * (l - D.be) * (D.A + l) * (D.C - l) / (2 * l * (2 * l + 1)) := by unfold ca; field_simp
  have c2 : D.cb l * ((l + 1 - D.al) / (l + 1 + D.al)) = (l + 1 - D.al) * (l + 1 + D.be) * (D.A - l - 1) * (D.C + l + 1) / (2 * (l + 1) * (2 * l + 1)) := by unfold cb; field_simp
  have c4 : D.ca (m + 1) * ((m + 1 + D.al) / (m + 1 - D.al)) * ((2 * m + 3) / ((l - m - 1) * (l + m + 2))) =
      (m + 1 + D.al) * (m + 1 - D.be) * (D.A + m + 1) * (D.C - m - 1) / (2 * (m + 1)) * (1 / ((l - m - 1) * (l + m + 2))) := by
    have b1 : 2 * m + 3 ≠ 0 := by linarith
    have b2 : (m : ℝ) + 1 ≠ 0 := by linarith
    have : D.ca (m + 1) * ((m + 1 + D.al) / (m + 1 - D.al)) * (2 * m + 3) = (m + 1 + D.al) * (m + 1 - D.be) * (D.A + m + 1) * (D.C - m - 1) / (2 * (m + 1)) := by
      unfold ca
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
      generalize 2 * m + 3 = t at b1
      field_simp; ring
    rw [← this]; ring
  rw [c1, c2, c4]
  rcases (ha.trans hm).eq_or_lt with h0 | h0
  · subst h0
    have e0 : D.al = 0 := le_antisymm hm ha
    have e1 : D.be = 0 := by have := D.hbe; rw [e0] at this; exact abs_nonpos_iff.1 this
    unfold vd
    rw [e0, e1]
    have b1 : l ≠ 0 := by linarith
    have b2 : l + 1 ≠ 0 := by linarith
    have b3 : l - 1 ≠ 0 := by linarith
    have b4 : l + 2 ≠ 0 := by linarith
    have b5 : 2 * l + 1 ≠ 0 := by linarith
    simp only [mul_zero, zero_mul, add_zero, sub_zero, zero_add, zero_div]
    field_simp
    ring
  have q := quartic_identity (l := l) (m := m) h0 hl (-(D.al * D.be * D.A * D.C)) (-(D.al * D.be) * (D.C - D.A) + (D.al - D.be) * D.A * D.C)
    (D.al * D.be + (D.al - D.be) * (D.C - D.A) + D.A * D.C) (-(D.al - D.be) + (D.C - D.A))
  unfold vd
  linear_combination q

/-- The kernel as a product. -/
lemma ker_eq (i j : ℕ) : D.ker W i j = D.R j / (W j * D.R i) * ((2 * D.ell j + 1) / ((D.ell i - D.ell j) * (D.ell i + D.ell j + 1))) := by
  unfold ker; rw [div_mul_div_comm]; ring

lemma ker_step (hW : D.Weight W) {i j : ℕ} (hij : j + 2 ≤ i) (hi : i < D.n) :
    D.cb (D.ell j) * D.ker W i (j + 1) = D.vd (D.ell j) * D.ker W i j - D.vd (D.ell i) * D.ker W i j + D.ca (D.ell i) * D.ker W (i - 1) j +
      D.cb (D.ell i) * D.ker W (i + 1) j - (if j = 0 then 0 else D.ca (D.ell j) * D.ker W i (j - 1)) := by
  have ha := D.al_nonneg
  have hl : D.ell j + 2 ≤ D.ell i := by unfold ell; have : (j : ℝ) + 2 ≤ i := by exact_mod_cast hij
                                        linarith
  have hm : D.al ≤ D.ell j := le_add_of_nonneg_right j.cast_nonneg
  have key := D.kernel_core hm hl
  have Wj := hW.pos j (by omega)
  have Wj1 := hW.pos (j + 1) (by omega)
  have st := hW.step j (by omega)
  have Rj := D.R_pos j
  have Ri := D.R_pos i
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have Ri' := D.R_pos i
  have x1 : D.R (i + 1) = D.R i * ((D.ell (i + 1) + D.al) / (D.ell (i + 1) - D.al)) := D.R_succ i
  have x2 : D.R (i + 1 + 1) = D.R (i + 1) * ((D.ell (i + 1) + 1 + D.al) / (D.ell (i + 1) + 1 - D.al)) := by rw [← ell_succ]; exact D.R_succ (i + 1)
  have x3 : D.R (j + 1) = D.R j * ((D.ell j + 1 + D.al) / (D.ell j + 1 - D.al)) := by rw [← ell_succ]; exact D.R_succ j
  set l := D.ell (i + 1) with hldef
  set m := D.ell j with hmdef
  have y1 : D.R i = D.R (i + 1) / ((l + D.al) / (l - D.al)) := by
    exact eq_div_of_mul_eq (div_pos (by linarith) (by linarith)).ne' x1.symm
  have t1 : D.ca l * D.ker W i j = D.R j / (W j * D.R (i + 1)) * (D.ca l * ((l + D.al) / (l - D.al)) * ((2 * m + 1) / ((l - 1 - m) * (l + m)))) := by
    rw [ker_eq, show D.ell i = l - 1 by rw [hldef, ell_succ]; ring, y1, ← hmdef, show l - 1 + m + 1 = l + m by ring]
    have : (l + D.al) / (l - D.al) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    generalize (l + D.al) / (l - D.al) = q at this
    generalize (2 * m + 1) / ((l - 1 - m) * (l + m)) = w
    field_simp
  have t2 : D.cb l * D.ker W (i + 1 + 1) j = D.R j / (W j * D.R (i + 1)) * (D.cb l * ((l + 1 - D.al) / (l + 1 + D.al)) * ((2 * m + 1) / ((l + 1 - m) * (l + m + 2)))) := by
    rw [ker_eq, show D.ell (i + 1 + 1) = l + 1 by rw [ell_succ], x2, ← hmdef, show l + 1 + m + 1 = l + m + 2 by ring, ← inv_div (l + 1 + D.al)]
    have : (l + 1 + D.al) / (l + 1 - D.al) ≠ 0 := (div_pos (by linarith) (by linarith)).ne'
    generalize (l + 1 + D.al) / (l + 1 - D.al) = q at this
    generalize (2 * m + 1) / ((l + 1 - m) * (l + m + 2)) = w
    field_simp
  have t3 : D.cb m * D.ker W (i + 1) (j + 1) = D.R j / (W j * D.R (i + 1)) * (D.ca (m + 1) * ((m + 1 + D.al) / (m + 1 - D.al)) * ((2 * m + 3) / ((l - m - 1) * (l + m + 2)))) := by
    have st' : D.cb m = W (j + 1) * D.ca (m + 1) / W j := by rw [eq_div_iff Wj.ne', hmdef, ← ell_succ, st]; ring
    rw [ker_eq, ell_succ, ← hldef, ← hmdef, x3, st', show l + (m + 1) + 1 = l + m + 2 by ring, show 2 * (m + 1) + 1 = 2 * m + 3 by ring, show l - (m + 1) = l - m - 1 by ring]
    field_simp
  have t4 : (if j = 0 then 0 else D.ca m * D.ker W (i + 1) (j - 1)) =
      D.R j / (W j * D.R (i + 1)) * ((m - D.al) * (m + D.be) * (D.A - m) * (D.C + m) / (2 * m) * (1 / ((l - m + 1) * (l + m)))) := by
    split_ifs with h
    · subst h; rw [show m = D.al by simp [hmdef, ell]]; simp
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have Wj' := hW.pos j (by omega)
      have st'' := hW.step j (by omega)
      have hm' : D.al + 1 ≤ m := by rw [hmdef]; unfold ell; push_cast; linarith [j.cast_nonneg (α := ℝ)]
      have st' : D.ca m = W j * D.cb (m - 1) / W (j + 1) := by rw [eq_div_iff Wj.ne', show m - 1 = D.ell j by rw [hmdef, ell_succ]; ring, ← st'']; ring
      have x4 : D.R (j + 1) = D.R j * ((m + D.al) / (m - D.al)) := D.R_succ j
      have b1 : 2 * m - 1 ≠ 0 := by linarith
      have b2 : (m : ℝ) ≠ 0 := by linarith
      have b3 : m - D.al ≠ 0 := by linarith
      have b4 : m + D.al ≠ 0 := by linarith
      have c3 : D.cb (m - 1) * (2 * m - 1) = (m + D.al) * (m + D.be) * (D.A - m) * (D.C + m) / (2 * m) := by
        unfold cb
        rw [show m - 1 + 1 = m by ring, show 2 * (m - 1) + 1 = 2 * m - 1 by ring, show D.A - (m - 1) - 1 = D.A - m by ring, show D.C + (m - 1) + 1 = D.C + m by ring]
        generalize 2 * m - 1 = t at b1
        field_simp
      have c5 : D.ca m * D.ker W (i + 1) (j + 1 - 1) = D.R j / (W (j + 1) * D.R (i + 1)) * (D.cb (m - 1) * (2 * m - 1)) * (1 / ((l - m + 1) * (l + m))) := by
        rw [Nat.add_sub_cancel, ker_eq, ← hldef, show D.ell j = m - 1 by rw [hmdef, ell_succ]; ring, st', show 2 * (m - 1) + 1 = 2 * m - 1 by ring, show l - (m - 1) = l - m + 1 by ring,
          show l + (m - 1) + 1 = l + m by ring]
        field_simp
      rw [c5, c3, x4]
      generalize 1 / ((l - m + 1) * (l + m)) = t
      field_simp
  rw [Nat.add_sub_cancel, t1, t2, t3, t4, ker_eq (D := D) (W := W) (i + 1) j, ← hldef, ← hmdef]
  linear_combination D.R j / (W j * D.R (i + 1)) * key

/-- **The kernel** of `Ψ_m(k)` in the basis of the first pair spin. -/
theorem kernel (h : D.Sys W P) : ∀ j i : ℕ, j < i → i < D.n → D.ent P D.psm i j = -D.ker W i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro i hji hi
    rcases j with - | j
    · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact ent_first h hi
    have hc := ent_comm h D.psm hi (show j < D.n by omega)
    have hcb := D.cb_pos (i := j) (by omega)
    have st := ker_step h.weight (show j + 2 ≤ i by omega) hi
    unfold opV at hc
    beta_reduce at hc
    rw [ih j (by omega) i (by omega) hi, ih j (by omega) (i - 1) (by omega) (by omega)] at hc
    have e1 : D.cb (D.ell i) * D.ent P D.psm (i + 1) j = -(D.cb (D.ell i) * D.ker W (i + 1) j) := by
      rcases (show i + 1 ≤ D.n from hi).eq_or_lt with e | e
      · rw [D.cb_last e]; ring
      · rw [ih j (by omega) (i + 1) (by omega) e]; ring
    have e2 : D.ca (D.ell j) * D.ent P D.psm i (j - 1) = -(if j = 0 then 0 else D.ca (D.ell j) * D.ker W i (j - 1)) := by
      split_ifs with h0
      · subst h0; rw [D.ca_zero]; ring
      · rw [ih (j - 1) (by omega) i (by omega) hi]; ring
    rw [e1, e2] at hc
    refine mul_left_cancel₀ hcb.ne' ?_
    linear_combination hc + st

end Dat

end PairingMeasurements.Radial

/-
"The Volume Gap at Five-Valent Vertices", Appendix E (`appD_z32.tex`): Lemmas E.5 (CR chains), E.6 (RC
chains) and E.7 (tall chains), assembled from `AppEChains.lean`. The final statements are in `AppE.lean`.
-/
import VolumeGap.AppEChains

namespace VolumeGap

open Matrix Finset

/-- `1/λ_min(DᵀD)` is at most the squared Frobenius norm of a left inverse. -/
lemma inv_lamMin_le_sum {n : ℕ} {D E : Matrix (Fin n) (Fin n) ℝ} (hE : E * D = 1) {R : ℕ → ℝ}
    (hR : ∀ c : Fin n, ∑ k, E c k ^ 2 ≤ R c) : 1 / lamMin (Dᵀ * D) ≤ ∑ c ∈ range n, R c := by
  rw [← Fin.sum_univ_eq_sum_range]
  refine inv_lamMin_le_of_form (sum_nonneg fun c _ => (sum_nonneg fun k _ => sq_nonneg _).trans (hR c)) fun x => ?_
  rw [sum_mul]
  exact sum_le_sum fun c _ => (form_of_left_inverse hE x c).trans
    (mul_le_mul_of_nonneg_right (hR c) (sum_nonneg fun i _ => sq_nonneg _))

lemma sum_triangle (f : ℕ → ℝ) (m : ℕ) :
    ∑ c ∈ range m, ∑ i ∈ range (c + 1), f i = ∑ i ∈ range m, ((m : ℝ) - i) * f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ _ m, sum_range_succ _ m, ← add_assoc, ← sum_add_distrib]
    congr 1
    · exact sum_congr rfl fun i _ => by push_cast; ring
    · push_cast; ring

lemma sum_triangle' (f : ℕ → ℝ) (m : ℕ) :
    ∑ c ∈ range m, ∑ i ∈ Ico (c + 1) (m + 1), f i = ∑ i ∈ Ico 1 (m + 1), (i : ℝ) * f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ m + 1), ← ih, sum_range_succ, Nat.Ico_succ_singleton, sum_singleton]
    have : ∀ c ∈ range m, ∑ i ∈ Ico (c + 1) (m + 1 + 1), f i = ∑ i ∈ Ico (c + 1) (m + 1), f i + f (m + 1) :=
      fun c hc => sum_Ico_succ_top (by have := mem_range.1 hc; omega) f
    rw [sum_congr rfl this, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring

/-- **Lemma E.5**, count form. -/
theorem crChain_count {n : ℕ} {q p : ℕ → ℝ} (hq : ∀ b < n, 0 < q b)
    (hr : ∀ t, t + 1 < n → p t ^ 2 / q (t + 1) ^ 2 ≤ 1) (c : Fin n) :
    ∑ k, (crChain n q p)⁻¹ c k ^ 2 ≤ ((n : ℝ) - (c : ℕ)) / q c ^ 2 := by
  rw [crChain_inv fun b hb => (hq b hb).ne']
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => crInv q p c k ^ 2) n]
  have h : ∀ k ∈ range n, crInv q p c k ^ 2 ≤ if (c : ℕ) ≤ k then (q c ^ 2)⁻¹ else 0 := fun k hk => by
    split_ifs with hck
    · rw [crInv_sq hq hck (mem_range.1 hk)]
      refine mul_le_of_le_one_right (by positivity) (prod_le_one₀ (fun t _ => by positivity) fun t ht => ?_)
      exact hr t (by have := mem_Ico.1 ht; have := mem_range.1 hk; omega)
    · simp [crInv, hck]
  refine (sum_le_sum h).trans (le_of_eq ?_)
  rw [← sum_filter, sum_const, nsmul_eq_mul, show (range n).filter (fun k => (c : ℕ) ≤ k) = Ico (c : ℕ) n by
    ext k; simp only [mem_filter, mem_range, mem_Ico]; omega, Nat.card_Ico, Nat.cast_sub c.2.le]
  rfl

theorem crChain_forward {n : ℕ} {q p ℓ Φ : ℕ → ℝ} (hq : ∀ b < n, 0 < q b) (hℓ : ∀ b < n, 0 < ℓ b)
    (hℓq : ∀ b < n, ℓ b ≤ q b ^ 2) (h0 : 0 < n → Φ 0 = 1 / ℓ 0)
    (h : ∀ k, k + 1 < n → Φ (k + 1) = (p k ^ 2 * Φ k + 1) / ℓ (k + 1)) (k : Fin n) :
    ∑ c, (crChain n q p)⁻¹ c k ^ 2 ≤ Φ k := by
  rw [crChain_inv fun b hb => (hq b hb).ne', crBound_forward h0 h k.2]
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun c => crInv q p c k ^ 2) n]
  refine (sum_le_sum fun c _ => crInv_sq_le_bound hq hℓ hℓq k.2).trans (le_of_eq ?_)
  refine (sum_subset (range_subset_range.2 k.2) fun c _ hc => ?_).symm
  rw [crBound, ite_eq_right (by simpa using hc)]

theorem crChain_backward {n : ℕ} {q p ℓ R : ℕ → ℝ} (hq : ∀ b < n, 0 < q b) (hℓ : ∀ b < n, 0 < ℓ b)
    (hℓq : ∀ b < n, ℓ b ≤ q b ^ 2) (h0 : R n = 0)
    (h : ∀ c < n, R c = (1 + p c ^ 2 * R (c + 1)) / ℓ c) (c : Fin n) :
    ∑ k, (crChain n q p)⁻¹ c k ^ 2 ≤ R c := by
  rw [crChain_inv fun b hb => (hq b hb).ne', crBound_backward h0 h c.2.le]
  simp only [Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => crInv q p c k ^ 2) n]
  refine (sum_le_sum fun k hk => crInv_sq_le_bound hq hℓ hℓq (mem_range.1 hk)).trans (le_of_eq ?_)
  refine (sum_subset (fun k hk => mem_range.2 (mem_Ico.1 hk).2) fun k hk hk' => ?_).symm
  rw [crBound, ite_eq_right fun h => hk' (mem_Ico.2 ⟨h, mem_range.1 hk⟩)]

theorem crChain_forward_total {n : ℕ} {q p ℓ Φ : ℕ → ℝ} (hq : ∀ b < n, 0 < q b) (hℓ : ∀ b < n, 0 < ℓ b)
    (hℓq : ∀ b < n, ℓ b ≤ q b ^ 2) (h0 : 0 < n → Φ 0 = 1 / ℓ 0)
    (h : ∀ k, k + 1 < n → Φ (k + 1) = (p k ^ 2 * Φ k + 1) / ℓ (k + 1)) :
    1 / lamMin ((crChain n q p)ᵀ * crChain n q p) ≤ ∑ k ∈ range n, Φ k := by
  have hE := crChain_inv_mul (n := n) (p := p) fun b hb => (hq b hb).ne'
  have hc := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin n))) => crChain_forward hq hℓ hℓq h0 h k
  rw [sum_comm, Fin.sum_univ_eq_sum_range Φ] at hc
  refine le_trans (inv_lamMin_le_of_form (sum_nonneg fun c _ => sum_nonneg fun k _ => sq_nonneg _) fun x => ?_) hc
  rw [sum_mul]
  exact sum_le_sum fun c _ => form_of_left_inverse hE x c

/-! ### RC chains -/

lemma rcChain_eq_transpose (n : ℕ) (q p : ℕ → ℝ) :
    rcChain n q p = (crChain n p fun i => q (i + 1))ᵀ := by
  ext i j
  simp only [rcChain, crChain, transpose_apply]
  by_cases h : (j : ℕ) = i
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    split_ifs with h1
    · rw [h1]
    · rfl

lemma rcChain_inv_apply (n : ℕ) (q p : ℕ → ℝ) (c i : Fin n) :
    (rcChain n q p)⁻¹ c i = (crChain n p fun i => q (i + 1))⁻¹ i c := by
  rw [rcChain_eq_transpose, ← transpose_nonsing_inv]; rfl

lemma rcChain_inv_mul {n : ℕ} {q p : ℕ → ℝ} (hp : ∀ i < n, p i ≠ 0) :
    (rcChain n q p)⁻¹ * rcChain n q p = 1 := by
  rw [rcChain_eq_transpose, ← transpose_nonsing_inv, ← transpose_mul, crChain_inv hp, crChain_mul_inv hp,
    transpose_one]

theorem rcChain_inv_abs {n : ℕ} {q p : ℕ → ℝ} (hp : ∀ i < n, 0 < p i) (hq : ∀ t, 1 ≤ t → t < n → 0 < q t)
    {c i : Fin n} (h : i ≤ c) :
    |(rcChain n q p)⁻¹ c i| = (p i)⁻¹ * ∏ t ∈ Ico ((i : ℕ) + 1) (c + 1), q t / p t := by
  rw [rcChain_inv_apply, crChain_inv fun b hb => (hp b hb).ne', Matrix.of_apply, crInv_abs hp h c.2,
    ← prod_Ico_add' (fun t => q t / p t) (i : ℕ) c 1]
  congr 1
  refine prod_congr rfl fun t ht => ?_
  have := (mem_Ico.1 ht).2
  have := c.2
  rw [← div_pow, Real.sqrt_sq (div_nonneg (hq _ (by omega) (by omega)).le (hp _ (by omega)).le)]

theorem rcChain_row {n : ℕ} {q p : ℕ → ℝ} (hp : ∀ i < n, 0 < p i) (hq : ∀ t, 1 ≤ t → t < n → 0 < q t)
    (hr : ∀ t, 1 ≤ t → t < n → 1 ≤ p t ^ 2 / q t ^ 2) (c : Fin n) :
    ∑ i, (rcChain n q p)⁻¹ c i ^ 2 ≤ ∑ i ∈ range (c + 1), 1 / p i ^ 2 := by
  have h : ∀ i : Fin n, (rcChain n q p)⁻¹ c i ^ 2 ≤ if (i : ℕ) < c + 1 then 1 / p i ^ 2 else 0 := fun i => by
    split_ifs with hic
    · rw [← sq_abs, rcChain_inv_abs hp hq (show i ≤ c by rw [Fin.le_def]; omega), mul_pow, inv_pow, one_div]
      refine mul_le_of_le_one_right (by positivity) (pow_le_one₀ ?_ ?_)
      · refine prod_nonneg fun t ht => ?_
        have := mem_Ico.1 ht
        exact (div_pos (hq t (by omega) (by omega)) (hp t (by omega))).le
      · refine prod_le_one₀ (fun t ht => ?_) fun t ht => ?_ <;> have := mem_Ico.1 ht <;>
          have h1 := hq t (by omega) (by omega) <;> have h2 := hp t (by omega)
        · positivity
        · have h3 := hr t (by omega) (by omega)
          rw [one_le_div (by positivity)] at h3
          exact (div_le_one h2).2 ((sq_le_sq₀ h1.le h2.le).1 h3)
    · rw [rcChain_inv_apply, crChain_inv fun b hb => (hp b hb).ne', Matrix.of_apply, crInv, ite_eq_right (by omega)]
      simp
  refine (sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < (c : ℕ) + 1 then 1 / p i ^ 2 else 0) n, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  have := c.2
  simp only [mem_filter, mem_range]; omega

theorem rcChain_total {n : ℕ} {q p : ℕ → ℝ} (hp : ∀ i < n, 0 < p i) (hq : ∀ t, 1 ≤ t → t < n → 0 < q t)
    (hr : ∀ t, 1 ≤ t → t < n → 1 ≤ p t ^ 2 / q t ^ 2) :
    1 / lamMin ((rcChain n q p)ᵀ * rcChain n q p) ≤ ∑ i ∈ range n, ((n : ℝ) - i) / p i ^ 2 := by
  refine (inv_lamMin_le_sum (rcChain_inv_mul fun i hi => (hp i hi).ne')
    (R := fun c => ∑ i ∈ range (c + 1), 1 / p i ^ 2) (rcChain_row hp hq hr)).trans (le_of_eq ?_)
  rw [sum_triangle]
  exact sum_congr rfl fun i _ => by ring

/-! ### Tall chains -/

/-- Solving a chain from below: the ratios `q/p` are at most one. -/
lemma solve_up {q p X y : ℕ → ℝ} {j : ℕ} (hX : X 0 = 0) (hy : ∀ i < j, y i = q i * X i + p i * X (i + 1))
    (hp : ∀ i < j, 0 < p i) (hq : ∀ i, 1 ≤ i → i < j → 0 < q i ∧ q i ≤ p i) {c : ℕ} (hc : c ≤ j) :
    |X c| ≤ ∑ i ∈ range c, |y i| * (1 / p i) := by
  induction c with
  | zero => simp [hX]
  | succ c ih =>
    have h1 := hp c hc
    have h2 := ih (by omega)
    rw [sum_range_succ]
    have e : X (c + 1) = y c * (1 / p c) - q c * X c * (1 / p c) := by
      rw [hy c hc]; field_simp; ring
    have h3 : |q c * X c * (1 / p c)| ≤ |X c| := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h, hX]; simp
      · obtain ⟨h4, h5⟩ := hq c h hc
        rw [abs_mul, abs_mul, abs_of_pos h4, abs_of_pos (one_div_pos.2 h1), mul_one_div, div_le_iff₀ h1, mul_comm]
        exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
    have h6 : |y c * (1 / p c)| = |y c| * (1 / p c) := by rw [abs_mul, abs_of_pos (one_div_pos.2 h1)]
    rw [e]
    have := abs_sub (y c * (1 / p c)) (q c * X c * (1 / p c))
    linarith

/-- Solving a chain from above: the ratios `p/q` are at most one. -/
lemma solve_down {q p X y : ℕ → ℝ} {j m : ℕ} (hX : X (m + 1) = 0)
    (hy : ∀ i, j < i → i ≤ m → y i = q i * X i + p i * X (i + 1))
    (hq : ∀ i, j < i → i ≤ m → 0 < q i) (hp : ∀ i, j < i → i < m → 0 < p i ∧ p i ≤ q i) {c : ℕ} (hc : j < c)
    (hcm : c ≤ m + 1) : |X c| ≤ ∑ i ∈ Ico c (m + 1), |y i| * (1 / q i) := by
  induction hd : m + 1 - c generalizing c with
  | zero => obtain rfl : c = m + 1 := by omega
            simp [hX]
  | succ d ih =>
    have h1 := hq c hc (by omega)
    have h2 := ih (c := c + 1) (by omega) (by omega) (by omega)
    rw [sum_eq_sum_Ico_succ_bot (by omega)]
    have e : X c = y c * (1 / q c) - p c * X (c + 1) * (1 / q c) := by
      rw [hy c hc (by omega)]; field_simp; ring
    have h3 : |p c * X (c + 1) * (1 / q c)| ≤ |X (c + 1)| := by
      rcases (show c = m ∨ c < m by omega) with h | h
      · rw [h, hX]; simp
      · obtain ⟨h4, h5⟩ := hp c hc h
        rw [abs_mul, abs_mul, abs_of_pos h4, abs_of_pos (one_div_pos.2 h1), mul_one_div, div_le_iff₀ h1, mul_comm]
        exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
    have h6 : |y c * (1 / q c)| = |y c| * (1 / q c) := by rw [abs_mul, abs_of_pos (one_div_pos.2 h1)]
    rw [e]
    have := abs_sub (y c * (1 / q c)) (p c * X (c + 1) * (1 / q c))
    linarith

lemma sq_le_of_abs_le {s t : Finset ℕ} (hst : s ⊆ t) {z : ℝ} {y a : ℕ → ℝ} (h : |z| ≤ ∑ i ∈ s, |y i| * a i) :
    z ^ 2 ≤ (∑ i ∈ s, a i ^ 2) * ∑ i ∈ t, y i ^ 2 := by
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h 2).trans ((sum_mul_sq_le_sq_mul_sq s (fun i => |y i|) a).trans ?_)
  simp only [sq_abs]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hst fun i _ _ => sq_nonneg _)
    (sum_nonneg fun i _ => sq_nonneg _)

theorem tallChain_form {m : ℕ} {q p : ℕ → ℝ} (hp : ∀ i < m, 0 < p i) (hq : ∀ i, 1 ≤ i → i ≤ m → 0 < q i)
    (hr : ∀ s t, 1 ≤ s → s < t → t < m → p t ^ 2 / q t ^ 2 ≤ p s ^ 2 / q s ^ 2) (x : Fin m → ℝ) :
    ∑ c, x c ^ 2 ≤ (∑ i ∈ range m, ((m : ℝ) - i) / p i ^ 2 + ∑ i ∈ Ico 1 (m + 1), (i : ℝ) / q i ^ 2) *
      ∑ i, (tallChain m q p *ᵥ x) i ^ 2 := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp
  -- the vector and its image, as functions of the paper's index minus `lo`
  let X : ℕ → ℝ := fun c => if h : 1 ≤ c ∧ c ≤ m then x ⟨c - 1, by omega⟩ else 0
  let y : ℕ → ℝ := fun i => q i * X i + p i * X (i + 1)
  have hX0 : X 0 = 0 := by simp [X]
  have hXm : X (m + 1) = 0 := by simp [X]
  have hXx : ∀ c : Fin m, X (c + 1) = x c := fun c => by
    simp only [X]
    rw [dite_eq_left ⟨by omega, by omega⟩]; rfl
  have hDx : ∀ i : Fin (m + 1), (tallChain m q p *ᵥ x) i = y i := by
    intro i
    change ∑ j, tallChain m q p i j * x j = _
    simp only [← hXx, tallChain, y]
    rw [Fin.sum_univ_eq_sum_range (fun j => (if j = (i : ℕ) then p i else if (i : ℕ) = j + 1 then q i else 0) *
      X (j + 1)) m]
    have e : ∀ j, (if j = (i : ℕ) then p i else if (i : ℕ) = j + 1 then q i else 0) * X (j + 1) =
        (if j = (i : ℕ) then p i * X (j + 1) else 0) + (if (i : ℕ) = j + 1 then q i * X (j + 1) else 0) := fun j => by
      split_ifs <;> first | omega | ring
    simp only [e, sum_add_distrib, sum_ite_eq', mem_range]
    have e2 : ∑ j ∈ range m, (if (i : ℕ) = j + 1 then q i * X (j + 1) else 0) = q i * X i := by
      rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
      · rw [h, hX0, mul_zero]
        exact sum_eq_zero fun j _ => ite_eq_right (by omega)
      · rw [sum_eq_single ((i : ℕ) - 1) (fun j _ hj => ite_eq_right (by omega))
          (fun h' => absurd (mem_range.2 (by have := i.2; omega)) h'), ite_eq_left (by omega), Nat.sub_add_cancel h]
    rw [e2, add_comm]
    congr 1
    split_ifs with h
    · rfl
    · have : (i : ℕ) = m := by have := i.2; omega
      rw [this, hXm, mul_zero]
  have hY : ∑ i, (tallChain m q p *ᵥ x) i ^ 2 = ∑ i ∈ range (m + 1), y i ^ 2 := by
    simp only [hDx]; exact Fin.sum_univ_eq_sum_range (fun i => y i ^ 2) _
  -- the deleted row
  obtain ⟨j, ⟨hj1, hjm, hj⟩, hmin⟩ : ∃ j, (1 ≤ j ∧ j ≤ m ∧ (j < m → p j ≤ q j)) ∧
      ∀ i, 1 ≤ i → i < j → q i ≤ p i := by
    classical
    have hex : ∃ j, 1 ≤ j ∧ j ≤ m ∧ (j < m → p j ≤ q j) := ⟨m, hm, le_rfl, fun h => absurd h (lt_irrefl _)⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, fun i h1 h2 => ?_⟩
    have h3 := Nat.find_min hex h2
    have h4 := (Nat.find_spec hex).2.1
    by_contra h5
    exact h3 ⟨h1, by omega, fun _ => (not_le.1 h5).le⟩
  have hup : ∀ i, j < i → i < m → 0 < p i ∧ p i ≤ q i := fun i h1 h2 => by
    have a1 := hp i h2
    have a2 := hq i (by omega) h2.le
    have a3 := hq j hj1 hjm
    have a4 := hp j (by omega)
    have h3 := hr j i hj1 h1 h2
    have h4 : p j ^ 2 / q j ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (pow_le_pow_left₀ a4.le (hj (by omega)) 2)
    exact ⟨a1, (sq_le_sq₀ a1.le a2.le).1 ((div_le_one (by positivity)).1 (h3.trans h4))⟩
  have key : ∀ c ∈ range m, X (c + 1) ^ 2 ≤ (∑ i ∈ range (c + 1), 1 / p i ^ 2 + ∑ i ∈ Ico (c + 1) (m + 1), 1 / q i ^ 2) *
      ∑ i ∈ range (m + 1), y i ^ 2 := by
    intro c hc
    have hc := mem_range.1 hc
    have n1 : 0 ≤ ∑ i ∈ range (c + 1), 1 / p i ^ 2 := sum_nonneg fun i _ => by positivity
    have n2 : 0 ≤ ∑ i ∈ Ico (c + 1) (m + 1), 1 / q i ^ 2 := sum_nonneg fun i _ => by positivity
    have n3 : 0 ≤ ∑ i ∈ range (m + 1), y i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    rcases le_or_gt (c + 1) j with h | h
    · have h1 := solve_up (y := y) hX0 (fun i _ => rfl) (fun i hi => hp i (by omega))
        (fun i h1 h2 => ⟨hq i h1 (by omega), hmin i h1 h2⟩) h
      have h2 := sq_le_of_abs_le (t := range (m + 1)) (range_subset_range.2 (by omega)) h1
      simp only [div_pow, one_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) n3)
    · have h1 := solve_down (y := y) hXm (fun i _ _ => rfl) (fun i h1 h2 => hq i (by omega) h2) hup h (by omega)
      have h2 := sq_le_of_abs_le (t := range (m + 1)) (fun i hi => mem_range.2 (mem_Ico.1 hi).2) h1
      simp only [div_pow, one_pow] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) n3)
  rw [hY]
  calc ∑ c, x c ^ 2 = ∑ c ∈ range m, X (c + 1) ^ 2 := by
        simp only [← hXx]; exact Fin.sum_univ_eq_sum_range (fun c => X (c + 1) ^ 2) m
    _ ≤ _ := sum_le_sum key
    _ = _ := by
        rw [← sum_mul, sum_add_distrib, sum_triangle, sum_triangle']
        congr 2 <;> exact sum_congr rfl fun i _ => by ring

theorem tallChain_total {m : ℕ} {q p : ℕ → ℝ} (hp : ∀ i < m, 0 < p i) (hq : ∀ i, 1 ≤ i → i ≤ m → 0 < q i)
    (hr : ∀ s t, 1 ≤ s → s < t → t < m → p t ^ 2 / q t ^ 2 ≤ p s ^ 2 / q s ^ 2) :
    1 / lamMin ((tallChain m q p)ᵀ * tallChain m q p) ≤
      ∑ i ∈ range m, ((m : ℝ) - i) / p i ^ 2 + ∑ i ∈ Ico 1 (m + 1), (i : ℝ) / q i ^ 2 := by
  refine inv_lamMin_le_of_form (add_nonneg (sum_nonneg fun i hi => ?_) (sum_nonneg fun i _ => by positivity))
    (tallChain_form hp hq hr)
  have : (i : ℝ) ≤ m := by exact_mod_cast (mem_range.1 hi).le
  exact div_nonneg (by linarith) (sq_nonneg _)

end VolumeGap

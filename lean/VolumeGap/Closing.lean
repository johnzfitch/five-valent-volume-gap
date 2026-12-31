/-
"The Volume Gap at Five-Valent Vertices": Proposition 5.2 (the chain) and Theorem 5.3 = Theorem 1.2
(the gap closes for unequal weights), for the matrix of Proposition 4.4.

With `N = 2j` the spins `(1/2; j - 1/2, j; j, j)` are the doubled spins `(1; N - 1, N; N, N)`.
-/
import VolumeGap.HalfChain
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Group.Tannery

namespace VolumeGap

open Matrix Finset Module.End Filter Topology

/-! ### FROZEN definitions and statements -/

/-- `D_l = |β| l √((N + 1)² - l²)` of Proposition 5.2. -/
noncomputable def closingD (β : ℝ) (N l : ℕ) : ℝ := |β| * (l * √(((N : ℝ) + 1) ^ 2 - (l : ℝ) ^ 2))

/-- `X_l = |α| √((N - l)(N + l + 1) l (l + 1))` of Proposition 5.2. -/
noncomputable def closingX (α : ℝ) (N l : ℕ) : ℝ :=
  |α| * √(((N : ℝ) - l) * (N + l + 1) * (l * (l + 1)))

/-- The links `D_1, X_1, D_2, …, X_{N-1}, D_N` in order: the link `2l - 1` is `D_l`, the link `2l` is
`X_l`. -/
noncomputable def closingLink (α β : ℝ) (N k : ℕ) : ℝ :=
  if Odd k then closingD β N ((k + 1) / 2) else closingX α N (k / 2)

/-- The matrix of `i A_{α,β}` at the spins `(1/2; j - 1/2, j; j, j)`, `N = 2j`. -/
noncomputable def closingMatrix (α β : ℝ) (N : ℕ) :
    Matrix (gridSite 1 (N - 1) N N N) (gridSite 1 (N - 1) N N N) ℝ := gridMatrix α β 1 (N - 1) N N N

/-- The same with the two pairs exchanged: the spins `(1/2; j, j; j - 1/2, j)`. -/
noncomputable def closingMatrix' (α β : ℝ) (N : ℕ) :
    Matrix (gridSite 1 N N (N - 1) N) (gridSite 1 N N (N - 1) N) ℝ := gridMatrix α β 1 N N (N - 1) N

/-- `P_N = 4 N √(2N + 1) 2^{-N}`. -/
noncomputable def closingP (N : ℕ) : ℝ := 4 * N * √(2 * N + 1) * (1 / 2) ^ N

/-! ### The links -/

lemma closingD_pos {β : ℝ} (hβ : β ≠ 0) {N l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ N) :
    0 < closingD β N l := by
  have h1' : (1 : ℝ) ≤ l := by exact_mod_cast h1
  have h2' : (l : ℝ) ≤ N := by exact_mod_cast h2
  have : 0 < ((N : ℝ) + 1) ^ 2 - (l : ℝ) ^ 2 := by nlinarith
  unfold closingD
  positivity

lemma closingX_pos {α : ℝ} (hα : α ≠ 0) {N l : ℕ} (h1 : 1 ≤ l) (h2 : l < N) :
    0 < closingX α N l := by
  have h1' : (1 : ℝ) ≤ l := by exact_mod_cast h1
  have h2' : 0 < (N : ℝ) - l := sub_pos.2 (by exact_mod_cast h2)
  unfold closingX
  positivity

lemma closingLink_odd (α β : ℝ) (N l : ℕ) :
    closingLink α β N (2 * l + 1) = closingD β N (l + 1) := by
  rw [closingLink, ite_eq_left ⟨l, rfl⟩, show (2 * l + 1 + 1) / 2 = l + 1 by omega]

lemma closingLink_even (α β : ℝ) (N l : ℕ) :
    closingLink α β N (2 * l) = closingX α N l := by
  rw [closingLink, ite_eq_right (by simp), show 2 * l / 2 = l by omega]

lemma closingLink_pos {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {N : ℕ} :
    ∀ k, 1 ≤ k → k < 2 * N → 0 < closingLink α β N k := by
  intro k h1 h2
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [closingLink_even]
    exact closingX_pos hα (by omega) (by omega)
  · rw [closingLink_odd]
    exact closingD_pos hβ (by omega) (by omega)

lemma halfPairLink_eq_D (N l : ℕ) :
    halfPairLink N N (2 * l) = l * √(((N : ℝ) + 1) ^ 2 - (l : ℝ) ^ 2) := by
  have h : (((N : ℝ) + N + 2) ^ 2 - ((2 * l : ℕ) : ℝ) ^ 2) *
      (((2 * l : ℕ) : ℝ) ^ 2 - ((N : ℝ) - N) ^ 2) =
      (4 * l : ℝ) ^ 2 * (((N : ℝ) + 1) ^ 2 - (l : ℝ) ^ 2) := by
    push_cast
    ring
  rw [halfPairLink, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

lemma halfPairLink_eq_X {N : ℕ} (hN : 1 ≤ N) (l : ℕ) :
    halfPairLink (N - 1) N (2 * l + 1) = √(((N : ℝ) - l) * (N + l + 1) * (l * (l + 1))) := by
  have h : ((((N - 1 : ℕ) : ℝ) + N + 2) ^ 2 - ((2 * l + 1 : ℕ) : ℝ) ^ 2) *
      (((2 * l + 1 : ℕ) : ℝ) ^ 2 - (((N - 1 : ℕ) : ℝ) - N) ^ 2) =
      (4 : ℝ) ^ 2 * (((N : ℝ) - l) * (N + l + 1) * (l * (l + 1))) := by
    rw [Nat.cast_sub hN]
    push_cast
    ring
  rw [halfPairLink, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  ring

/-- Transport of a Jacobi form along an equality of the number of sites. -/
lemma exists_equiv_jacobi {ι : Type*} {M : Matrix ι ι ℝ} {m n : ℕ} (h : m = n) (e : Fin m ≃ ι)
    {c c' : ℕ → ℝ} (hM : M.submatrix e e = jacobi m c) (hc : ∀ k, c k = c' k) :
    ∃ e : Fin n ≃ ι, M.submatrix e e = jacobi n c' := by
  subst h
  exact ⟨e, by rw [hM, funext hc]⟩

/-- **Proposition 5.2.** At the spins `(1/2; j - 1/2, j; j, j)`, `N = 2j ≥ 1`, the matrix is a
zero-diagonal Jacobi matrix on `2N` sites with the links `D_1, X_1, D_2, …, X_{N-1}, D_N`. -/
theorem closingMatrix_eq_jacobi (α β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ e : Fin (2 * N) ≃ gridSite 1 (N - 1) N N N,
      (closingMatrix α β N).submatrix e e = jacobi (2 * N) (closingLink α β N) := by
  have hpar : (1 + (N - 1) + N + N + N) % 2 = 0 := by omega
  have hlow : halfLow (N - 1) N N N = 1 := by simp only [halfLow, pairLow]; omega
  refine exists_equiv_jacobi (by simp only [halfLow, halfHigh, pairLow, pairHigh]; omega) _
    (halfGrid_eq_jacobi α β hpar) fun k => ?_
  rw [hlow, halfLink]
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [ite_eq_left (by omega), closingLink_even, add_comm 1, halfPairLink_eq_X hN, closingX]
  · rw [ite_eq_right (by omega), closingLink_odd, show 1 + (2 * l + 1) = 2 * (l + 1) by ring,
      halfPairLink_eq_D, closingD]

/-- The second family is the same chain with the weights exchanged. -/
theorem closingMatrix'_eq_jacobi (α β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ e : Fin (2 * N) ≃ gridSite 1 N N (N - 1) N,
      (closingMatrix' α β N).submatrix e e = jacobi (2 * N) (closingLink β α N) := by
  have hpar : (1 + N + N + (N - 1) + N) % 2 = 0 := by omega
  have hlow : halfLow N N (N - 1) N = 1 := by simp only [halfLow, pairLow]; omega
  refine exists_equiv_jacobi (by simp only [halfLow, halfHigh, pairLow, pairHigh]; omega) _
    (halfGrid_eq_jacobi α β hpar) fun k => ?_
  rw [hlow, halfLink]
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [ite_eq_right (by omega), closingLink_even, add_comm 1, halfPairLink_eq_X hN, closingX]
  · rw [ite_eq_left (by omega), closingLink_odd, show 1 + (2 * l + 1) = 2 * (l + 1) by ring,
      halfPairLink_eq_D, closingD]

/-! ### The inverse in closed form -/

lemma closingD_sq (β : ℝ) {N l : ℕ} (h : l ≤ N) :
    closingD β N l ^ 2 = β ^ 2 * ((l : ℝ) ^ 2 * (((N : ℝ) + 1 - l) * (N + 1 + l))) := by
  have h' : (l : ℝ) ≤ N := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rw [closingD, mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by nlinarith)]
  ring

lemma closingX_sq (α : ℝ) {N l : ℕ} (h : l ≤ N) :
    closingX α N l ^ 2 = α ^ 2 * (((N : ℝ) - l) * (N + l + 1) * (l * (l + 1))) := by
  have h' : 0 ≤ (N : ℝ) - l := sub_nonneg.2 (by exact_mod_cast h)
  rw [closingX, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]

/-- The products of Lemma 5.1 telescope for every entry, not only for the corner. -/
lemma chainE_closing_sq {α β : ℝ} (hβ : β ≠ 0) {N : ℕ} (j n : ℕ) (h : j + n < N) :
    chainE (closingLink α β N) (j + n) j ^ 2 =
      ((α / β) ^ 2) ^ n / (β ^ 2 * (((N : ℝ) - j) * (N + j + n + 2) * ((j + n + 1) * (j + 1)))) := by
  induction n with
  | zero =>
    have h' : (0 : ℝ) < (N : ℝ) - j := sub_pos.2 (by exact_mod_cast h)
    rw [Nat.add_zero, chainE_self, closingLink_odd, inv_pow, closingD_sq β (by omega)]
    push_cast
    rw [show (N : ℝ) + 1 - (j + 1) = N - j by ring, pow_zero, one_div]
    congr 1
    ring
  | succ n ih =>
    have h1 : (0 : ℝ) < (N : ℝ) - j := sub_pos.2 (by exact_mod_cast (by omega : j < N))
    have h2 : (0 : ℝ) < (N : ℝ) - (j + n + 1) := sub_pos.2 (by exact_mod_cast h)
    rw [← Nat.add_assoc, chainE_succ _ (by omega), mul_pow, ih (by omega), closingLink_even,
      closingLink_odd, div_pow (closingX α N _), closingD_sq β (by omega),
      closingX_sq α (by omega)]
    push_cast
    rw [show (N : ℝ) + 1 - (j + n + 1 + 1) = N - (j + n + 1) by ring, pow_succ _ n,
      div_pow α β]
    generalize (α ^ 2 / β ^ 2) ^ n = w
    field_simp
    ring

/-- The corner entry. -/
lemma one_div_chainE_corner {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    1 / chainE (closingLink α β N) (N - 1) 0 = |α| * N * √(2 * N + 1) * |β / α| ^ N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hE := chainE_pos (closingLink_pos hα hβ) (Nat.zero_le n) (Nat.lt_succ_self n)
  have h := chainE_closing_sq (α := α) hβ (N := n + 1) 0 n (by omega)
  rw [Nat.zero_add] at h
  rw [Nat.add_sub_cancel]
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [div_pow, h, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs,
    ← pow_mul |β / α|, mul_comm (n + 1) 2, pow_mul, sq_abs]
  have hw : ((α / β) ^ 2) ^ n ≠ 0 := by positivity
  have e : ((β / α) ^ 2) ^ (n + 1) = (β / α) ^ 2 / ((α / β) ^ 2) ^ n := by
    rw [eq_div_iff hw, pow_succ, mul_right_comm, ← mul_pow, ← mul_pow,
      show β / α * (α / β) = 1 by field_simp]
    simp
  rw [e]
  generalize ((α / β) ^ 2) ^ n = w at hw ⊢
  push_cast
  field_simp
  ring

/-! ### Transfer to the matrices -/

/-- Theorem 5.3 (i) for every matrix that is the chain after a renumbering. -/
lemma closing_transfer {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {N : ℕ} (hN : 1 ≤ N) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : ∃ e : Fin (2 * N) ≃ ι, M.submatrix e e = jacobi (2 * N) (closingLink α β N)) :
    Function.Injective M.mulVec ∧ 0 < qmin M ∧
      qmin M ≤ |α| * N * √(2 * N + 1) * |β / α| ^ N := by
  obtain ⟨e, he⟩ := h
  have hc := closingLink_pos hα hβ (N := N)
  have hq : qmin M = qmin (jacobi (2 * N) (closingLink α β N)) := by rw [← he, qmin_submatrix]
  refine ⟨fun x y hxy => ?_, ?_, ?_⟩
  · have hinj : Function.Injective (jacobi (2 * N) (closingLink α β N)).mulVec :=
      injective_jacobi_even (even_two_mul N) fun k hk hk' => (hc k hk'.pos hk).ne'
    have key : ∀ z : ι → ℝ, jacobi (2 * N) (closingLink α β N) *ᵥ (z ∘ e) = (M *ᵥ z) ∘ e := by
      intro z
      funext k
      rw [← he]
      exact e.sum_comp fun j => M (e k) j * z j
    have h2 : x ∘ e = y ∘ e := hinj (by
      simp only [key]
      exact congrArg (· ∘ e) hxy)
    exact e.surjective.injective_comp_right h2
  · rw [hq]
    exact qmin_pos (jacobi_even_ne_zero hN hc) (jacobi_isHermitian _ _)
  · rw [hq, ← one_div_chainE_corner hα hβ hN]
    exact qmin_even_chain_le hc (Nat.zero_le _) (by omega)

/-- **Theorem 5.3 (i)**, the first family: `A` is invertible and
`q_min ≤ |α| N √(2N + 1) |t|^N`, `t = β / α`. The paper has `0 < |t| < 1`; this is not needed. -/
theorem closing_i (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (closingMatrix α β N).mulVec ∧
      qmin (closingMatrix α β N) ≤ |α| * N * √(2 * N + 1) * |β / α| ^ N := by
  have h := closing_transfer hα hβ (by omega) (closingMatrix_eq_jacobi α β (N := N) (by omega))
  exact ⟨h.1, h.2.2⟩

/-- **Theorem 5.3 (i)**, the second family, with the two pairs exchanged:
`q_min ≤ |β| N √(2N + 1) |t|^{-N}`. The paper has `|t| > 1`; this is not needed. -/
theorem closing_i' (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (closingMatrix' α β N).mulVec ∧
      qmin (closingMatrix' α β N) ≤ |β| * N * √(2 * N + 1) * |α / β| ^ N := by
  have h := closing_transfer hβ hα (by omega) (closingMatrix'_eq_jacobi α β (N := N) (by omega))
  exact ⟨h.1, h.2.2⟩

/-- `N √(2N + 1) s^N → 0` for `|s| < 1`. -/
lemma closing_bound_tendsto (A : ℝ) {s : ℝ} (hs : |s| < 1) :
    Tendsto (fun N : ℕ => |A| * N * √(2 * N + 1) * |s| ^ N) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
    (show |(|s|)| < 1 by rwa [abs_abs])).const_mul (2 * |A|)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : √(2 * (N : ℝ) + 1) ≤ 2 * N := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  calc |A| * N * √(2 * N + 1) * |s| ^ N ≤ |A| * N * (2 * N) * |s| ^ N := by gcongr
    _ = 2 * |A| * ((N : ℝ) ^ 2 * |s| ^ N) := by ring

/-- **Theorem 1.2**, the gap closes for `0 < |t| < 1`: `q_min → 0`, and `q_min > 0` along the family. -/
theorem closing_tendsto (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (ht : |β / α| < 1) :
    Tendsto (fun N => qmin (closingMatrix α β N)) atTop (𝓝 0) ∧
      ∀ N, 2 ≤ N → 0 < qmin (closingMatrix α β N) := by
  have key : ∀ N, 2 ≤ N → _ := fun N hN =>
    closing_transfer hα hβ (N := N) (by omega) (closingMatrix_eq_jacobi α β (by omega))
  refine ⟨squeeze_zero' ?_ ?_ (closing_bound_tendsto α ht), fun N hN => (key N hN).2.1⟩
  · filter_upwards [eventually_ge_atTop 2] with N hN using (key N hN).2.1.le
  · filter_upwards [eventually_ge_atTop 2] with N hN using (key N hN).2.2

/-- **Theorem 1.2**, the gap closes for `|t| > 1`. -/
theorem closing_tendsto' (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (ht : 1 < |β / α|) :
    Tendsto (fun N => qmin (closingMatrix' α β N)) atTop (𝓝 0) ∧
      ∀ N, 2 ≤ N → 0 < qmin (closingMatrix' α β N) := by
  have key : ∀ N, 2 ≤ N → _ := fun N hN =>
    closing_transfer hβ hα (N := N) (by omega) (closingMatrix'_eq_jacobi α β (by omega))
  refine ⟨squeeze_zero' ?_ ?_ (closing_bound_tendsto β (s := α / β) (by
    rw [← inv_div, abs_inv]
    exact inv_lt_one_of_one_lt₀ ht)), fun N hN => (key N hN).2.1⟩
  · filter_upwards [eventually_ge_atTop 2] with N hN using (key N hN).2.1.le
  · filter_upwards [eventually_ge_atTop 2] with N hN using (key N hN).2.2

/-! ### The limit

`closingH N a b` is `(P_N E_{ij})²` for the entry at the distances `a = j - 1`, `b = N - i` from the
corner. It converges to `closingLim a b`, a product of a function of `a` and one of `b`. -/

/-- The limit of the squared entries. -/
noncomputable def closingLim (a b : ℕ) : ℝ := (1 / 4) ^ a / (a + 1) * (1 / 4) ^ b

/-- The squared entries `(P_N E_{ij})²`, counted from the corner. -/
noncomputable def closingH (N a b : ℕ) : ℝ :=
  if a + b < N then closingLim a b *
    ((N : ℝ) ^ 2 * (2 * N + 1) / (((N : ℝ) - a) * (2 * N + 1 - b) * (N - b))) else 0

/-- The bound of all the `closingH N`. -/
noncomputable def closingBd (a b : ℕ) : ℝ := (1 / 4) ^ a * (2 * (1 / 2) ^ b)

lemma closingLim_pos (a b : ℕ) : 0 < closingLim a b := by unfold closingLim; positivity

lemma add_one_mul_quarter_pow_le (b : ℕ) : ((b : ℝ) + 1) * (1 / 4) ^ b ≤ (1 / 2) ^ b := by
  have h : (b : ℝ) + 1 ≤ 2 ^ b := by exact_mod_cast Nat.lt_two_pow_self (n := b)
  calc ((b : ℝ) + 1) * (1 / 4) ^ b ≤ 2 ^ b * (1 / 4) ^ b := by gcongr
    _ = (1 / 2) ^ b := by rw [← mul_pow]; norm_num

lemma closingLim_le (a b : ℕ) : closingLim a b ≤ closingBd a b := by
  have h1 : ((1 : ℝ) / 4) ^ a / (a + 1) ≤ (1 / 4) ^ a :=
    div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) a])
  have h2 : ((1 : ℝ) / 4) ^ b ≤ 2 * (1 / 2) ^ b := by
    have : ((1 : ℝ) / 4) ^ b ≤ (1 / 2) ^ b := by gcongr; norm_num
    have h0 : (0 : ℝ) < (1 / 2) ^ b := by positivity
    linarith
  unfold closingLim closingBd
  gcongr

lemma closingH_nonneg (N a b : ℕ) : 0 ≤ closingH N a b := by
  unfold closingH
  split_ifs with h
  · have h1 : 0 < (N : ℝ) - a := sub_pos.2 (by exact_mod_cast (by omega : a < N))
    have h2 : 0 < (N : ℝ) - b := sub_pos.2 (by exact_mod_cast (by omega : b < N))
    have h3 : 0 < 2 * (N : ℝ) + 1 - b := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have := closingLim_pos a b
    positivity
  · exact le_rfl

lemma closingH_le (N a b : ℕ) : closingH N a b ≤ closingBd a b := by
  unfold closingH
  split_ifs with h
  · have ha : (a : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : a + 1 ≤ N)
    have hb : (b : ℝ) + 1 ≤ N := by exact_mod_cast (by omega : b + 1 ≤ N)
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h1 : 0 < (N : ℝ) - a := by linarith
    have h2 : 0 < (N : ℝ) - b := by linarith
    have h3 : 0 < 2 * (N : ℝ) + 1 - b := by linarith
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (N : ℝ) ≤ (a + 1) * (N - a) := by nlinarith
    have e2 : (N : ℝ) ≤ (b + 1) * (N - b) := by nlinarith
    have e3 : 2 * (N : ℝ) + 1 ≤ 2 * (2 * N + 1 - b) := by linarith
    have e : (N : ℝ) ^ 2 * (2 * N + 1) / ((N - a) * (2 * N + 1 - b) * (N - b)) ≤
        (a + 1) * (2 * (b + 1)) := by
      rw [div_le_iff₀ (by positivity)]
      calc (N : ℝ) ^ 2 * (2 * N + 1) = N * N * (2 * N + 1) := by ring
        _ ≤ ((a + 1) * (N - a)) * ((b + 1) * (N - b)) * (2 * (2 * N + 1 - b)) := by gcongr
        _ = _ := by ring
    calc _ ≤ closingLim a b * ((a + 1) * (2 * (b + 1))) :=
          mul_le_mul_of_nonneg_left e (closingLim_pos a b).le
      _ = (1 / 4) ^ a * (2 * ((b + 1) * (1 / 4) ^ b)) := by unfold closingLim; field_simp
      _ ≤ closingBd a b := by
          unfold closingBd
          gcongr
          exact add_one_mul_quarter_pow_le b
  · unfold closingBd
    positivity

lemma closingH_tendsto (a b : ℕ) :
    Tendsto (fun N => closingH N a b) atTop (𝓝 (closingLim a b)) := by
  have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 : Tendsto (fun N : ℕ => closingLim a b * ((2 + 1 / (N : ℝ)) /
      ((1 - a * (1 / (N : ℝ))) * (2 + 1 / (N : ℝ) - b * (1 / (N : ℝ))) * (1 - b * (1 / (N : ℝ))))))
      atTop (𝓝 (closingLim a b * ((2 + 0) / ((1 - a * 0) * (2 + 0 - b * 0) * (1 - b * 0))))) := by
    refine Tendsto.const_mul _ (Tendsto.div (hi.const_add 2) ?_ (by norm_num))
    exact (((hi.const_mul _).const_sub 1).mul ((hi.const_add 2).sub (hi.const_mul _))).mul
      ((hi.const_mul _).const_sub 1)
  rw [show closingLim a b * ((2 + 0) / ((1 - a * 0) * (2 + 0 - b * 0) * (1 - b * 0))) =
    closingLim a b by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (a + b)] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h1 : 0 < (N : ℝ) - a := sub_pos.2 (by exact_mod_cast (by omega : a < N))
  have h2 : 0 < (N : ℝ) - b := sub_pos.2 (by exact_mod_cast (by omega : b < N))
  have h3 : 0 < 2 * (N : ℝ) + 1 - b := by linarith
  rw [closingH, ite_eq_left hN]
  congr 1
  rw [show 1 - (a : ℝ) * (1 / N) = (N - a) / N by field_simp,
    show 1 - (b : ℝ) * (1 / N) = (N - b) / N by field_simp,
    show 2 + 1 / (N : ℝ) - b * (1 / N) = (2 * N + 1 - b) / N by field_simp,
    show 2 + 1 / (N : ℝ) = (2 * N + 1) / N by field_simp]
  field_simp

lemma closingBd_hasSum : HasSum (fun p : ℕ × ℕ => closingBd p.1 p.2) (16 / 3) := by
  have h1 := hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
  have h2 := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).mul_left 2
  have h := h1.mul h2 (h1.summable.mul_of_nonneg h2.summable
    (fun _ => by positivity) (fun _ => by positivity))
  rwa [show (1 - 1 / 4 : ℝ)⁻¹ * (2 * (1 - 1 / 2)⁻¹) = 16 / 3 by norm_num] at h

lemma closing_hasSum_left : HasSum (fun a : ℕ => ((1 : ℝ) / 4) ^ a / (a + 1))
    (4 * Real.log (4 / 3)) := by
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / 4)
    (by rw [abs_of_pos] <;> norm_num)).mul_left 4
  rw [show -Real.log (1 - 1 / 4) = Real.log (4 / 3) by rw [← Real.log_inv]; norm_num] at h
  refine h.congr_fun fun a => ?_
  rw [pow_succ]
  ring

lemma closing_hasSum_right : HasSum (fun b : ℕ => ((1 : ℝ) / 4) ^ b) (4 / 3) := by
  convert hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num) using 1
  norm_num

lemma closingLim_hasSum : HasSum (fun p : ℕ × ℕ => closingLim p.1 p.2)
    (16 / 3 * Real.log (4 / 3)) := by
  have h := closing_hasSum_left.mul closing_hasSum_right
    (closing_hasSum_left.summable.mul_of_nonneg closing_hasSum_right.summable
      (fun _ => by positivity) (fun _ => by positivity))
  rwa [show 4 * Real.log (4 / 3) * (4 / 3) = 16 / 3 * Real.log (4 / 3) by ring] at h

/-- Dominated convergence for the sums over the triangle. -/
lemma closing_tannery {F : ℕ → ℕ → ℕ → ℝ} (h0 : ∀ N a b, 0 ≤ F N a b)
    (hle : ∀ N a b, F N a b ≤ closingBd a b) (hz : ∀ N a b, N ≤ a + b → F N a b = 0)
    (ht : ∀ a b, Tendsto (fun N => F N a b) atTop (𝓝 (closingLim a b))) :
    Tendsto (fun N => ∑ a ∈ range N, ∑ b ∈ range N, F N a b) atTop
      (𝓝 (16 / 3 * Real.log (4 / 3))) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun N (p : ℕ × ℕ) => F N p.1 p.2) (g := fun p => closingLim p.1 p.2)
    closingBd_hasSum.summable (fun p => ht p.1 p.2)
    (Eventually.of_forall fun N p => by
      rw [Real.norm_of_nonneg (h0 _ _ _)]
      exact hle _ _ _)
  rw [closingLim_hasSum.tsum_eq] at h
  refine h.congr fun N => ?_
  rw [← sum_product', tsum_eq_sum]
  rintro ⟨a, b⟩ hp
  refine hz _ _ _ ?_
  simp only [mem_product, mem_range] at hp
  omega

lemma closingP_pos {N : ℕ} (hN : 1 ≤ N) : 0 < closingP N := by
  have : (0 : ℝ) < N := by exact_mod_cast hN
  unfold closingP
  positivity

/-- The entries of the inverse, counted from the corner. -/
lemma closingP_mul_chainE {N a b : ℕ} (hb : b < N) :
    closingP N * chainE (closingLink 4 2 N) (N - 1 - b) a = √(closingH N a b) := by
  by_cases h : a + b < N
  · obtain ⟨n, rfl⟩ : ∃ n, N = a + b + n + 1 := ⟨N - 1 - a - b, by omega⟩
    have hP := closingP_pos (N := a + b + n + 1) (by omega)
    have hE := chainE_pos (closingLink_pos (α := 4) (β := 2) (by norm_num) (by norm_num))
      (Nat.le_add_right a n) (by omega : a + n < a + b + n + 1)
    rw [show a + b + n + 1 - 1 - b = a + n by omega]
    refine ((Real.sqrt_eq_iff_eq_sq (closingH_nonneg _ _ _) (by positivity)).2 ?_).symm
    rw [mul_pow, chainE_closing_sq (by norm_num) a n (by omega), closingP, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), closingH, ite_eq_left h, closingLim]
    have h1 : (((a + b + n + 1 : ℕ) : ℝ)) - a = b + n + 1 := by push_cast; ring
    have h2 : (((a + b + n + 1 : ℕ) : ℝ)) - b = a + n + 1 := by push_cast; ring
    have h3 : 2 * (((a + b + n + 1 : ℕ) : ℝ)) + 1 - b = 2 * a + b + 2 * n + 3 := by push_cast; ring
    have h4 : (((a + b + n + 1 : ℕ) : ℝ)) + a + n + 2 = 2 * a + b + 2 * n + 3 := by push_cast; ring
    have h5 : (((1 : ℝ) / 2) ^ (a + b + n + 1)) ^ 2 =
        (1 / 4) ^ a * (1 / 4) ^ b * (1 / 4) ^ n * (1 / 4) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num [pow_add]
    have h6 : (((4 : ℝ) / 2) ^ 2) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [h1, h2, h3, h4, h5]
    generalize (((a + b + n + 1 : ℕ) : ℝ)) = M
    generalize ((1 : ℝ) / 4) ^ a = x
    generalize ((1 : ℝ) / 4) ^ b = y
    generalize ((1 : ℝ) / 4) ^ n = z at h6 ⊢
    generalize (((4 : ℝ) / 2) ^ 2) ^ n = w at h6 ⊢
    field_simp
    linear_combination (-(4 * x * y * M ^ 2 * (1 + 2 * M))) * h6
  · rw [closingH, ite_eq_right h, Real.sqrt_zero, chainE_of_lt _ (by omega), mul_zero]

/-- `P_N² ‖E‖_F²` as a sum over the distances from the corner. -/
lemma closingP_sq_mul_chainESq (N : ℕ) :
    closingP N ^ 2 * chainESq (closingLink 4 2 N) N =
      ∑ a ∈ range N, ∑ b ∈ range N, closingH N a b := by
  rw [chainESq, ← sum_range_reflect, sum_comm, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [← mul_pow, closingP_mul_chainE (mem_range.1 hb), Real.sq_sqrt (closingH_nonneg _ _ _)]

lemma closing_qmin_eq {N : ℕ} (hN : 1 ≤ N) :
    qmin (closingMatrix 4 2 N) = qmin (jacobi (2 * N) (closingLink 4 2 N)) := by
  obtain ⟨e, he⟩ := closingMatrix_eq_jacobi 4 2 hN
  rw [← he, qmin_submatrix]

/-- The lower bound of Lemma 5.1 in the units `P_N`. -/
lemma closing_ratio_ge {N : ℕ} (hN : 1 ≤ N) :
    1 / √(∑ a ∈ range N, ∑ b ∈ range N, closingH N a b) ≤
      qmin (closingMatrix 4 2 N) / closingP N := by
  have hP := closingP_pos hN
  rw [← closingP_sq_mul_chainESq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP.le,
    closing_qmin_eq hN, le_div_iff₀ hP]
  refine le_trans (le_of_eq ?_) (one_div_le_qmin_even_chain hN
    (closingLink_pos (by norm_num) (by norm_num)))
  field_simp

lemma closingH_sum_le (N : ℕ) : ∑ a ∈ range N, ∑ b ∈ range N, closingH N a b ≤ 16 / 3 := by
  rw [← sum_product']
  exact (sum_le_sum fun p _ => closingH_le N p.1 p.2).trans
    (sum_le_hasSum _ (fun p _ => by unfold closingBd; positivity) closingBd_hasSum)

/-- The upper bound with the source `r_a = (-1)^a √(4^{-a} / (a + 1))`, in the units `P_N`. -/
lemma closing_ratio_sq_mul_le {N : ℕ} (hN : 1 ≤ N) :
    (qmin (closingMatrix 4 2 N) / closingP N *
      ∑ a ∈ range N, ∑ b ∈ range N, √(closingH N a b) * √(closingLim a b)) ^ 2 ≤
        16 / 3 * Real.log (4 / 3) := by
  have hP := closingP_pos hN
  set c := closingLink 4 2 N with hc
  set u : ℕ → ℝ := fun a => √((1 / 4) ^ a / (a + 1)) with hu
  set v : ℕ → ℝ := fun b => √((1 / 4) ^ b) with hv
  set s : ℕ → ℝ := fun b => ∑ a ∈ range N, √(closingH N a b) * u a with hs
  have huv : ∀ a b, √(closingLim a b) = u a * v b := fun a b =>
    Real.sqrt_mul (by positivity) _
  have hU : ∑ a ∈ range N, u a ^ 2 ≤ 4 * Real.log (4 / 3) := by
    simp only [hu]
    rw [sum_congr rfl fun a _ => Real.sq_sqrt (by positivity)]
    exact sum_le_hasSum _ (fun a _ => by positivity) closing_hasSum_left
  have hV : ∑ b ∈ range N, v b ^ 2 ≤ 4 / 3 := by
    simp only [hv]
    rw [sum_congr rfl fun a _ => Real.sq_sqrt (by positivity)]
    exact sum_le_hasSum _ (fun a _ => by positivity) closing_hasSum_right
  have hT : ∑ a ∈ range N, ∑ b ∈ range N, √(closingH N a b) * √(closingLim a b) =
      ∑ b ∈ range N, s b * v b := by
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [hs, sum_mul]
    exact sum_congr rfl fun a _ => by rw [huv, mul_assoc]
  -- the solution for the source `(-1)^a u a`
  have hsol : ∀ b ∈ range N,
      (closingP N * chainSol c (fun a => (-1) ^ a * u a) N (N - 1 - b + 1)) ^ 2 = s b ^ 2 := by
    intro b hb
    have hb' := mem_range.1 hb
    have h1 : closingP N * chainSol c (fun a => (-1) ^ a * u a) N (N - 1 - b + 1) =
        (-1) ^ (N - 1 - b) * s b := by
      rw [chainSol_succ c _ (by omega), hs, mul_sum, mul_sum]
      have h2 : ∀ a, closingP N * ((-1) ^ (N - 1 - b + a) * chainE c (N - 1 - b) a *
          ((-1) ^ a * u a)) = (-1) ^ (N - 1 - b) * (√(closingH N a b) * u a) := by
        intro a
        have h3 : ((-1 : ℝ) ^ a) * (-1) ^ a = 1 := by rw [← mul_pow]; norm_num
        rw [← closingP_mul_chainE hb', pow_add]
        linear_combination (closingP N * (-1) ^ (N - 1 - b) * chainE c (N - 1 - b) a * u a) * h3
      rw [sum_congr rfl fun a _ => h2 a]
      refine sum_subset (range_subset_range.2 (by omega)) fun a _ ha => ?_
      rw [← closingP_mul_chainE hb', chainE_of_lt _ (by simpa using ha)]
      ring
    rw [h1, mul_pow, ← pow_mul, mul_comm (N - 1 - b) 2, pow_mul]
    norm_num
  have hq := qmin_sq_mul_chainSol_le (closingLink_pos (α := 4) (β := 2) (N := N) (by norm_num)
    (by norm_num)) fun a => (-1) ^ a * u a
  rw [← closing_qmin_eq hN, ← hc, ← sum_range_reflect] at hq
  have hr : ∑ a ∈ range N, ((-1) ^ a * u a) ^ 2 = ∑ a ∈ range N, u a ^ 2 :=
    sum_congr rfl fun a _ => by
      rw [mul_pow, ← pow_mul, mul_comm a 2, pow_mul]
      norm_num
  rw [hr] at hq
  set q := qmin (closingMatrix 4 2 N)
  have hS : (q / closingP N) ^ 2 * ∑ b ∈ range N, s b ^ 2 ≤ 4 * Real.log (4 / 3) := by
    refine le_trans (le_of_eq ?_) (hq.trans hU)
    rw [← sum_congr rfl hsol]
    simp only [mul_pow]
    rw [← mul_sum]
    field_simp
  rw [hT, mul_pow]
  calc (q / closingP N) ^ 2 * (∑ b ∈ range N, s b * v b) ^ 2
      ≤ (q / closingP N) ^ 2 * ((∑ b ∈ range N, s b ^ 2) * ∑ b ∈ range N, v b ^ 2) := by
        gcongr
        exact sum_mul_sq_le_sq_mul_sq _ _ _
    _ = ((q / closingP N) ^ 2 * ∑ b ∈ range N, s b ^ 2) * ∑ b ∈ range N, v b ^ 2 := by ring
    _ ≤ (4 * Real.log (4 / 3)) * (4 / 3) :=
        mul_le_mul hS hV (sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
    _ = 16 / 3 * Real.log (4 / 3) := by ring

/-- **Theorem 5.3 (ii)**, the bounds: for `(α, β) = (4, 2)`, `(3/8) P_N ≤ q_min ≤ P_N`. -/
theorem closing_ii {N : ℕ} (hN : 2 ≤ N) :
    3 / 8 * closingP N ≤ qmin (closingMatrix 4 2 N) ∧ qmin (closingMatrix 4 2 N) ≤ closingP N := by
  have hP := closingP_pos (N := N) (by omega)
  constructor
  · rw [← le_div_iff₀ hP]
    refine le_trans ?_ (closing_ratio_ge (by omega))
    have h0 : 0 < ∑ a ∈ range N, ∑ b ∈ range N, closingH N a b := by
      rw [← closingP_sq_mul_chainESq]
      exact mul_pos (pow_pos hP 2) (chainESq_pos (by omega)
        (closingLink_pos (by norm_num) (by norm_num)))
    rw [show (3 : ℝ) / 8 = 1 / (8 / 3) by norm_num]
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 h0) (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩)
    exact (closingH_sum_le N).trans (by norm_num)
  · have h := (closing_i 4 2 (by norm_num) (by norm_num) hN).2
    refine h.trans (le_of_eq ?_)
    rw [closingP, abs_of_pos (by norm_num), abs_of_pos (by norm_num)]
    norm_num

/-- **Theorem 5.3 (ii)**, the limit: `q_min / P_N → ((16/3) ln (4/3))^{-1/2}`. -/
theorem closing_ii_limit :
    Tendsto (fun N => qmin (closingMatrix 4 2 N) / closingP N) atTop
      (𝓝 (1 / √(16 / 3 * Real.log (4 / 3)))) := by
  set L := 16 / 3 * Real.log (4 / 3) with hL
  have hL0 : 0 < L := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hF := closing_tannery closingH_nonneg closingH_le
    (fun N a b h => ite_eq_right (not_lt.2 h)) closingH_tendsto
  have hG := closing_tannery (F := fun N a b => √(closingH N a b) * √(closingLim a b))
    (fun N a b => by positivity)
    (fun N a b => by
      have hB : 0 ≤ closingBd a b := (closingH_nonneg N a b).trans (closingH_le N a b)
      calc √(closingH N a b) * √(closingLim a b) ≤ √(closingBd a b) * √(closingBd a b) := by
            gcongr
            · exact closingH_le N a b
            · exact closingLim_le a b
        _ = closingBd a b := Real.mul_self_sqrt hB)
    (fun N a b h => by rw [closingH, ite_eq_right (not_lt.2 h), Real.sqrt_zero, zero_mul])
    (fun a b => by
      have h := ((closingH_tendsto a b).sqrt).mul_const √(closingLim a b)
      rwa [Real.mul_self_sqrt (closingLim_pos a b).le] at h)
  rw [← hL] at hF hG
  have hs : √L ≠ 0 := (Real.sqrt_pos.2 hL0).ne'
  have lo : Tendsto (fun N => 1 / √(∑ a ∈ range N, ∑ b ∈ range N, closingH N a b)) atTop
      (𝓝 (1 / √L)) := tendsto_const_nhds.div hF.sqrt hs
  have hi : Tendsto (fun N => √L / ∑ a ∈ range N, ∑ b ∈ range N,
      √(closingH N a b) * √(closingLim a b)) atTop (𝓝 (1 / √L)) := by
    have h := (tendsto_const_nhds (x := √L)).div hG hL0.ne'
    rwa [Real.sqrt_div_self'] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN using closing_ratio_ge hN
  · filter_upwards [eventually_ge_atTop 1, hG.eventually (lt_mem_nhds hL0)] with N hN hpos
    rw [le_div_iff₀ hpos]
    exact Real.le_sqrt_of_sq_le (closing_ratio_sq_mul_le hN)

end VolumeGap

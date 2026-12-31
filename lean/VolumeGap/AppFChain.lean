/-
"The Volume Gap at Five-Valent Vertices", Appendix F (`appE_jtwo.tex`): count forms for a path matrix, without
inverses, and the chains `W₋`, `M₊` as paths indexed by natural numbers.
-/
import VolumeGap.AppFShape

namespace VolumeGap

open Matrix Finset

/-! ### Count forms -/

lemma path_step {B Y u v : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Y) (hv : v ^ 2 ≤ B * Y) :
    (u - v) ^ 2 ≤ (B + 1) * (Y + u ^ 2) := by
  have h1 : (2 * (u * v)) ^ 2 ≤ (B * u ^ 2 + Y) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg u), sq_nonneg (B * u ^ 2 - Y)]
  have h2 := abs_le_of_sq_le_sq' h1 (by positivity)
  nlinarith [h2.1]

/-- A path matched by its upper links `p`, from its Dirichlet end `lo` upwards. The weights `φ` majorize the products
of the ratios `q² / p²`; the count form is `φ = 1`. -/
lemma path_up {lo hi : ℕ} {x y q p φ : ℕ → ℝ} (hφ : ∀ k, lo < k → k ≤ hi → 0 < φ k)
    (hp : ∀ k, lo ≤ k → k < hi → 0 < p k)
    (hqp : ∀ k, lo < k → k < hi → q k ^ 2 * φ k ≤ p k ^ 2 * φ (k + 1)) (hx : x lo = 0)
    (hy : ∀ k, lo ≤ k → k < hi → y k = q k * x k + p k * x (k + 1)) (c : ℕ) (h1 : lo < c) (h2 : c ≤ hi) :
    x c ^ 2 ≤ φ c * (∑ k ∈ Ico lo c, 1 / (p k ^ 2 * φ (k + 1))) * ∑ k ∈ Ico lo c, y k ^ 2 := by
  induction c, h1 using Nat.le_induction with
  | base =>
    have e := hy lo le_rfl (by omega)
    rw [hx, mul_zero, zero_add] at e
    have h3 := hp lo le_rfl (by omega)
    have h4 := hφ (lo + 1) (by omega) h2
    rw [Nat.succ_eq_add_one, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp only [sum_range_one, add_zero]
    rw [e]
    refine le_of_eq ?_
    field_simp
  | succ c hc ih =>
    have hc' : lo < c := hc
    have ih' := ih (by omega)
    have e := hy c (by omega) (by omega)
    have h3 := hp c (by omega) (by omega)
    have h4 := hφ (c + 1) (by omega) h2
    have h5 := hφ c hc' (by omega)
    rw [sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega)]
    set A := ∑ k ∈ Ico lo c, 1 / (p k ^ 2 * φ (k + 1)) with hA
    set Y := ∑ k ∈ Ico lo c, y k ^ 2 with hY
    have hA0 : 0 ≤ A := sum_nonneg fun k hk => by
      have := mem_Ico.1 hk
      have := hφ (k + 1) (by omega) (by omega)
      positivity
    have hY0 : 0 ≤ Y := sum_nonneg fun k _ => sq_nonneg _
    have hK : 0 < p c ^ 2 * φ (c + 1) := by positivity
    have hv : (q c * x c) ^ 2 ≤ (p c ^ 2 * φ (c + 1) * A) * Y := by
      calc (q c * x c) ^ 2 = q c ^ 2 * x c ^ 2 := by ring
        _ ≤ q c ^ 2 * (φ c * A * Y) := mul_le_mul_of_nonneg_left ih' (sq_nonneg _)
        _ = (q c ^ 2 * φ c) * (A * Y) := by ring
        _ ≤ (p c ^ 2 * φ (c + 1)) * (A * Y) :=
          mul_le_mul_of_nonneg_right (hqp c hc' (by omega)) (mul_nonneg hA0 hY0)
        _ = _ := by ring
    have h6 := path_step (u := y c) (mul_nonneg hK.le hA0) hY0 hv
    have e2 : p c ^ 2 * x (c + 1) ^ 2 = (y c - q c * x c) ^ 2 := by rw [e]; ring
    have h7 : p c ^ 2 * x (c + 1) ^ 2 ≤
        p c ^ 2 * (φ (c + 1) * (A + 1 / (p c ^ 2 * φ (c + 1))) * (Y + y c ^ 2)) := by
      rw [e2]
      refine h6.trans (le_of_eq ?_)
      field_simp
    exact le_of_mul_le_mul_left h7 (by positivity)

/-- A path matched by its lower links `q`, from its Dirichlet end `hi + 1` downwards. The count form by rows is
`φ = 1`; with `φ = 1 / q²` the hypothesis is a bound of the same-column ratios `p_k² / q_{k+1}²`. -/
lemma path_down {lo hi : ℕ} {x y q p φ : ℕ → ℝ} (hφ : ∀ k, lo < k → k ≤ hi → 0 < φ k)
    (hq : ∀ k, lo < k → k ≤ hi → 0 < q k)
    (hqp : ∀ k, lo < k → k < hi → p k ^ 2 * φ (k + 1) ≤ q k ^ 2 * φ k) (hx : x (hi + 1) = 0)
    (hy : ∀ k, lo < k → k ≤ hi → y k = q k * x k + p k * x (k + 1)) (i : ℕ) : ∀ c, lo < c → c + i = hi →
    x c ^ 2 ≤ φ c * (∑ k ∈ Ico c (hi + 1), 1 / (q k ^ 2 * φ k)) * ∑ k ∈ Ico c (hi + 1), y k ^ 2 := by
  induction i with
  | zero =>
    intro c h1 h2
    obtain rfl : c = hi := by omega
    have e := hy c h1 le_rfl
    rw [hx, mul_zero, add_zero] at e
    have h3 := hq c h1 le_rfl
    have h4 := hφ c h1 le_rfl
    rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    simp only [sum_range_one, add_zero]
    rw [e]
    refine le_of_eq ?_
    field_simp
  | succ i ih =>
    intro c h1 h2
    have ih' := ih (c + 1) (by omega) (by omega)
    have e := hy c h1 (by omega)
    have h3 := hq c h1 (by omega)
    have h4 := hφ c h1 (by omega)
    rw [sum_eq_sum_Ico_succ_bot (show c < hi + 1 by omega) (fun k => 1 / (q k ^ 2 * φ k)),
      sum_eq_sum_Ico_succ_bot (show c < hi + 1 by omega) (fun k => y k ^ 2)]
    set A := ∑ k ∈ Ico (c + 1) (hi + 1), 1 / (q k ^ 2 * φ k) with hA
    set Y := ∑ k ∈ Ico (c + 1) (hi + 1), y k ^ 2 with hY
    have hA0 : 0 ≤ A := sum_nonneg fun k hk => by
      have := mem_Ico.1 hk
      have := hφ k (by omega) (by omega)
      positivity
    have hY0 : 0 ≤ Y := sum_nonneg fun k _ => sq_nonneg _
    have hv : (p c * x (c + 1)) ^ 2 ≤ (q c ^ 2 * φ c * A) * Y := by
      calc (p c * x (c + 1)) ^ 2 = p c ^ 2 * x (c + 1) ^ 2 := by ring
        _ ≤ p c ^ 2 * (φ (c + 1) * A * Y) := mul_le_mul_of_nonneg_left ih' (sq_nonneg _)
        _ = (p c ^ 2 * φ (c + 1)) * (A * Y) := by ring
        _ ≤ (q c ^ 2 * φ c) * (A * Y) :=
          mul_le_mul_of_nonneg_right (hqp c h1 (by omega)) (mul_nonneg hA0 hY0)
        _ = _ := by ring
    have h6 := path_step (u := y c) (by positivity) hY0 hv
    have h7 : q c ^ 2 * x c ^ 2 ≤ q c ^ 2 * (φ c * (1 / (q c ^ 2 * φ c) + A) * (y c ^ 2 + Y)) := by
      have e2 : q c ^ 2 * x c ^ 2 = (y c - p c * x (c + 1)) ^ 2 := by rw [e]; ring
      rw [e2]
      refine h6.trans (le_of_eq ?_)
      field_simp
      ring
    exact le_of_mul_le_mul_left h7 (by positivity)

/-- The sum over the columns, upwards: the row `k` reaches the columns `k + 1, …, hi`. -/
lemma path_up_sum {lo hi : ℕ} {x y q p : ℕ → ℝ} (hp : ∀ k, lo ≤ k → k < hi → 0 < p k)
    (hqp : ∀ k, lo < k → k < hi → q k ^ 2 ≤ p k ^ 2) (hx : x lo = 0)
    (hy : ∀ k, lo ≤ k → k < hi → y k = q k * x k + p k * x (k + 1)) :
    ∑ c ∈ Ico (lo + 1) (hi + 1), x c ^ 2 ≤
      (∑ k ∈ Ico lo hi, ((hi : ℝ) - k) / p k ^ 2) * ∑ k ∈ Ico lo hi, y k ^ 2 := by
  have h1 : ∀ c ∈ Ico (lo + 1) (hi + 1), x c ^ 2 ≤
      (∑ k ∈ Ico lo hi, if k < c then 1 / p k ^ 2 else 0) * ∑ k ∈ Ico lo hi, y k ^ 2 := by
    intro c hc
    rw [mem_Ico] at hc
    have h2 := path_up (φ := fun _ => 1) (fun _ _ _ => one_pos) hp (by simpa using hqp) hx hy c (by omega) (by omega)
    simp only [one_mul, mul_one] at h2
    refine h2.trans (mul_le_mul (le_of_eq ?_) ?_ (sum_nonneg fun _ _ => sq_nonneg _) ?_)
    · rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext k; rw [mem_filter, mem_Ico, mem_Ico]; omega
    · exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega)) fun _ _ _ => sq_nonneg _
    · exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [← sum_mul, sum_comm]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Ico] at hk
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have e : (Ico (lo + 1) (hi + 1)).filter (fun c => k < c) = Ico (k + 1) (hi + 1) := by
    ext c; rw [mem_filter, mem_Ico, mem_Ico]; omega
  rw [e, Nat.card_Ico, show hi + 1 - (k + 1) = hi - k by omega, Nat.cast_sub (by omega)]
  ring

/-- The sum over the columns, downwards: the row `k` reaches the columns `lo + 1, …, k`. -/
lemma path_down_sum {lo hi : ℕ} {x y q p : ℕ → ℝ} (hq : ∀ k, lo < k → k ≤ hi → 0 < q k)
    (hqp : ∀ k, lo < k → k < hi → p k ^ 2 ≤ q k ^ 2) (hx : x (hi + 1) = 0)
    (hy : ∀ k, lo < k → k ≤ hi → y k = q k * x k + p k * x (k + 1)) :
    ∑ c ∈ Ico (lo + 1) (hi + 1), x c ^ 2 ≤
      (∑ k ∈ Ico (lo + 1) (hi + 1), ((k : ℝ) - lo) / q k ^ 2) * ∑ k ∈ Ico (lo + 1) (hi + 1), y k ^ 2 := by
  have h1 : ∀ c ∈ Ico (lo + 1) (hi + 1), x c ^ 2 ≤
      (∑ k ∈ Ico (lo + 1) (hi + 1), if c ≤ k then 1 / q k ^ 2 else 0) *
        ∑ k ∈ Ico (lo + 1) (hi + 1), y k ^ 2 := by
    intro c hc
    rw [mem_Ico] at hc
    have h2 := path_down (φ := fun _ => 1) (fun _ _ _ => one_pos) hq (by simpa using hqp) hx hy (hi - c) c
      (by omega) (by omega)
    simp only [one_mul, mul_one] at h2
    refine h2.trans (mul_le_mul (le_of_eq ?_) ?_ (sum_nonneg fun _ _ => sq_nonneg _) ?_)
    · rw [← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext k; rw [mem_filter, mem_Ico, mem_Ico]; omega
    · exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) le_rfl) fun _ _ _ => sq_nonneg _
    · exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [← sum_mul, sum_comm]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Ico] at hk
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have e : (Ico (lo + 1) (hi + 1)).filter (fun c => c ≤ k) = Ico (lo + 1) (k + 1) := by
    ext c; rw [mem_filter, mem_Ico, mem_Ico]; omega
  rw [e, Nat.card_Ico, show k + 1 - (lo + 1) = k - lo by omega, Nat.cast_sub (by omega)]
  ring

/-- **Tall paths.** Rows `lo, …, hi`, columns `lo + 1, …, hi`. If the interior ratios `p² / q²` cross `1` at most
once, from above, then the path splits at one deleted row into a lower piece matched by `p` and an upper piece
matched by `q`. -/
lemma path_tall {lo hi : ℕ} (hlh : lo ≤ hi) {x y q p : ℕ → ℝ} {M : ℝ}
    (hp : ∀ k, lo ≤ k → k < hi → 0 < p k) (hq : ∀ k, lo < k → k ≤ hi → 0 < q k)
    (hr : ∀ k, lo < k → k + 1 < hi → p k ^ 2 ≤ q k ^ 2 → p (k + 1) ^ 2 ≤ q (k + 1) ^ 2)
    (hx0 : x lo = 0) (hx1 : x (hi + 1) = 0)
    (hy : ∀ k, lo ≤ k → k ≤ hi → y k = q k * x k + p k * x (k + 1))
    (hA : ∀ j, lo ≤ j → j ≤ hi → ∑ k ∈ Ico lo j, ((j : ℝ) - k) / p k ^ 2 ≤ M)
    (hB : ∀ j, lo ≤ j → j ≤ hi → ∑ k ∈ Ico (j + 1) (hi + 1), ((k : ℝ) - j) / q k ^ 2 ≤ M) :
    ∑ c ∈ Ico (lo + 1) (hi + 1), x c ^ 2 ≤ M * ∑ k ∈ Ico lo (hi + 1), y k ^ 2 := by
  classical
  -- the deleted row
  obtain ⟨j, j1, j2, j3, j4⟩ : ∃ j, lo ≤ j ∧ j ≤ hi ∧ (∀ k, lo < k → k < j → q k ^ 2 ≤ p k ^ 2) ∧
      ∀ k, j < k → k < hi → p k ^ 2 ≤ q k ^ 2 := by
    by_cases h : ∃ k, lo < k ∧ k < hi ∧ p k ^ 2 ≤ q k ^ 2
    · refine ⟨Nat.find h, (Nat.find_spec h).1.le, (Nat.find_spec h).2.1.le, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
      · have h3 := Nat.find_min h h2
        push Not at h3
        exact (h3 h1 (h2.trans (Nat.find_spec h).2.1)).le
      · have h4 := Nat.find_spec h
        induction k, h1 using Nat.le_induction with
        | base => exact hr _ h4.1 h2 h4.2.2
        | succ k hk ih => exact hr k (h4.1.trans hk) h2 (ih (by omega))
    · push Not at h
      exact ⟨hi, hlh, le_rfl, fun k h1 h2 => (h k h1 h2).le, fun k h1 h2 => by omega⟩
  have a1 := path_up_sum (lo := lo) (hi := j) (fun k h1 h2 => hp k h1 (by omega)) j3 hx0
    (fun k h1 h2 => hy k h1 (by omega))
  have a2 := path_down_sum (lo := j) (hi := hi) (fun k h1 h2 => hq k (by omega) h2) j4 hx1
    (fun k h1 h2 => hy k (by omega) h2)
  have b1 := a1.trans (mul_le_mul_of_nonneg_right (hA j j1 j2) (sum_nonneg fun _ _ => sq_nonneg _))
  have b2 := a2.trans (mul_le_mul_of_nonneg_right (hB j j1 j2) (sum_nonneg fun _ _ => sq_nonneg _))
  have hM : 0 ≤ M := by simpa using hA lo le_rfl hlh
  rw [← sum_Ico_consecutive _ (show lo + 1 ≤ j + 1 by omega) (show j + 1 ≤ hi + 1 by omega),
    ← sum_Ico_consecutive _ j1 (show j ≤ hi + 1 by omega), sum_eq_sum_Ico_succ_bot (show j < hi + 1 by omega)]
  nlinarith [mul_nonneg hM (sq_nonneg (y j))]

/-! ### The chains of the grid as paths -/

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The extension by zero of a vector on a diagonal. -/
def extZ {δ : ℤ} (x : gridDiag S a₂ a₃ a₄ a₅ δ → ℝ) (p : ℤ × ℤ) : ℝ :=
  if h : p ∈ gridDiag S a₂ a₃ a₄ a₅ δ then x ⟨p, h⟩ else 0

lemma zBlock_down {δ ρ : ℤ} (hρ : ρ = δ - 2) (x : gridDiag S a₂ a₃ a₄ a₅ δ → ℝ) (r : gridDiag S a₂ a₃ a₄ a₅ ρ) :
    (zBlock S a₂ a₃ a₄ a₅ δ ρ *ᵥ x) r =
      gridD S a₄ a₅ r / 4 * extZ x ((r : ℤ × ℤ).1, (r : ℤ × ℤ).2 - 2) +
        gridX S a₂ a₃ ((r : ℤ × ℤ).1 + 2, (r : ℤ × ℤ).2) / 4 * extZ x ((r : ℤ × ℤ).1 + 2, (r : ℤ × ℤ).2) := by
  classical
  obtain ⟨r, hr⟩ := r
  obtain ⟨h1, h2⟩ := mem_diag.1 hr
  have hA : ∀ q, q ∉ gridSite S a₂ a₃ a₄ a₅ → tEntry S a₂ a₃ a₄ a₅ r q = 0 := fun q hq => by
    rw [tEntry_eq_gridEntry]; exact gridEntry_closed h1 hq
  have e := sum_linkKernel_mul hA (extZ x)
  have e2 : (zBlock S a₂ a₃ a₄ a₅ δ ρ *ᵥ x) ⟨r, hr⟩ =
      ∑ q ∈ gridSite S a₂ a₃ a₄ a₅, tEntry S a₂ a₃ a₄ a₅ r q * extZ x q := by
    rw [← sum_subset (filter_subset (fun p : ℤ × ℤ => p.1 - p.2 = δ) _) (fun q _ h3 => ?_)]
    · change _ = ∑ q ∈ gridDiag S a₂ a₃ a₄ a₅ δ, _
      rw [← sum_coe_sort]
      exact sum_congr rfl fun q _ => by simp only [extZ, q.2, dite_true]; rfl
    · change q ∉ gridDiag S a₂ a₃ a₄ a₅ δ at h3
      simp only [extZ, h3, dite_false, mul_zero]
  have z1 : extZ x (r.1 - 2, r.2) = 0 := by
    unfold extZ; exact dite_eq_right fun h => by have := (mem_diag.1 h).2; dsimp only at this; omega
  have z2 : extZ x (r.1, r.2 + 2) = 0 := by
    unfold extZ; exact dite_eq_right fun h => by have := (mem_diag.1 h).2; dsimp only at this; omega
  rw [e2]
  refine e.trans ?_
  unfold linkOp
  rw [z1, z2]
  ring

lemma sum_param {δ : ℤ} {A : Finset ℕ} {f : ℕ → ℤ × ℤ} (hf : ∀ i j, f i = f j → i = j)
    (h : ∀ p, p ∈ gridDiag S a₂ a₃ a₄ a₅ δ ↔ ∃ b ∈ A, p = f b) (g : ℤ × ℤ → ℝ) :
    ∑ p : gridDiag S a₂ a₃ a₄ a₅ δ, g p = ∑ b ∈ A, g (f b) := by
  classical
  have e : gridDiag S a₂ a₃ a₄ a₅ δ = A.image f := by
    ext p; rw [h, mem_image]; exact ⟨fun ⟨b, h1, h2⟩ => ⟨b, h1, h2.symm⟩, fun ⟨b, h1, h2⟩ => ⟨b, h1, h2.symm⟩⟩
  rw [sum_coe_sort, e, sum_image fun i _ j _ h => hf i j h]

/-- The columns `(t, t - 1)` of `M₊`, by the label `t = c + 1`. -/
def midCols' (n₁ m₁ n₂ m₂ : ℕ) : Finset ℕ := Ico (max (max m₁ (m₂ + 1)) 2) (min n₁ (n₂ + 1))

/-- `W₋` as a path: `X` on the columns `(t, t + 1)`, `y` on the rows `(k, k + 2)`. -/
lemma wall_path (h1 : a₂ % 2 = a₃ % 2) (h2 : a₄ % 2 = a₅ % 2) (x : gridDiag 4 a₂ a₃ a₄ a₅ (-2) → ℝ) :
    ∃ X y : ℕ → ℝ, (∀ t, t ∉ wallCols (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅) → X t = 0) ∧
      (∀ f : ℝ → ℝ, ∑ p : gridDiag 4 a₂ a₃ a₄ a₅ (-2), f (((p : ℤ × ℤ).1 : ℝ) / 2) * x p ^ 2 =
        ∑ t ∈ wallCols (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), f t * X t ^ 2) ∧
      (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ x) ⬝ᵥ (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ x) =
        ∑ k ∈ wallRows (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), y k ^ 2 ∧
      ∀ k ∈ wallRows (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅),
        y k = √(wallQ (natN a₄ a₅) (natM a₄ a₅) k) * X k + √(wallP (natN a₂ a₃) (natM a₂ a₃) k) * X (k + 1) := by
  classical
  let Y : ℤ × ℤ → ℝ := fun r => if h : r ∈ gridDiag 4 a₂ a₃ a₄ a₅ (-4) then
    (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ x) ⟨r, h⟩ else 0
  have inj : ∀ (c : ℤ) (i j : ℕ), ((2 * (i : ℤ), 2 * (i : ℤ) + c) : ℤ × ℤ) = (2 * (j : ℤ), 2 * (j : ℤ) + c) → i = j :=
    fun c i j h => by have := congrArg Prod.fst h; dsimp only at this; omega
  refine ⟨fun t => extZ x (2 * (t : ℤ), 2 * (t : ℤ) + 2), fun k => Y (2 * (k : ℤ), 2 * (k : ℤ) + 4),
    fun t ht => ?_, fun f => ?_, ?_, fun k hk => ?_⟩
  · unfold extZ
    refine dite_eq_right fun h => ht ?_
    obtain ⟨b, hb, e⟩ := (mem_wallCols h1 h2).1 h
    rwa [inj 2 _ _ e]
  · have := sum_param (inj 2) (fun _ => mem_wallCols h1 h2) fun p => f ((p.1 : ℝ) / 2) * extZ x p ^ 2
    refine Eq.trans (sum_congr rfl fun p _ => ?_) (this.trans (sum_congr rfl fun t _ => ?_))
    · simp only [extZ, p.2, dite_true]
    · dsimp only; push_cast; rw [mul_div_cancel_left₀ _ two_ne_zero]
  · have := sum_param (inj 4) (fun _ => mem_wallRows h1 h2) fun p => Y p ^ 2
    refine Eq.trans (sum_congr rfl fun p _ => ?_) this
    simp only [Y, p.2, dite_true]; ring
  · have hr := (mem_wallRows h1 h2).2 ⟨k, hk, rfl⟩
    have e := zBlock_down (by norm_num) x ⟨_, hr⟩
    obtain ⟨e1, e2⟩ := wall_row hr
    dsimp only [Y]
    rw [dite_eq_left hr, e]
    dsimp only at e1 e2 ⊢
    rw [e1, e2, pairN_eq h1, pairM_eq h1, pairN_eq h2, pairM_eq h2]
    push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero, show 2 * (k : ℤ) + 4 - 2 = 2 * (k : ℤ) + 2 by ring,
      show 2 * ((k : ℤ) + 1) = 2 * (k : ℤ) + 2 by ring, show 2 * (k : ℤ) + 2 + 2 = 2 * (k : ℤ) + 4 by ring]

/-- `M₊` as a path: `X` on the columns `(t, t - 1)`, `y` on the rows `(e, e)`. -/
lemma mid_path (h1 : a₂ % 2 = a₃ % 2) (h2 : a₄ % 2 = a₅ % 2) (x : gridDiag 4 a₂ a₃ a₄ a₅ 2 → ℝ) :
    ∃ X y : ℕ → ℝ, (∀ t, t ∉ midCols' (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅) → X t = 0) ∧
      x ⬝ᵥ x = ∑ t ∈ midCols' (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), X t ^ 2 ∧
      (zBlock 4 a₂ a₃ a₄ a₅ 2 0 *ᵥ x) ⬝ᵥ (zBlock 4 a₂ a₃ a₄ a₅ 2 0 *ᵥ x) =
        ∑ k ∈ midRows (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), y k ^ 2 ∧
      ∀ k ∈ midRows (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅),
        y k = √(midA (natN a₄ a₅) (natM a₄ a₅) k) * X k + √(midB (natN a₂ a₃) (natM a₂ a₃) k) * X (k + 1) := by
  classical
  let Y : ℤ × ℤ → ℝ := fun r => if h : r ∈ gridDiag 4 a₂ a₃ a₄ a₅ 0 then
    (zBlock 4 a₂ a₃ a₄ a₅ 2 0 *ᵥ x) ⟨r, h⟩ else 0
  have inj : ∀ (c : ℤ) (i j : ℕ), ((2 * (i : ℤ), 2 * (i : ℤ) - c) : ℤ × ℤ) = (2 * (j : ℤ), 2 * (j : ℤ) - c) → i = j :=
    fun c i j h => by have := congrArg Prod.fst h; dsimp only at this; omega
  have mc : ∀ p : ℤ × ℤ, p ∈ gridDiag 4 a₂ a₃ a₄ a₅ 2 ↔
      ∃ t ∈ midCols' (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), p = (2 * (t : ℤ), 2 * (t : ℤ) - 2) := by
    intro p
    rw [mem_midCols h1 h2]
    simp only [midCols, midCols', mem_Ico, Prod.ext_iff]
    constructor
    · rintro ⟨c, h3, h4, h5⟩; exact ⟨c + 1, by omega, by omega, by omega⟩
    · rintro ⟨c, h3, h4, h5⟩; exact ⟨c - 1, by omega, by omega, by omega⟩
  have mr : ∀ p : ℤ × ℤ, p ∈ gridDiag 4 a₂ a₃ a₄ a₅ 0 ↔
      ∃ t ∈ midRows (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅), p = (2 * (t : ℤ), 2 * (t : ℤ) - 0) := by
    intro p; simp only [sub_zero]; exact mem_midRows h1 h2
  refine ⟨fun t => extZ x (2 * (t : ℤ), 2 * (t : ℤ) - 2), fun k => Y (2 * (k : ℤ), 2 * (k : ℤ) - 0),
    fun t ht => ?_, ?_, ?_, fun k hk => ?_⟩
  · unfold extZ
    refine dite_eq_right fun h => ht ?_
    obtain ⟨b, hb, e⟩ := (mc _).1 h
    rwa [inj 2 _ _ e]
  · have := sum_param (inj 2) mc fun p => extZ x p ^ 2
    refine Eq.trans (sum_congr rfl fun p _ => ?_) this
    simp only [extZ, p.2, dite_true]; ring
  · have := sum_param (inj 0) mr fun p => Y p ^ 2
    refine Eq.trans (sum_congr rfl fun p _ => ?_) this
    simp only [Y, p.2, dite_true]; ring
  · have hr := (mr _).2 ⟨k, hk, rfl⟩
    have e := zBlock_down (by norm_num) x ⟨_, hr⟩
    obtain ⟨e1, e2⟩ := mid_row hr
    dsimp only [Y]
    rw [dite_eq_left hr, e]
    dsimp only at e1 e2 ⊢
    rw [e1, e2, pairN_eq h1, pairM_eq h1, pairN_eq h2, pairM_eq h2]
    push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero, sub_zero,
      show 2 * ((k : ℤ) + 1) = 2 * (k : ℤ) + 2 by ring, show 2 * (k : ℤ) + 2 - 2 = 2 * (k : ℤ) by ring]

end VolumeGap

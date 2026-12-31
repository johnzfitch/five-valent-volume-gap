/-
"The Volume Gap at Five-Valent Vertices", Appendix F (`appE_jtwo.tex`), Lemma F.5 (chain bounds).
-/
import VolumeGap.AppFChain
import VolumeGap.AppFTerms

namespace VolumeGap

open Matrix Finset

variable {a₂ a₃ a₄ a₅ : ℕ}

lemma smin_of_le {m n : Type*} [Fintype m] [Fintype n] {Z : Matrix m n ℝ} {M : ℝ} (hM : 0 < M)
    (h : ∀ x : n → ℝ, x ⬝ᵥ x ≤ M * ((Z *ᵥ x) ⬝ᵥ (Z *ᵥ x))) : SminSqGe Z (1 / M) := fun x => by
  rw [one_div, inv_mul_le_iff₀ hM]; exact h x

lemma sumS_gt (m : ℕ) : 0 < sumS m :=
  (summable_sumS m).tsum_pos (fun i => by positivity) 0 (by positivity)

lemma theta0_pos : 0 < theta0 := by
  refine summable_theta.tsum_pos (fun i => ?_) 0 ?_
  · have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact div_nonneg (phiT_pos (by linarith)).le (sq_nonneg _)
  · exact div_pos (phiT_pos (by simp)) (by positivity)

lemma sq_sqrt_pos {v : ℝ} (h : 0 < v) : √v ^ 2 = v := Real.sq_sqrt h.le

/-- **Lemma F.5 (i).** -/
theorem bound_RC (h : EvenSum a₂ a₃ a₄ a₅) (ht : TypeRC 4 a₂ a₃ a₄ a₅ (-2) (-4)) :
    SminSqGe (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4))
      (((natN a₂ a₃ : ℝ) + natM a₂ a₃ + 1) / (4 * sumS (natM a₂ a₃))) := by
  have t1 := (startsRow_iff h).1 ht.1
  have t2 := (endsCol_iff h).1 ht.2
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  rw [← one_div_div]
  have hS := sumS_gt (natM a₂ a₃)
  refine smin_of_le (by positivity) fun x => ?_
  obtain ⟨X, y, x1, x2, x3, x4⟩ := wall_path p1 p3 x
  have x5 := x2 fun _ => 1
  simp only [one_mul] at x5
  rw [x3, show x ⬝ᵥ x = ∑ p, x p ^ 2 from sum_congr rfl fun i _ => (pow_two _).symm, x5]
  generalize natN a₂ a₃ = n₁ at *
  generalize natM a₂ a₃ = m₁ at *
  generalize natN a₄ a₅ = n₂ at *
  generalize natM a₄ a₅ = m₂ at *
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = max m₁ (m₂ - 2) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi + 2 = n₂ := ⟨n₂ - 2, by omega⟩
  rw [show wallCols n₁ m₁ n₂ m₂ = Ico (lo + 1) (hi + 1) by unfold wallCols; congr 1 <;> omega] at x1 ⊢
  rw [show wallRows n₁ m₁ n₂ m₂ = Ico lo hi by unfold wallRows; congr 1 <;> omega] at x4 ⊢
  have pp : ∀ k, lo ≤ k → k < hi → 0 < wallP n₁ m₁ k := fun k h1 h2 =>
    wallP_pos (Nat.cast_nonneg _) (by exact_mod_cast (show m₁ < k + 1 by omega))
      (by exact_mod_cast (show k + 1 < n₁ by omega)) (Nat.cast_nonneg _)
  have qp : ∀ k, lo < k → k < hi → 0 < wallQ n₂ m₂ k := fun k h1 h2 =>
    wallQ_pos (Nat.cast_nonneg _) (by exact_mod_cast (show m₂ < k + 2 by omega))
      (by exact_mod_cast (show k + 2 < n₂ by omega)) (by exact_mod_cast (show 0 < k by omega))
  refine (path_up_sum (p := fun k => √(wallP n₁ m₁ k)) (q := fun k => √(wallQ n₂ m₂ k))
    (fun k h1 h2 => Real.sqrt_pos.2 (pp k h1 h2)) (fun k h1 h2 => ?_) (x1 lo (by simp))
    fun k h1 h2 => x4 k (mem_Ico.2 ⟨h1, h2⟩)).trans
    (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  · rw [sq_sqrt_pos (pp k h1.le h2), sq_sqrt_pos (qp k h1 h2)]
    refine ratio_RC (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast t2.1) ?_
      (by exact_mod_cast (show m₁ + 1 ≤ k by omega)) (by exact_mod_cast (show m₂ ≤ k + 1 by omega))
      (by exact_mod_cast (show k + 3 ≤ n₂ by omega))
    rcases t1.1 with h3 | h3
    · exact Or.inl (by exact_mod_cast h3)
    · exact Or.inr (by exact_mod_cast h3)
  · refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_))
      (sum_wall_low (n := n₁) (m := m₁) (lo := lo) (j := hi) (by omega) (by omega))
    rw [mem_Ico] at hk
    rw [sq_sqrt_pos (pp k hk.1 hk.2)]

/-- **Lemma F.5 (ii).** -/
theorem bound_CR (h : EvenSum a₂ a₃ a₄ a₅) (ht : TypeCR 4 a₂ a₃ a₄ a₅ (-2) (-4)) :
    SminSqGe (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) ((natN a₄ a₅ : ℝ) / (4 * (Real.pi ^ 2 / 6))) := by
  have t1 := (startsCol_iff h).1 ht.1
  have t2 := (endsRow_iff h).1 ht.2
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  rw [← one_div_div]
  refine smin_of_le (div_pos (by positivity) (by exact_mod_cast (show 0 < natN a₄ a₅ by omega))) fun x => ?_
  obtain ⟨X, y, x1, x2, x3, x4⟩ := wall_path p1 p3 x
  have x5 := x2 fun _ => 1
  simp only [one_mul] at x5
  rw [x3, show x ⬝ᵥ x = ∑ p, x p ^ 2 from sum_congr rfl fun i _ => (pow_two _).symm, x5]
  generalize natN a₂ a₃ = n₁ at *
  generalize natM a₂ a₃ = m₁ at *
  generalize natN a₄ a₅ = n₂ at *
  generalize natM a₄ a₅ = m₂ at *
  obtain ⟨lo, rfl⟩ : ∃ lo, m₁ = lo + 1 := ⟨m₁ - 1, by omega⟩
  obtain ⟨hi, rfl⟩ : ∃ hi, n₁ = hi + 1 := ⟨n₁ - 1, by omega⟩
  rw [show wallCols (hi + 1) (lo + 1) n₂ m₂ = Ico (lo + 1) (hi + 1) by unfold wallCols; congr 1 <;> omega] at x1 ⊢
  rw [show wallRows (hi + 1) (lo + 1) n₂ m₂ = Ico (lo + 1) (hi + 1) by
    unfold wallRows; congr 1 <;> omega] at x4 ⊢
  have qp : ∀ k, lo < k → k ≤ hi → 0 < wallQ n₂ m₂ k := fun k h1 h2 =>
    wallQ_pos (Nat.cast_nonneg _) (by exact_mod_cast (show m₂ < k + 2 by omega))
      (by exact_mod_cast (show k + 2 < n₂ by omega)) (by exact_mod_cast (show 0 < k by omega))
  have pp : ∀ k, lo < k → k < hi → 0 < wallP (hi + 1 : ℕ) (lo + 1 : ℕ) k := fun k h1 h2 =>
    wallP_pos (Nat.cast_nonneg _) (by exact_mod_cast (show lo + 1 < k + 1 by omega))
      (by exact_mod_cast (show k + 1 < hi + 1 by omega)) (Nat.cast_nonneg _)
  have hY : 0 ≤ ∑ k ∈ Ico (lo + 1) (hi + 1), y k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have col : ∀ c ∈ Ico (lo + 1) (hi + 1), X c ^ 2 ≤
      (((hi + 1 : ℕ) : ℝ) - c) / wallQ n₂ m₂ c * ∑ k ∈ Ico (lo + 1) (hi + 1), y k ^ 2 := by
    intro c hc
    rw [mem_Ico] at hc
    have h1 := path_down (lo := lo) (hi := hi) (x := X) (y := y) (p := fun k => √(wallP (hi + 1 : ℕ) (lo + 1 : ℕ) k))
      (q := fun k => √(wallQ n₂ m₂ k)) (φ := fun k => 1 / wallQ n₂ m₂ k)
      (fun k h1 h2 => one_div_pos.2 (qp k h1 h2)) (fun k h1 h2 => Real.sqrt_pos.2 (qp k h1 h2))
      (fun k h1 h2 => ?_) (x1 _ (by simp)) (fun k h1 h2 => x4 k (mem_Ico.2 ⟨h1, by omega⟩)) (hi - c) c
      (by omega) (by omega)
    · have e : ∑ k ∈ Ico c (hi + 1), 1 / (√(wallQ n₂ m₂ k) ^ 2 * (1 / wallQ n₂ m₂ k)) = ((hi + 1 : ℕ) : ℝ) - c := by
        rw [← Nat.cast_sub (by omega), ← Nat.card_Ico, card_eq_sum_ones, Nat.cast_sum]
        refine sum_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        have := qp k (by omega) (by omega)
        rw [sq_sqrt_pos this, mul_one_div_cancel this.ne', Nat.cast_one, div_one]
      rw [e] at h1
      refine h1.trans ?_
      rw [show 1 / wallQ n₂ m₂ c * (((hi + 1 : ℕ) : ℝ) - c) = (((hi + 1 : ℕ) : ℝ) - c) / wallQ n₂ m₂ c by ring]
      have h3 : (c : ℝ) ≤ ((hi + 1 : ℕ) : ℝ) := by exact_mod_cast hc.2.le
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (by omega) le_rfl)
        fun _ _ _ => sq_nonneg _) (div_nonneg (sub_nonneg.2 h3) (qp c (by omega) (by omega)).le)
    · have w1 := qp k h1 h2.le
      have w2 := qp (k + 1) (by omega) (by omega)
      rw [sq_sqrt_pos (pp k h1 h2), sq_sqrt_pos w1, mul_one_div_cancel w1.ne', mul_one_div, div_le_one w2]
      have := ratio_CR (n₁ := (hi + 1 : ℕ)) (m₁ := (lo + 1 : ℕ)) (n₂ := n₂) (m₂ := m₂) (k := k)
        (by exact_mod_cast (show 1 ≤ lo + 1 by omega)) (Nat.cast_nonneg _) (by exact_mod_cast t2.1)
        (by exact_mod_cast t1.2.1) (by exact_mod_cast (show lo + 1 ≤ k by omega))
        (by exact_mod_cast (show k + 2 ≤ hi + 1 by omega))
      rwa [Nat.cast_add_one k]
  refine (sum_le_sum col).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_wall_CR (by omega) t1.2.1 t2.1) hY

/-- **Lemma F.5 (iii).** -/
theorem bound_RR (h : EvenSum a₂ a₃ a₄ a₅) (ht : TypeRR 4 a₂ a₃ a₄ a₅ (-2) (-4)) :
    SminSqGe (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4))
      (1 / max (4 * sumS (natM a₂ a₃) / ((natN a₂ a₃ : ℝ) + natM a₂ a₃ + 1))
        (5 / 4 * (harmonic (natN a₄ a₅ - 3) : ℝ) / natN a₄ a₅)) := by
  have t1 := (startsRow_iff h).1 ht.1
  have t2 := (endsRow_iff h).1 ht.2
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  have hS := sumS_gt (natM a₂ a₃)
  refine smin_of_le (lt_max_of_lt_left (by positivity)) fun x => ?_
  obtain ⟨X, y, x1, x2, x3, x4⟩ := wall_path p1 p3 x
  have x5 := x2 fun _ => 1
  simp only [one_mul] at x5
  rw [x3, show x ⬝ᵥ x = ∑ p, x p ^ 2 from sum_congr rfl fun i _ => (pow_two _).symm, x5]
  generalize natN a₂ a₃ = n₁ at *
  generalize natM a₂ a₃ = m₁ at *
  generalize natN a₄ a₅ = n₂ at *
  generalize natM a₄ a₅ = m₂ at *
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = max m₁ (m₂ - 2) := ⟨_, rfl⟩
  obtain ⟨hi, rfl⟩ : ∃ hi, n₁ = hi + 1 := ⟨n₁ - 1, by omega⟩
  rw [show wallCols (hi + 1) m₁ n₂ m₂ = Ico (lo + 1) (hi + 1) by unfold wallCols; congr 1 <;> omega] at x1 ⊢
  rw [show wallRows (hi + 1) m₁ n₂ m₂ = Ico lo (hi + 1) by unfold wallRows; congr 1 <;> omega] at x4 ⊢
  have pp : ∀ k, lo ≤ k → k < hi → 0 < wallP (hi + 1 : ℕ) m₁ k := fun k h1 h2 =>
    wallP_pos (Nat.cast_nonneg _) (by exact_mod_cast (show m₁ < k + 1 by omega))
      (by exact_mod_cast (show k + 1 < hi + 1 by omega)) (Nat.cast_nonneg _)
  have qp : ∀ k, lo < k → k ≤ hi → 0 < wallQ n₂ m₂ k := fun k h1 h2 =>
    wallQ_pos (Nat.cast_nonneg _) (by exact_mod_cast (show m₂ < k + 2 by omega))
      (by exact_mod_cast (show k + 2 < n₂ by omega)) (by exact_mod_cast (show 0 < k by omega))
  refine path_tall (p := fun k => √(wallP (hi + 1 : ℕ) m₁ k)) (q := fun k => √(wallQ n₂ m₂ k)) (by omega)
    (fun k h1 h2 => Real.sqrt_pos.2 (pp k h1 h2)) (fun k h1 h2 => Real.sqrt_pos.2 (qp k h1 h2))
    (fun k h1 h2 => ?_) (x1 lo (by simp)) (x1 _ (by simp)) (fun k h1 h2 => x4 k (mem_Ico.2 ⟨h1, by omega⟩))
    (fun j h1 h2 => ?_) (fun j h1 h2 => ?_)
  · have w1 := qp k h1 (by omega)
    have w2 := qp (k + 1) (by omega) (by omega)
    rw [sq_sqrt_pos (pp k h1.le (by omega)), sq_sqrt_pos w1, sq_sqrt_pos w2,
      sq_sqrt_pos (pp (k + 1) (by omega) h2)]
    refine cross_of_dec w1 w2.le ?_
    rw [Nat.cast_add_one k]
    refine ratio_RR (Nat.cast_nonneg _) (by exact_mod_cast t2.1) ?_
      (by exact_mod_cast (show m₁ + 1 ≤ k by omega)) (by exact_mod_cast (show m₂ ≤ k + 1 by omega))
      (by exact_mod_cast (show k + 3 ≤ hi + 1 by omega))
    by_cases h3 : m₁ + 2 ≤ m₂
    · exact Or.inr (by exact_mod_cast h3)
    · refine Or.inl ⟨by exact_mod_cast (show m₁ = 0 by omega), ?_⟩
      rcases (show m₂ = 0 ∨ m₂ = 1 by omega) with h4 | h4
      · exact Or.inl (by exact_mod_cast h4)
      · exact Or.inr (by exact_mod_cast h4)
  · refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_))
      ((sum_wall_low (n := hi + 1) (m := m₁) (lo := lo) (j := j) (by omega) (by omega)).trans (le_max_left _ _))
    rw [mem_Ico] at hk
    rw [sq_sqrt_pos (pp k hk.1 (by omega))]
  · refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_))
      ((sum_wall_up (n₁ := hi + 1) (n₂ := n₂) (m₂ := m₂) (j := j) (by omega) t2.1 (by omega)).trans
        (le_max_right _ _))
    rw [mem_Ico] at hk
    rw [sq_sqrt_pos (qp k (by omega) (by omega))]

/-- The denominator of Lemma F.5 (iv); the second term is present only when `n₂ ≥ n₁`. -/
noncomputable def midDen (n₁ n₂ m₂ : ℕ) : ℝ :=
  if n₁ ≤ n₂ then max (4 / 3 * theta0 / ((n₁ : ℝ) + m₂ + 1)) (40 / 7 * (harmonic n₂ : ℝ) / (n₂ * (n₂ + 1)))
  else 4 / 3 * theta0 / ((n₁ : ℝ) + m₂ + 1)

/-- **Lemma F.5 (iv).** -/
theorem bound_mid (h : EvenSum a₂ a₃ a₄ a₅) (h1 : 1 ≤ natM a₄ a₅) (h2 : FarM (natM a₂ a₃) (natM a₄ a₅)) :
    SminSqGe (zBlock 4 a₂ a₃ a₄ a₅ 2 0) (1 / midDen (natN a₂ a₃) (natN a₄ a₅) (natM a₄ a₅)) := by
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  have hT := theta0_pos
  unfold FarM at h2
  have hD : 0 < midDen (natN a₂ a₃) (natN a₄ a₅) (natM a₄ a₅) := by
    unfold midDen
    split_ifs
    · exact lt_max_of_lt_left (by positivity)
    · positivity
  refine smin_of_le hD fun x => ?_
  obtain ⟨X, y, x1, x2, x3, x4⟩ := mid_path p1 p3 x
  rw [x3, x2]
  generalize natN a₂ a₃ = n₁ at *
  generalize natM a₂ a₃ = m₁ at *
  generalize natN a₄ a₅ = n₂ at *
  generalize natM a₄ a₅ = m₂ at *
  have hY : ∀ s : Finset ℕ, 0 ≤ ∑ k ∈ s, y k ^ 2 := fun s => sum_nonneg fun _ _ => sq_nonneg _
  have pp : ∀ k, m₂ ≤ k → k + 1 < n₁ → 0 < midB n₁ m₁ k := fun k h3 h4 =>
    midB_pos (Nat.cast_nonneg _) (by exact_mod_cast (show m₁ < k + 1 by omega))
      (by exact_mod_cast (show k + 1 < n₁ by omega)) (by exact_mod_cast (show 1 ≤ k by omega))
  have qp : ∀ k, m₂ < k → k < n₂ → 0 < midA n₂ m₂ k := fun k h3 h4 =>
    midA_pos (Nat.cast_nonneg _) (by exact_mod_cast h3) (by exact_mod_cast h4)
      (by exact_mod_cast (show 1 < k by omega))
  by_cases hn : n₁ ≤ n₂
  · -- both ends are rows
    rcases Nat.lt_or_ge m₂ n₁ with h5 | h5
    swap
    · rw [show midCols' n₁ m₁ n₂ m₂ = ∅ by unfold midCols'; exact Ico_eq_empty (by omega), sum_empty]
      exact mul_nonneg hD.le (hY _)
    obtain ⟨hi, rfl⟩ : ∃ hi, n₁ = hi + 1 := ⟨n₁ - 1, by omega⟩
    rw [show midCols' (hi + 1) m₁ n₂ m₂ = Ico (m₂ + 1) (hi + 1) by unfold midCols'; congr 1 <;> omega] at x1 ⊢
    rw [show midRows (hi + 1) m₁ n₂ m₂ = Ico m₂ (hi + 1) by unfold midRows; congr 1 <;> omega] at x4 ⊢
    unfold midDen
    rw [ite_eq_left hn]
    refine path_tall (p := fun k => √(midB (hi + 1 : ℕ) m₁ k)) (q := fun k => √(midA n₂ m₂ k)) (by omega)
      (fun k h3 h4 => Real.sqrt_pos.2 (pp k h3 (by omega))) (fun k h3 h4 => Real.sqrt_pos.2 (qp k h3 (by omega)))
      (fun k h3 h4 => ?_) (x1 m₂ (by simp)) (x1 _ (by simp)) (fun k h3 h4 => x4 k (mem_Ico.2 ⟨h3, by omega⟩))
      (fun j h3 h4 => ?_) (fun j h3 h4 => ?_)
    · have w1 := qp k h3 (by omega)
      have w2 := qp (k + 1) (by omega) (by omega)
      rw [sq_sqrt_pos (pp k h3.le (by omega)), sq_sqrt_pos w1, sq_sqrt_pos w2,
        sq_sqrt_pos (pp (k + 1) (by omega) (by omega))]
      refine cross_of_dec w1 w2.le ?_
      rw [Nat.cast_add_one k]
      exact ratio_mid_RR (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hn)
        (by exact_mod_cast (show m₁ ≤ m₂ by omega)) (by exact_mod_cast h1) (by exact_mod_cast (show m₂ + 1 ≤ k by omega))
        (by exact_mod_cast (show k + 3 ≤ hi + 1 by omega))
    · refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_))
        ((sum_mid_low (n₁ := hi + 1) (m₁ := m₁) (m₂ := m₂) (j := j) (by omega) (by omega)).trans (le_max_left _ _))
      rw [mem_Ico] at hk
      rw [sq_sqrt_pos (pp k hk.1 (by omega))]
    · refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_))
        ((sum_mid_up (n₁ := hi + 1) (n₂ := n₂) (m₂ := m₂) (j := j) h1 h3 hn).trans (le_max_right _ _))
      rw [mem_Ico] at hk
      rw [sq_sqrt_pos (qp k (by omega) (by omega))]
  · rw [show midCols' n₁ m₁ n₂ m₂ = Ico (m₂ + 1) (n₂ + 1) by unfold midCols'; congr 1 <;> omega] at x1 ⊢
    rw [show midRows n₁ m₁ n₂ m₂ = Ico m₂ n₂ by unfold midRows; congr 1 <;> omega] at x4 ⊢
    unfold midDen
    rw [ite_eq_right hn]
    refine (path_up_sum (p := fun k => √(midB n₁ m₁ k)) (q := fun k => √(midA n₂ m₂ k))
      (fun k h3 h4 => Real.sqrt_pos.2 (pp k h3 (by omega))) (fun k h3 h4 => ?_) (x1 m₂ (by simp))
      fun k h3 h4 => x4 k (mem_Ico.2 ⟨h3, h4⟩)).trans (mul_le_mul_of_nonneg_right ?_ (hY _))
    · rw [sq_sqrt_pos (pp k h3.le (by omega)), sq_sqrt_pos (qp k h3 h4)]
      exact ratio_mid_RC (Nat.cast_nonneg _) (by exact_mod_cast (show n₂ + 1 ≤ n₁ by omega))
        (by exact_mod_cast (show m₁ + 1 ≤ m₂ by omega)) (by exact_mod_cast (show m₂ + 1 ≤ k by omega))
        (by exact_mod_cast (show k + 1 ≤ n₂ by omega))
    · refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_))
        (sum_mid_low (n₁ := n₁) (m₁ := m₁) (m₂ := m₂) (j := n₂) (by omega) (by omega))
      rw [mem_Ico] at hk
      rw [sq_sqrt_pos (pp k hk.1 (by omega))]

end VolumeGap

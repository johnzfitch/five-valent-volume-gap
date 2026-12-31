/-
"The Volume Gap at Five-Valent Vertices", Appendix F (`appE_jtwo.tex`), Lemma F.6 (coupling and two stages).
-/
import VolumeGap.AppFBounds

namespace VolumeGap

open Matrix Finset

/-- `sup ‖M x‖² / ‖W x‖²` over the nonzero vectors. The supremum of the empty set (no columns) is `0`. -/
noncomputable def couplingSup {m l n : Type*} [Fintype m] [Fintype l] [Fintype n] (M : Matrix m n ℝ)
    (W : Matrix l n ℝ) : ℝ :=
  sSup {c | ∃ x : n → ℝ, x ≠ 0 ∧ c = ((M *ᵥ x) ⬝ᵥ (M *ᵥ x)) / ((W *ᵥ x) ⬝ᵥ (W *ᵥ x))}

section Sup

variable {m l n : Type*} [Fintype m] [Fintype l] [Fintype n] {M : Matrix m n ℝ} {W : Matrix l n ℝ}

lemma couplingSup_nonneg : 0 ≤ couplingSup M W :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ div_nonneg (dot_self_nonneg _) (dot_self_nonneg _)

lemma couplingSup_le {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ C * ((W *ᵥ x) ⬝ᵥ (W *ᵥ x))) : couplingSup M W ≤ C := by
  refine Real.sSup_le ?_ hC
  rintro _ ⟨x, -, rfl⟩
  exact div_le_of_le_mul₀ (dot_self_nonneg _) hC (h x)

lemma mulVec_sq_le (M : Matrix m n ℝ) (x : n → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ (∑ i, ∑ j, M i j ^ 2) * (x ⬝ᵥ x) := by
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  have h := sum_mul_sq_le_sq_mul_sq univ (M i) x
  have e : x ⬝ᵥ x = ∑ j, x j ^ 2 := sum_congr rfl fun j _ => (pow_two _).symm
  rw [e, ← pow_two]
  exact h

lemma le_couplingSup {c : ℝ} (hc : 0 < c) (hW : SminSqGe W c) (x : n → ℝ) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ couplingSup M W * ((W *ᵥ x) ⬝ᵥ (W *ᵥ x)) := by
  have hK : 0 ≤ ∑ i, ∑ j, M i j ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have pos : ∀ y : n → ℝ, y ≠ 0 → 0 < (W *ᵥ y) ⬝ᵥ (W *ᵥ y) := fun y hy =>
    lt_of_lt_of_le (mul_pos hc (dotProduct_self_pos hy)) (hW y)
  by_cases hx : x = 0
  · subst hx; simp
  rw [← div_le_iff₀ (pos x hx)]
  refine le_csSup ⟨(∑ i, ∑ j, M i j ^ 2) / c, ?_⟩ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [div_le_div_iff₀ (pos y hy) hc]
  calc _ ≤ (∑ i, ∑ j, M i j ^ 2) * (y ⬝ᵥ y) * c := mul_le_mul_of_nonneg_right (mulVec_sq_le M y) hc.le
    _ = (∑ i, ∑ j, M i j ^ 2) * (c * (y ⬝ᵥ y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hW y) hK

end Sup

variable {a₂ a₃ a₄ a₅ : ℕ}

/-- `Λ_c` at a column of `W₋`, for the pairs `(a₂, a₃)`, `(a₄, a₅)`. -/
noncomputable def lamAt (a₂ a₃ a₄ a₅ : ℕ) (c : ℝ) : ℝ :=
  lamC (pairN a₂ a₃) (pairM a₂ a₃) (pairN a₄ a₅) (pairM a₄ a₅) c

/-- `M₋ᵀ M₋ = (3/2) W₋ᵀ W₋ + diag Λ`. -/
lemma gram_two (a₂ a₃ a₄ a₅ : ℕ) :
    (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0)ᵀ * zBlock 4 a₂ a₃ a₄ a₅ (-2) 0 =
      (3 / 2 : ℝ) • ((zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4))ᵀ * zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) +
        Matrix.diagonal fun p : gridDiag 4 a₂ a₃ a₄ a₅ (-2) => lamAt a₂ a₃ a₄ a₅ (((p : ℤ × ℤ).1 : ℝ) / 2) := by
  have h := zBlock_gram_sub 4 a₂ a₃ a₄ a₅ (-2) (by norm_num)
  have e : gridF ((4 : ℕ) / 2) (((-2 : ℤ) : ℝ) / 2 + 1 / 2) / gridF ((4 : ℕ) / 2) (((-2 : ℤ) : ℝ) / 2 - 1 / 2) =
      3 / 2 := by unfold gridF; norm_num
  rw [e, sub_eq_iff_eq_add'] at h
  refine h.trans ?_
  congr 1
  exact congrArg Matrix.diagonal (funext fun p => zLambda_two p.2)

lemma coupling_eq (x : gridDiag 4 a₂ a₃ a₄ a₅ (-2) → ℝ) :
    (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0 *ᵥ x) ⬝ᵥ (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0 *ᵥ x) =
      3 / 2 * ((zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ x) ⬝ᵥ (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ x)) +
        ∑ p : gridDiag 4 a₂ a₃ a₄ a₅ (-2), lamAt a₂ a₃ a₄ a₅ (((p : ℤ × ℤ).1 : ℝ) / 2) * x p ^ 2 := by
  have e : ∀ {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (x : n → ℝ),
      (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ ((Mᵀ * M) *ᵥ x) := fun M x => by
    rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  rw [e, e, gram_two, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [mulVec_diagonal]; ring

/-- The coupling bound from any bounds `R_c` with `x_c² ≤ R_c ‖W₋ x‖²`. -/
lemma coupling_of_rows {R : gridDiag 4 a₂ a₃ a₄ a₅ (-2) → ℝ}
    (hR : ∀ x p, x p ^ 2 ≤ R p * ((zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ x) ⬝ᵥ (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ x)))
    (x : gridDiag 4 a₂ a₃ a₄ a₅ (-2) → ℝ) :
    (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0 *ᵥ x) ⬝ᵥ (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0 *ᵥ x) ≤
      (3 / 2 + ∑ p : gridDiag 4 a₂ a₃ a₄ a₅ (-2), max (lamAt a₂ a₃ a₄ a₅ (((p : ℤ × ℤ).1 : ℝ) / 2)) 0 * R p) *
        ((zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ x) ⬝ᵥ (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ x)) := by
  rw [coupling_eq, add_mul, sum_mul]
  refine add_le_add_right (sum_le_sum fun p _ => ?_) _
  calc _ ≤ max (lamAt a₂ a₃ a₄ a₅ (((p : ℤ × ℤ).1 : ℝ) / 2)) 0 * x p ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hR x p) (le_max_right _ _)

/-- **Lemma F.6, the coupling constant.** For a left inverse `E` of `W₋` (its inverse, if `W₋` is square) with the
row norms `R_c = ∑_k E_{ck}²`: `𝖢 ≤ 3/2 + ∑_c Λ⁺_c R_c`. -/
theorem coupling_le (E : Matrix (gridDiag 4 a₂ a₃ a₄ a₅ (-2)) (gridDiag 4 a₂ a₃ a₄ a₅ (-4)) ℝ)
    (hE : E * zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) = 1) :
    couplingSup (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0) (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) ≤
      3 / 2 + ∑ p : gridDiag 4 a₂ a₃ a₄ a₅ (-2), max (lamAt a₂ a₃ a₄ a₅ (((p : ℤ × ℤ).1 : ℝ) / 2)) 0 * ∑ k, E p k ^ 2 := by
  refine couplingSup_le ?_ (coupling_of_rows fun x p => ?_)
  · have : 0 ≤ ∑ p : gridDiag 4 a₂ a₃ a₄ a₅ (-2),
        max (lamAt a₂ a₃ a₄ a₅ (((p : ℤ × ℤ).1 : ℝ) / 2)) 0 * ∑ k, E p k ^ 2 :=
      sum_nonneg fun p _ => mul_nonneg (le_max_right _ _) (sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  · have e : x p = ∑ k, E p k * (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ x) k := by
      have h := congrFun (congrArg (fun M => M *ᵥ x) hE) p
      rw [one_mulVec, ← mulVec_mulVec] at h
      exact h.symm
    rw [e]
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_)
    congr 1
    exact sum_congr rfl fun _ _ => pow_two _

/-! ### Case C1 -/

lemma lamC_nonpos {n₁ m₁ n₂ m₂ c : ℝ} (hm : 0 ≤ m₁) (h1 : 1 ≤ c) (h2 : c + 1 ≤ n₁) (h3 : n₁ + 2 ≤ n₂)
    (h4 : (m₁ = 0 ∧ 0 ≤ m₂) ∨ (m₁ + 2 ≤ m₂ ∧ m₂ ≤ c + 1)) : lamC n₁ m₁ n₂ m₂ c ≤ 0 := by
  have hK : 0 ≤ lamK c := by unfold lamK; positivity
  have a1 : 2 * (2 * c ^ 2 + 4 * c + 1) ^ 2 ≤ (4 * c + 8) * lamK c := by
    unfold lamK
    have : 0 ≤ 8 * (c - 1) ^ 3 + 52 * (c - 1) ^ 2 + 104 * (c - 1) + 58 := by
      have : 0 ≤ c - 1 := by linarith
      positivity
    nlinarith
  have hm12 : m₁ ^ 2 ≤ m₂ ^ 2 := by rcases h4 with ⟨h, h'⟩ | ⟨h, -⟩ <;> nlinarith
  have a2 : (n₁ ^ 2 + m₁ ^ 2 - n₂ ^ 2 - m₂ ^ 2) * lamK c ≤ -(4 * c + 8) * lamK c :=
    mul_le_mul_of_nonneg_right (by nlinarith) hK
  have a3 : n₁ ^ 2 * m₁ ^ 2 * (c + 3) ≤ n₂ ^ 2 * m₂ ^ 2 * (c - 1) := by
    rcases h4 with ⟨rfl, -⟩ | ⟨h4, h5⟩
    · have : 0 ≤ n₂ ^ 2 * m₂ ^ 2 * (c - 1) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    · have b1 : m₁ ^ 2 * (c + 3) ≤ m₂ ^ 2 * (c - 1) := by
        have b2 : (m₁ + 2) ^ 2 * (c - 1) ≤ m₂ ^ 2 * (c - 1) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
        nlinarith [mul_nonneg hm (show 0 ≤ c - 1 - m₁ by linarith)]
      have b3 : n₁ ^ 2 ≤ n₂ ^ 2 := by nlinarith
      calc _ = n₁ ^ 2 * (m₁ ^ 2 * (c + 3)) := by ring
        _ ≤ n₂ ^ 2 * (m₂ ^ 2 * (c - 1)) := mul_le_mul b3 b1 (by positivity) (by positivity)
        _ = _ := by ring
  unfold lamC
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
  have : lamN n₁ m₁ n₂ m₂ c ≤ 0 := by
    unfold lamN
    nlinarith [sq_nonneg n₂, sq_nonneg m₂]
  linarith

/-- **Lemma F.6, case C1**: `Λ_c ≤ 0` at every column of `W₋`, so `𝖢 ≤ 3/2`. -/
theorem coupling_C1 (h : EvenSum a₂ a₃ a₄ a₅) (hc : CaseC1 a₂ a₃ a₄ a₅) :
    (∀ p ∈ gridDiag 4 a₂ a₃ a₄ a₅ (-2), lamAt a₂ a₃ a₄ a₅ ((p.1 : ℝ) / 2) ≤ 0) ∧
      couplingSup (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0) (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) ≤ 3 / 2 := by
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  obtain ⟨-, h2, h3⟩ := hc
  have key : ∀ p ∈ gridDiag 4 a₂ a₃ a₄ a₅ (-2), lamAt a₂ a₃ a₄ a₅ ((p.1 : ℝ) / 2) ≤ 0 := by
    intro p hp
    obtain ⟨c, hc, rfl⟩ := (mem_wallCols p1 p3).1 hp
    unfold lamAt
    rw [pairN_eq p1, pairM_eq p1, pairN_eq p3, pairM_eq p3]
    generalize natN a₂ a₃ = n₁ at *
    generalize natM a₂ a₃ = m₁ at *
    generalize natN a₄ a₅ = n₂ at *
    generalize natM a₄ a₅ = m₂ at *
    unfold wallCols at hc
    rw [mem_Ico] at hc
    unfold FarM at h3
    push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    refine lamC_nonpos (Nat.cast_nonneg _) (by exact_mod_cast (show 1 ≤ c by omega))
      (by exact_mod_cast (show c + 1 ≤ n₁ by omega)) (by exact_mod_cast h2) ?_
    rcases h3 with h3 | ⟨h3, -⟩
    · exact Or.inr ⟨by exact_mod_cast h3, by exact_mod_cast (show m₂ ≤ c + 1 by omega)⟩
    · exact Or.inl ⟨by exact_mod_cast h3, Nat.cast_nonneg _⟩
  refine ⟨key, couplingSup_le (by norm_num) fun x => ?_⟩
  rw [coupling_eq]
  have : ∑ p : gridDiag 4 a₂ a₃ a₄ a₅ (-2), lamAt a₂ a₃ a₄ a₅ (((p : ℤ × ℤ).1 : ℝ) / 2) * x p ^ 2 ≤ 0 :=
    sum_nonpos fun p _ => mul_nonpos_of_nonpos_of_nonneg (key p p.2) (sq_nonneg _)
  linarith

/-! ### Case C3 -/

/-- The `n`-ratio `ν_t = (n₂² - (t + 2)²) / (n₁² - (t + 1)²)` of the same-row ratio `q_t² / p_t²`. -/
noncomputable def nuT (n₁ n₂ : ℕ) (t : ℝ) : ℝ := ((n₂ : ℝ) ^ 2 - (t + 2) ^ 2) / ((n₁ : ℝ) ^ 2 - (t + 1) ^ 2)

/-- The function with `ν_t = 𝒢(t + 1) / 𝒢(t)` in the three cases `n₂ = n₁ - 1`, `n₁`, `n₁ + 1`. -/
def telG (n₁ n₂ : ℕ) (t : ℝ) : ℝ :=
  if n₂ < n₁ then ((n₂ : ℝ) - t) * ((n₂ : ℝ) - t - 1)
  else if n₂ = n₁ then ((n₂ : ℝ) - t - 1) * ((n₂ : ℝ) + t + 1)
  else ((n₂ : ℝ) + t) * ((n₂ : ℝ) + t + 1)

/-- The explicit `𝖶` of Lemma F.6: `∑_c Λ⁺_c R_c` over the columns of `W₋`, with
`R_c = (𝒢(c) / c) ∑_{k < c} (k + 1) / (𝒢(k + 1) p_k²)` over its rows `k`. -/
noncomputable def bigW (n₁ m₁ n₂ m₂ : ℕ) : ℝ :=
  ∑ c ∈ wallCols n₁ m₁ n₂ m₂, max (lamC n₁ m₁ n₂ m₂ c) 0 *
    (telG n₁ n₂ c / c * ∑ k ∈ Ico (max m₁ (m₂ - 2)) c, ((k : ℝ) + 1) / (telG n₁ n₂ (k + 1) * wallP n₁ m₁ k))

lemma telG_pos {n₁ n₂ : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h : t + 2 ≤ n₂) : 0 < telG n₁ n₂ t := by
  unfold telG
  split_ifs <;> exact mul_pos (by linarith) (by linarith)

lemma telG_mul {n₁ n₂ : ℕ} (h1 : n₁ ≤ n₂ + 1) (h2 : n₂ ≤ n₁ + 1) (t : ℝ) :
    ((n₂ : ℝ) ^ 2 - (t + 2) ^ 2) * telG n₁ n₂ t = ((n₁ : ℝ) ^ 2 - (t + 1) ^ 2) * telG n₁ n₂ (t + 1) := by
  unfold telG
  rcases (show n₁ = n₂ + 1 ∨ n₂ = n₁ ∨ n₂ = n₁ + 1 by omega) with rfl | rfl | rfl
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; push_cast; ring
  · rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    push_cast; ring

/-- The `m`-part of the ratio. -/
lemma mpart {m₁ m₂ k : ℝ} (hm : 0 ≤ m₁) (h0 : m₁ + 2 ≤ m₂ ∨ (m₁ = 0 ∧ m₂ = 1)) (h1 : m₁ + 1 ≤ k) :
    ((k + 2) ^ 2 - m₂ ^ 2) * (k + 1) ≤ ((k + 1) ^ 2 - m₁ ^ 2) * (k + 3) := by
  rcases h0 with h0 | ⟨rfl, rfl⟩
  · have h5 : (m₁ + 2) ^ 2 * (k + 1) ≤ m₂ ^ 2 * (k + 1) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    nlinarith [mul_nonneg hm (show 0 ≤ k - m₁ by linarith)]
  · nlinarith

lemma ratio_C3 {n₁ m₁ n₂ m₂ : ℕ} {k : ℝ} (hn2 : n₂ ≤ n₁ + 1) (h0 : FarM m₁ m₂)
    (h1 : (m₁ : ℝ) + 1 ≤ k) (h3 : k + 3 ≤ n₂) :
    wallQ n₂ m₂ k ≤ nuT n₁ n₂ k * (k / (k + 1)) * wallP n₁ m₁ k := by
  have hm : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg _
  have hk : 1 ≤ k := by linarith
  have g2 : (n₂ : ℝ) ≤ n₁ + 1 := by exact_mod_cast hn2
  have a := mpart (m₂ := m₂) hm (h0.imp (fun h => by exact_mod_cast h) fun h => by exact_mod_cast h) h1
  have hN : 0 < (n₁ : ℝ) ^ 2 - (k + 1) ^ 2 := by nlinarith
  have e1 : nuT n₁ n₂ k * (k / (k + 1)) * wallP n₁ m₁ k =
      ((n₂ : ℝ) ^ 2 - (k + 2) ^ 2) * k / (2 * (2 * k + 3) * (k + 1)) *
        (((k + 1) ^ 2 - (m₁ : ℝ) ^ 2) * (k + 3)) := by
    unfold nuT wallP chainP; field_simp
  have e2 : wallQ n₂ m₂ k = ((n₂ : ℝ) ^ 2 - (k + 2) ^ 2) * k / (2 * (2 * k + 3) * (k + 1)) *
        (((k + 2) ^ 2 - (m₂ : ℝ) ^ 2) * (k + 1)) := by
    unfold wallQ chainP; field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left a (div_nonneg (mul_nonneg (by nlinarith) (by linarith)) (by positivity))

lemma nuT_eq {n₁ n₂ : ℕ} (hn1 : n₁ ≤ n₂ + 1) (hn2 : n₂ ≤ n₁ + 1) {t : ℝ} (h0 : 0 ≤ t) (h3 : t + 3 ≤ n₂) :
    nuT n₁ n₂ t = telG n₁ n₂ (t + 1) / telG n₁ n₂ t := by
  have g2 : (n₂ : ℝ) ≤ n₁ + 1 := by exact_mod_cast hn2
  unfold nuT
  rw [div_eq_div_iff (by nlinarith) (telG_pos h0 (by linarith)).ne', telG_mul hn1 hn2, mul_comm]

/-- In case C3 the chain `W₋` is of type RC. -/
lemma C3_typeRC (h : EvenSum a₂ a₃ a₄ a₅) (hc : CaseC3 a₂ a₃ a₄ a₅) : TypeRC 4 a₂ a₃ a₄ a₅ (-2) (-4) := by
  unfold TypeRC
  rw [startsRow_iff h, endsCol_iff h]
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  obtain ⟨-, h2, h3⟩ := hc
  unfold FarM at h3
  omega

/-- **Lemma F.6, case C3**: `𝖢 ≤ 3/2 + 𝖶`. -/
theorem coupling_C3 (h : EvenSum a₂ a₃ a₄ a₅) (hc : CaseC3 a₂ a₃ a₄ a₅) :
    couplingSup (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0) (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) ≤
      3 / 2 + bigW (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅) := by
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3, q4⟩ := h
  have k1 := natNM p1 q1 q2
  have k2 := natNM p3 q3 q4
  obtain ⟨-, ⟨hn1, hn2⟩, h3⟩ := hc
  have wp : ∀ n₁ m₁ n₂ m₂ k : ℕ, k ∈ Ico (max m₁ (m₂ - 2)) (n₂ - 2) → n₂ ≤ n₁ + 1 → 0 < wallP n₁ m₁ k := by
    intro n₁ m₁ n₂ m₂ k hk hn
    rw [mem_Ico] at hk
    exact wallP_pos (Nat.cast_nonneg _) (by exact_mod_cast (show m₁ < k + 1 by omega))
      (by exact_mod_cast (show k + 1 < n₁ by omega)) (Nat.cast_nonneg _)
  refine couplingSup_le ?_ fun x => ?_
  · have : 0 ≤ bigW (natN a₂ a₃) (natM a₂ a₃) (natN a₄ a₅) (natM a₄ a₅) := by
      unfold bigW
      refine sum_nonneg fun c hc => mul_nonneg (le_max_right _ _) ?_
      unfold wallCols at hc
      rw [mem_Ico] at hc
      refine mul_nonneg (div_nonneg (telG_pos (Nat.cast_nonneg _)
        (by exact_mod_cast (show c + 2 ≤ natN a₄ a₅ by omega))).le (Nat.cast_nonneg _)) (sum_nonneg fun k hk => ?_)
      have hk' := mem_Ico.1 hk
      have g1 := wp _ _ _ _ k (mem_Ico.2 ⟨hk'.1, by omega⟩) hn2
      have g2 := telG_pos (n₁ := natN a₂ a₃) (n₂ := natN a₄ a₅) (t := (k : ℝ) + 1) (by positivity)
        (by exact_mod_cast (show k + 1 + 2 ≤ natN a₄ a₅ by omega))
      positivity
    linarith
  · obtain ⟨X, y, x1, x2, x3, x4⟩ := wall_path p1 p3 x
    rw [coupling_eq, x2 (lamAt a₂ a₃ a₄ a₅), x3]
    unfold lamAt
    rw [pairN_eq p1, pairM_eq p1, pairN_eq p3, pairM_eq p3]
    unfold FarM at h3
    generalize natN a₂ a₃ = n₁ at *
    generalize natM a₂ a₃ = m₁ at *
    generalize natN a₄ a₅ = n₂ at *
    generalize natM a₄ a₅ = m₂ at *
    rw [add_mul]
    refine add_le_add_right ?_ _
    unfold bigW
    rw [sum_mul]
    obtain ⟨lo, hlo⟩ : ∃ lo, lo = max m₁ (m₂ - 2) := ⟨_, rfl⟩
    rw [← hlo]
    obtain ⟨hi, hhi⟩ : ∃ hi, hi + 2 = n₂ := ⟨n₂ - 2, by omega⟩
    rw [show wallCols n₁ m₁ n₂ m₂ = Ico (lo + 1) (hi + 1) by unfold wallCols; congr 1 <;> omega] at x1 ⊢
    rw [show wallRows n₁ m₁ n₂ m₂ = Ico lo hi by unfold wallRows; congr 1 <;> omega] at x4 ⊢
    have pp : ∀ k, lo ≤ k → k < hi → 0 < wallP n₁ m₁ k := fun k h1 h2 =>
      wp n₁ m₁ n₂ m₂ k (mem_Ico.2 (by omega)) hn2
    have qp : ∀ k, lo < k → k < hi → 0 < wallQ n₂ m₂ k := fun k h1 h2 =>
      wallQ_pos (Nat.cast_nonneg _) (by exact_mod_cast (show m₂ < k + 2 by omega))
        (by exact_mod_cast (show k + 2 < n₂ by omega)) (by exact_mod_cast (show 0 < k by omega))
    have Gp : ∀ k : ℕ, k ≤ hi → 0 < telG n₁ n₂ k := fun k h1 =>
      telG_pos (Nat.cast_nonneg _) (by exact_mod_cast (show k + 2 ≤ n₂ by omega))
    refine sum_le_sum fun c hc => ?_
    rw [mem_Ico] at hc
    have key := path_up (lo := lo) (hi := hi) (x := X) (y := y) (q := fun k => √(wallQ n₂ m₂ k))
      (p := fun k => √(wallP n₁ m₁ k)) (φ := fun k => telG n₁ n₂ k / k)
      (fun k h1 h2 => div_pos (Gp k h2) (by exact_mod_cast (show 0 < k by omega)))
      (fun k h1 h2 => Real.sqrt_pos.2 (pp k h1 h2)) (fun k h1 h2 => ?_) (x1 lo (by simp))
      (fun k h1 h2 => x4 k (mem_Ico.2 ⟨h1, h2⟩)) c (by omega) (by omega)
    · have e : ∑ k ∈ Ico lo c, 1 / (√(wallP n₁ m₁ k) ^ 2 * (telG n₁ n₂ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))) =
          ∑ k ∈ Ico lo c, ((k : ℝ) + 1) / (telG n₁ n₂ ((k : ℝ) + 1) * wallP n₁ m₁ k) := by
        refine sum_congr rfl fun k hk => ?_
        rw [mem_Ico] at hk
        have g1 := pp k hk.1 (by omega)
        have g2 := Gp (k + 1) (by omega)
        rw [sq_sqrt_pos g1]
        rw [Nat.cast_add_one] at g2 ⊢
        field_simp
      rw [e] at key
      have hR : 0 ≤ telG n₁ n₂ c / c *
          ∑ k ∈ Ico lo c, ((k : ℝ) + 1) / (telG n₁ n₂ ((k : ℝ) + 1) * wallP n₁ m₁ k) := by
        refine mul_nonneg (div_nonneg (Gp c (by omega)).le (Nat.cast_nonneg _)) (sum_nonneg fun k hk => ?_)
        rw [mem_Ico] at hk
        have g1 := pp k hk.1 (by omega)
        have g2 := Gp (k + 1) (by omega)
        rw [Nat.cast_add_one] at g2
        positivity
      have key2 := key.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (Ico_subset_Ico le_rfl (show c ≤ hi by omega)) fun _ _ _ => sq_nonneg _) hR)
      calc _ ≤ max (lamC n₁ m₁ n₂ m₂ c) 0 * X c ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left key2 (le_max_right _ _)
    · have g1 := pp k h1.le h2
      have g2 := Gp k h2.le
      have g3 := Gp (k + 1) h2
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hk1 : (m₁ : ℝ) + 1 ≤ k := by exact_mod_cast (show m₁ + 1 ≤ k by omega)
      have hk3 : (k : ℝ) + 3 ≤ n₂ := by exact_mod_cast (show k + 3 ≤ n₂ by omega)
      have r := ratio_C3 hn2 h3 hk1 hk3
      rw [nuT_eq hn1 hn2 hk0.le hk3] at r
      rw [sq_sqrt_pos g1, sq_sqrt_pos (qp k h1 h2)]
      rw [Nat.cast_add_one] at g3 ⊢
      refine (mul_le_mul_of_nonneg_right r (div_pos g2 hk0).le).trans (le_of_eq ?_)
      field_simp

/-! ### Two stages -/

/-- The class `C = {d = ±1}` of columns for `j₁ = 2`: `B` splits as in the display before Lemma F.3. -/
theorem split_two (x : colourSites 4 a₂ a₃ a₄ a₅ 1 → ℝ) :
    (bBlock 4 a₂ a₃ a₄ a₅ 1 *ᵥ x) ⬝ᵥ (bBlock 4 a₂ a₃ a₄ a₅ 1 *ᵥ x) =
      (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ diagPart x (-2)) ⬝ᵥ (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ diagPart x (-2)) +
      ∑ r, ((zBlock 4 a₂ a₃ a₄ a₅ (-2) 0 *ᵥ diagPart x (-2)) r + (zBlock 4 a₂ a₃ a₄ a₅ 2 0 *ᵥ diagPart x 2) r) ^ 2 +
      (zBlock 4 a₂ a₃ a₄ a₅ 2 4 *ᵥ diagPart x 2) ⬝ᵥ (zBlock 4 a₂ a₃ a₄ a₅ 2 4 *ᵥ diagPart x 2) := by
  rw [bBlock_norm_sq, show (Icc (-((4 : ℕ) : ℤ)) ((4 : ℕ) : ℤ)).filter (fun ρ => (ρ + ((4 : ℕ) : ℤ)) / 2 % 2 = 1 - 1) =
    {-4, -3, 0, 1, 4} by decide]
  have odd : ∀ ρ : ℤ, ρ % 2 = 1 → IsEmpty (gridDiag 4 a₂ a₃ a₄ a₅ ρ) := fun ρ h => ⟨fun p => by
    obtain ⟨h1, h2⟩ := mem_diag.1 p.2
    have := (mem_gridSite.1 h1).2.2.2.2.2
    omega⟩
  have := odd (-3) (by norm_num)
  have := odd 1 (by norm_num)
  have e1 : IsEmpty (gridDiag 4 a₂ a₃ a₄ a₅ (-4 - 2)) := diag_empty (by norm_num)
  have e2 : IsEmpty (gridDiag 4 a₂ a₃ a₄ a₅ (4 + 2)) := diag_empty (by norm_num)
  have z1 : zBlock 4 a₂ a₃ a₄ a₅ (-4 - 2) (-4) *ᵥ diagPart x (-4 - 2) = 0 := by
    funext r; exact Fintype.sum_empty _
  have z2 : zBlock 4 a₂ a₃ a₄ a₅ (4 + 2) 4 *ᵥ diagPart x (4 + 2) = 0 := by
    funext r; exact Fintype.sum_empty _
  let f : ℤ → ℝ := fun ρ => ∑ r : gridDiag 4 a₂ a₃ a₄ a₅ ρ,
    ((zBlock 4 a₂ a₃ a₄ a₅ (ρ - 2) ρ *ᵥ diagPart x (ρ - 2)) r +
      (zBlock 4 a₂ a₃ a₄ a₅ (ρ + 2) ρ *ᵥ diagPart x (ρ + 2)) r) ^ 2
  have f3 : f (-3) = 0 := Fintype.sum_empty _
  have f1 : f 1 = 0 := Fintype.sum_empty _
  have f4 : f (-4) = (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ diagPart x (-2)) ⬝ᵥ
      (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ diagPart x (-2)) := by
    refine sum_congr rfl fun r _ => ?_
    rw [z1, Pi.zero_apply, zero_add, pow_two]
    rfl
  have f5 : f 4 = (zBlock 4 a₂ a₃ a₄ a₅ 2 4 *ᵥ diagPart x 2) ⬝ᵥ (zBlock 4 a₂ a₃ a₄ a₅ 2 4 *ᵥ diagPart x 2) := by
    refine sum_congr rfl fun r _ => ?_
    rw [z2, Pi.zero_apply, add_zero, pow_two]
    rfl
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  change f (-4) + (f (-3) + (f 0 + (f 1 + f 4))) = _
  rw [f3, f1, f4, f5, zero_add, zero_add, ← add_assoc]
  rfl

/-- **Lemma F.6, the two stages.** `λ₀` is any positive number (the paper takes `λ₀ = (4.5579607 / 8)²`). -/
theorem two_stage {lam₀ lamW lamM Cbar : ℝ} (h0 : 0 < lam₀) (hWl : lam₀ < lamW)
    (hW : SminSqGe (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) lamW) (hM : SminSqGe (zBlock 4 a₂ a₃ a₄ a₅ 2 0) lamM)
    (hC : couplingSup (zBlock 4 a₂ a₃ a₄ a₅ (-2) 0) (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4)) ≤ Cbar)
    (hL : lam₀ * (1 + Cbar * lamW / (lamW - lam₀)) ≤ lamM) :
    SminSqGe (bBlock 4 a₂ a₃ a₄ a₅ 1) lam₀ := by
  intro x
  have hW0 : 0 < lamW := h0.trans hWl
  have hC0 : 0 ≤ Cbar := couplingSup_nonneg.trans hC
  have hD : ∀ p ∈ colourSites 4 a₂ a₃ a₄ a₅ 1, p.1 - p.2 ∈ ({-2, 2} : Finset ℤ) := fun p hp => by
    obtain ⟨h1, h2⟩ := mem_colour.1 hp
    have h3 := (mem_gridSite.1 h1).2.2
    simp only [mem_insert, mem_singleton]
    push_cast at h2 h3
    omega
  rw [split_two, sum_colour_eq hD, sum_insert (by decide), sum_singleton]
  generalize diagPart x (-2) = xm
  generalize diagPart x 2 = xp
  have w1 := hW xm
  have w2 := hM xp
  have w3 := (le_couplingSup (M := zBlock 4 a₂ a₃ a₄ a₅ (-2) 0) hW0 hW xm).trans
    (mul_le_mul_of_nonneg_right hC (dot_self_nonneg _))
  have w4 := dot_self_nonneg (zBlock 4 a₂ a₃ a₄ a₅ 2 4 *ᵥ xp)
  have w5 := dot_self_nonneg xm
  have w6 := dot_self_nonneg xp
  have sq : ∀ v : gridDiag 4 a₂ a₃ a₄ a₅ 0 → ℝ, v ⬝ᵥ v = ∑ r, v r ^ 2 := fun v =>
    sum_congr rfl fun r _ => (pow_two _).symm
  rw [sq] at w2 w3
  generalize zBlock 4 a₂ a₃ a₄ a₅ (-2) 0 *ᵥ xm = b at *
  generalize zBlock 4 a₂ a₃ a₄ a₅ 2 0 *ᵥ xp = a at *
  generalize (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ xm) ⬝ᵥ (zBlock 4 a₂ a₃ a₄ a₅ (-2) (-4) *ᵥ xm) = Y at *
  have hd : 0 < lamW - lam₀ := by linarith
  have hY : lam₀ * (xm ⬝ᵥ xm) ≤ lam₀ / lamW * Y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hW0]
    nlinarith
  have hY0 : 0 ≤ Y := (mul_nonneg hW0.le w5).trans w1
  suffices h : lam₀ * (xp ⬝ᵥ xp) - (1 - lam₀ / lamW) * Y ≤ ∑ r, (b r + a r) ^ 2 by linarith
  have hl1 : 0 ≤ 1 - lam₀ / lamW := sub_nonneg.2 ((div_le_one hW0).2 hWl.le)
  rcases hC0.eq_or_lt with hz | hpos
  · -- no coupling
    rw [← hz, zero_mul] at w3
    have hb : ∀ r, b r = 0 := fun r => by
      have := (sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg (b r)).1
        (le_antisymm w3 (sum_nonneg fun r _ => sq_nonneg _)) r (mem_univ r)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [← hz, zero_mul, zero_div, add_zero, mul_one] at hL
    simp only [hb, zero_add]
    nlinarith [mul_nonneg hl1 hY0, mul_le_mul_of_nonneg_right hL w6]
  · have hq : 0 < Cbar * lamW / (lamW - lam₀) := by positivity
    have hM0 : lam₀ < lamM := by nlinarith
    have hM1 : 0 < lamM := h0.trans hM0
    -- the parameter `θ` with `1 - θ = λ₀ / λ_M`
    have hθ : 0 < 1 - lam₀ / lamM := sub_pos.2 ((div_lt_one hM1).2 hM0)
    have s1 : ∀ r, lam₀ / lamM * a r ^ 2 - lam₀ / (lamM - lam₀) * b r ^ 2 ≤ (b r + a r) ^ 2 := fun r => by
      have h := weighted_sq (a r) (b r) hθ
      have e : (1 - lam₀ / lamM)⁻¹ - 1 = lam₀ / (lamM - lam₀) := by
        have h1 : lamM - lam₀ ≠ 0 := by linarith
        rw [show 1 - lam₀ / lamM = (lamM - lam₀) / lamM by field_simp, inv_div]
        field_simp
        ring
      rw [e, sub_sub_cancel] at h
      linarith
    have s2 := sum_le_sum fun r (_ : r ∈ (univ : Finset (gridDiag 4 a₂ a₃ a₄ a₅ 0))) => s1 r
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at s2
    refine le_trans ?_ s2
    have t1 : lam₀ * (xp ⬝ᵥ xp) ≤ lam₀ / lamM * ∑ r, a r ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hM1]
      nlinarith
    have t2 : lam₀ / (lamM - lam₀) * ∑ r, b r ^ 2 ≤ (1 - lam₀ / lamW) * Y := by
      have hr : lam₀ / (lamM - lam₀) * Cbar ≤ 1 - lam₀ / lamW := by
        have h1 : lam₀ * (Cbar * lamW / (lamW - lam₀)) ≤ lamM - lam₀ := by linarith
        have h2 : lam₀ * Cbar * lamW ≤ (lamM - lam₀) * (lamW - lam₀) := by
          rw [← mul_div_assoc, div_le_iff₀ hd] at h1; linarith
        rw [div_mul_eq_mul_div, one_sub_div hW0.ne', div_le_div_iff₀ (by linarith) hW0]
        linarith
      calc _ ≤ lam₀ / (lamM - lam₀) * (Cbar * Y) :=
            mul_le_mul_of_nonneg_left w3 (div_pos h0 (by linarith)).le
        _ = lam₀ / (lamM - lam₀) * Cbar * Y := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr hY0
    linarith

end VolumeGap

/-
The gap and the number of the levels of the finite operators, from `SquareRootGrowth.diameter_any_order`, and the comparison of the two
scales `2a` and `J √B`.
-/
import HalfStrip.OperatorMatrix
import HalfStrip.Cells
import SquareRootGrowth.Main

namespace HalfStrip.Op

open Set VolumeGap

variable {m dn : ℕ} {lam : ℤ} {S o₂ o₃ o₄ o₅ : ℕ}

/-- The four spins of a pattern are close to `a`. -/
lemma pattern_near (h : IsFamily m dn lam S o₂ o₃ o₄ o₅) {x : ℕ} (hx : x = o₂ ∨ x = o₃ ∨ x = o₄ ∨ x = o₅) :
    |(x : ℝ) - pairSum o₂ o₃| ≤ m + dn + |(lam : ℝ)| + 1 := by
  obtain ⟨-, -, h1, h2, h3⟩ := h
  have h4 : |2 * (x : ℤ) - (o₂ + o₃ + 2)| ≤ 2 * (m + dn + |lam| + 1) := by
    rw [abs_le]
    have := le_abs_self lam
    have := neg_abs_le lam
    have a1 := abs_le.1 h1.le
    have a2 := abs_le.1 h2.le
    generalize |lam| = L at *
    clear h1 h2
    rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> omega
  have h5 : |2 * (x : ℝ) - (o₂ + o₃ + 2)| ≤ 2 * (m + dn + |(lam : ℝ)| + 1) := by exact_mod_cast h4
  have e : 2 * (x : ℝ) - (o₂ + o₃ + 2) = 2 * (x - pairSum o₂ o₃) := by unfold pairSum; ring
  rw [e, abs_mul, abs_two] at h5
  linarith

theorem finite_gap' (m dn : ℕ) (lam : ℤ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (N : ℕ) : ∃ κ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ,
    IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → ratio S o₂ o₃ ∈ Icc c₀ c₁ →
      (∃ x, N ≤ SquareRootGrowth.levelCount (gridMatrix 2 2 S o₂ o₃ o₄ o₅) x) ∧
        ∀ i, (∃ x, i < SquareRootGrowth.levelCount (gridMatrix 2 2 S o₂ o₃ o₄ o₅) x) →
          κ ≤ level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * pairSum o₂ o₃) := by
  set D : ℕ := 2 * (m + dn + lam.natAbs + 1) with hD
  have hDr : (D : ℝ) = 2 * (m + dn + |(lam : ℝ)| + 1) := by rw [hD]; push_cast [Nat.cast_natAbs]; ring
  obtain ⟨⟨κ, hκ, b₀, hgap⟩, hlev, -⟩ := SquareRootGrowth.diameter_any_order D (half_pos h0) (show c₀ / 2 < 2 * |c₁| + c₀ by linarith [abs_nonneg c₁])
  obtain ⟨C, b₁, hlev⟩ := hlev N
  refine ⟨κ * c₀ / 16, by positivity, max (max (D + b₀) (D + b₁)) (max (2 * D) (1 / c₀ ^ 2)), fun S o₂ o₃ o₄ o₅ hF ha hr => ?_⟩
  set a := pairSum o₂ o₃ with had
  have ha0 : 0 < a := by rw [had]; unfold pairSum; positivity
  have ha1 : (D : ℝ) + b₀ ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ha)
  have ha2 : (D : ℝ) + b₁ ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ha)
  have ha3 : 2 * (D : ℝ) ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have ha4 : 1 / c₀ ^ 2 ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  -- the increasing order
  let f : Fin 4 → ℕ := ![o₂, o₃, o₄, o₅]
  obtain ⟨σ, o, hmono, hof, hfo⟩ : ∃ (σ : Equiv.Perm (Fin 4)) (o : Fin 4 → ℕ), Monotone o ∧ (∀ i, o (σ⁻¹ i) = f i) ∧ ∀ i, o i = f (σ i) :=
    ⟨Tuple.sort f, f ∘ Tuple.sort f, Tuple.monotone_sort f, fun i => by simp, fun _ => rfl⟩
  have hnear : ∀ i, |(o i : ℝ) - a| ≤ D / 2 := fun i => by
    have h1 : ∀ j, f j = o₂ ∨ f j = o₃ ∨ f j = o₄ ∨ f j = o₅ := fun j => by fin_cases j <;> simp [f]
    have := pattern_near hF (h1 (σ i))
    rw [hDr, hfo]; exact this.trans (by linarith)
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  obtain ⟨n1, n2⟩ := abs_le.1 (hnear 1)
  have hsum : o 0 + o 1 + o 2 + o 3 = o₂ + o₃ + o₄ + o₅ := by
    have h1 := Equiv.sum_comp σ f
    simp only [Fin.sum_univ_four, ← hfo] at h1
    exact h1
  set u := √a with hu
  have hu0 : 0 < u := Real.sqrt_pos.2 ha0
  have huu : u ^ 2 = a := Real.sq_sqrt ha0.le
  have hK : ((S : ℝ) + 1) / 2 = ratio S o₂ o₃ * u := by unfold ratio; rw [div_mul_cancel₀ _ hu0.ne']
  set v := √((o 1 : ℝ) / 2) with hv
  have hvv : v ^ 2 = (o 1 : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hvu : v ≤ u := by
    refine Real.sqrt_le_sqrt ?_; linarith
  have huv : u ≤ 2 * v := by
    refine (pow_le_pow_iff_left₀ hu0.le (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, huu, hvv]; linarith
  have hcu : 1 ≤ c₀ * u := by
    refine (one_le_sq_iff₀ (by positivity)).1 ?_
    rw [mul_pow, huu]
    rw [div_le_iff₀ (by positivity)] at ha4; linarith
  have hr1 : c₀ * u ≤ ratio S o₂ o₃ * u := mul_le_mul_of_nonneg_right hr.1 hu0.le
  have hr2 : ratio S o₂ o₃ * u ≤ |c₁| * u := mul_le_mul_of_nonneg_right (hr.2.trans (le_abs_self _)) hu0.le
  have hS1 : c₀ / 2 * u ≤ (S : ℝ) / 2 := by linarith
  have hS2 : (S : ℝ) / 2 ≤ |c₁| * u := by linarith
  have hwin : SquareRootGrowth.InWindow D (c₀ / 2) (2 * |c₁| + c₀) S (o 0) (o 1) (o 2) (o 3) := by
    refine ⟨hmono (by decide), hmono (by decide), hmono (by decide), ?_, ?_, ?_, ?_⟩
    · have h1 := abs_le.1 (hnear 0)
      have h2 := abs_le.1 (hnear 3)
      have h3 : (o 3 : ℝ) ≤ o 0 + D := by linarith
      exact_mod_cast h3
    · have := hF.2.1; omega
    · exact (mul_le_mul_of_nonneg_left hvu (by positivity)).trans hS1
    · have := mul_le_mul_of_nonneg_left huv (abs_nonneg c₁)
      have := mul_nonneg h0.le hv0
      linarith
  have hb0 : b₀ ≤ o 1 := by
    have : (b₀ : ℝ) ≤ o 1 := by linarith
    exact_mod_cast this
  have hb1 : b₁ ≤ o 1 := by
    have : (b₁ : ℝ) ≤ o 1 := by linarith
    exact_mod_cast this
  have hg := (hgap S o σ⁻¹ hb0 hwin).2
  have hl := hlev S o σ⁻¹ hb1 hwin
  rw [hof, hof, hof, hof] at hg hl
  change N ≤ SquareRootGrowth.levelCount (gridMatrix 2 2 S o₂ o₃ o₄ o₅) _ at hl
  change GapAtLeast (gridMatrix 2 2 S o₂ o₃ o₄ o₅) _ at hg
  refine ⟨⟨_, hl⟩, fun i hi => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (le_csInf hi fun x hx => exists_level_le hx hg)
  calc κ * c₀ / 16 * (2 * a) = κ * (c₀ / 2 * u) * (u / 4) := by rw [← huu]; ring
    _ ≤ κ * ((S : ℝ) / 2) * v := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hS1 hκ.le) (by linarith) (by positivity) (by positivity)

/-- The second smallest of four numbers is one of them. -/
lemma secondSmallest_mem (o₂ o₃ o₄ o₅ : ℕ) : secondSmallest o₂ o₃ o₄ o₅ = o₂ ∨ secondSmallest o₂ o₃ o₄ o₅ = o₃ ∨
    secondSmallest o₂ o₃ o₄ o₅ = o₄ ∨ secondSmallest o₂ o₃ o₄ o₅ = o₅ := by
  have hp := List.mergeSort_perm [o₂, o₃, o₄, o₅] (· ≤ ·)
  have hl : 1 < ([o₂, o₃, o₄, o₅].mergeSort (· ≤ ·)).length := by rw [hp.length_eq]; simp
  have h1 : secondSmallest o₂ o₃ o₄ o₅ ∈ [o₂, o₃, o₄, o₅].mergeSort (· ≤ ·) := by
    unfold secondSmallest
    rw [List.getD_eq_getElem _ _ hl]
    exact List.getElem_mem hl
  simpa using hp.mem_iff.1 h1

/-- The estimate behind `scale_limit`: `u = √a`, `v = √b`, `k = K`. -/
lemma scale_aux {c u v k E : ℝ} (hc : 0 < c) (hu : 0 < u) (hv : u / 2 ≤ v) (hk : c * u ≤ k) (hk1 : 1 ≤ c * u) (hE : |v ^ 2 - u ^ 2| ≤ E) :
    |u ^ 2 / ((k - 1 / 2) * v) - u / k| ≤ 4 * E / (c * u ^ 2) + 1 / (c ^ 2 * u) := by
  have hv0 : 0 < v := (half_pos hu).trans_le hv
  have hk0 : 0 < k := by linarith
  have hk2 : c * u / 2 ≤ k - 1 / 2 := by linarith
  have hk3 : 0 < k - 1 / 2 := by linarith
  have h1 : |u * (u - v)| ≤ E := by
    rw [abs_mul, abs_of_pos hu]
    have h2 : |v ^ 2 - u ^ 2| = |u - v| * (u + v) := by
      rw [show v ^ 2 - u ^ 2 = -((u - v) * (u + v)) by ring, abs_neg, abs_mul, abs_of_pos (a := u + v) (by linarith)]
    have h3 := mul_nonneg (abs_nonneg (u - v)) hv0.le
    linarith
  have hE0 : 0 ≤ E := (abs_nonneg _).trans h1
  have e : u ^ 2 / ((k - 1 / 2) * v) - u / k = u * (u - v) / ((k - 1 / 2) * v) + u / (2 * (k - 1 / 2) * k) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 / 2 := ⟨k - 1 / 2, by ring⟩
    rw [add_sub_cancel_right] at hk3 ⊢
    have h5 : 2 * j + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (mul_pos hk3 hv0)]
    calc |u * (u - v)| / ((k - 1 / 2) * v) ≤ E / (c * u / 2 * (u / 2)) := by gcongr
      _ = 4 * E / (c * u ^ 2) := by field_simp; norm_num
  · rw [abs_of_pos (by positivity)]
    calc u / (2 * (k - 1 / 2) * k) ≤ u / (2 * (c * u / 2) * (c * u)) := by gcongr
      _ = 1 / (c ^ 2 * u) := by field_simp

theorem scale_limit' (m dn : ℕ) (lam : ℤ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) {ε : ℝ} (hε : 0 < ε) : ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ,
    IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → ratio S o₂ o₃ ∈ Icc c₀ c₁ →
      |2 * pairSum o₂ o₃ / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) - 2 * √2 / ratio S o₂ o₃| ≤ ε := by
  set E : ℝ := m + dn + |(lam : ℝ)| + 1 with hE
  have hE0 : 0 < E := by positivity
  set K : ℝ := 4 * E / c₀ + 1 / c₀ ^ 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨max (max 1 (2 * E)) (max (1 / c₀ ^ 2) ((2 * √2 * K / ε) ^ 2)), fun S o₂ o₃ o₄ o₅ hF ha hr => ?_⟩
  have hb := pattern_near hF (secondSmallest_mem o₂ o₃ o₄ o₅)
  set b := secondSmallest o₂ o₃ o₄ o₅
  set a := pairSum o₂ o₃ with had
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ((le_max_left _ _).trans ha)
  have ha2 : 2 * E ≤ a := (le_max_right _ _).trans ((le_max_left _ _).trans ha)
  have ha3 : 1 / c₀ ^ 2 ≤ a := (le_max_left _ _).trans ((le_max_right _ _).trans ha)
  have ha4 : (2 * √2 * K / ε) ^ 2 ≤ a := (le_max_right _ _).trans ((le_max_right _ _).trans ha)
  set u := √a with hu
  have hu1 : 1 ≤ u := Real.one_le_sqrt.2 ha1
  have hu0 : 0 < u := one_pos.trans_le hu1
  have huu : u ^ 2 = a := Real.sq_sqrt (by linarith)
  set v := √(b : ℝ) with hv
  have hvv : v ^ 2 = b := Real.sq_sqrt (Nat.cast_nonneg _)
  have huK : 2 * √2 * K / ε ≤ u := Real.le_sqrt_of_sq_le ha4
  have hr0 : 0 < ratio S o₂ o₃ := h0.trans_le hr.1
  have hk : ((S : ℝ) + 1) / 2 = ratio S o₂ o₃ * u := by unfold ratio; rw [div_mul_cancel₀ _ hu0.ne']
  have huv : u / 2 ≤ v := by
    refine (pow_le_pow_iff_left₀ (by positivity) (Real.sqrt_nonneg _) two_ne_zero).1 ?_
    rw [div_pow, huu, hvv]
    have := (abs_le.1 hb).1
    linarith
  have hcu : 1 ≤ c₀ * u := by
    refine (one_le_sq_iff₀ (by positivity)).1 ?_
    rw [mul_pow, huu]
    rw [div_le_iff₀ (by positivity)] at ha3; linarith
  have key := scale_aux (E := E) (k := ratio S o₂ o₃ * u) h0 hu0 huv (mul_le_mul_of_nonneg_right hr.1 hu0.le) hcu
    (by rw [hvv, huu]; exact hb)
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √(2 : ℝ) := by positivity
  have hv0 : 0 < v := (half_pos hu0).trans_le huv
  have hS : (S : ℝ) / 2 = ratio S o₂ o₃ * u - 1 / 2 := by linarith
  have hS0 : 0 < ratio S o₂ o₃ * u - 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hr.1 hu0.le
    linarith
  have e : 2 * a / ((S : ℝ) / 2 * √((b : ℝ) / 2)) - 2 * √2 / ratio S o₂ o₃ =
      2 * √2 * (u ^ 2 / ((ratio S o₂ o₃ * u - 1 / 2) * v) - u / (ratio S o₂ o₃ * u)) := by
    rw [hS, Real.sqrt_div (Nat.cast_nonneg _), ← hv, huu]
    generalize ratio S o₂ o₃ * u - 1 / 2 = J at *
    have h1 : u / (ratio S o₂ o₃ * u) = 1 / ratio S o₂ o₃ := by field_simp
    rw [h1]
    field_simp
  rw [e, abs_mul, abs_of_pos (by positivity)]
  have h2 : 4 * E / (c₀ * u ^ 2) + 1 / (c₀ ^ 2 * u) ≤ K / u := by
    have h3 : 4 * E / (c₀ * u ^ 2) ≤ 4 * E / (c₀ * u) := by
      gcongr
      exact le_self_pow₀ hu1 two_ne_zero
    refine (add_le_add_left h3 _).trans (le_of_eq ?_)
    rw [hK]; field_simp
  calc 2 * √2 * _ ≤ 2 * √2 * (K / u) := mul_le_mul_of_nonneg_left (key.trans h2) (by positivity)
    _ = 2 * √2 * K / u := by ring
    _ ≤ ε := by rw [div_le_iff₀ hu0]; rw [div_le_iff₀ hε] at huK; linarith

end HalfStrip.Op

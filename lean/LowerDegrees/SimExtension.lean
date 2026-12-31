/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 4: the hypotheses (5)-(8) imply the
simultaneous extension.
-/
import LowerDegrees.SimBasis
import LowerDegrees.SimSum

namespace LowerDegrees

open Finset Polynomial SharpSlope ThreeSpin

theorem sim_reindex (t M : ℕ) (φ : ℕ → ℝ) : ∑ r ∈ range M, (if t ≤ r then φ r else 0) =
    ∑ j ∈ range M, (if t + j < M then φ (t + j) else 0) := by
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun r => r - t) (fun j => t + j) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_filter, mem_range] <;> intro r hr
  · omega
  · omega
  · omega
  · omega
  · rw [show t + (r - t) = r by omega]

section
variable (ν : ℤ → ℚ) (b m a : ℕ) (g : ℕ → ℝ)

/-- The image of the orthonormal polynomial of degree `r` at the horizontal index `i`. -/
noncomputable def simImage (i r : ℕ) : ℝ[X] := ∑ l ∈ range (a + 1), if i + 2 * l ≤ r then
  C (√((b : ℝ) + 1) * simCoef ν b m a g r i l) * simOP (nodes a) ν (r - i - 2 * l) else 0

/-- The extension of Theorem 1.3. -/
noncomputable def simExt (i : ℕ) : ℝ[X] →ₗ[ℝ] ℝ[X] := ∑ r ∈ range (a + 1),
  (simCo (nodes a) (fun s => rayW b m s * ν s) r).smulRight (simImage ν b m a g i r)

theorem simExt_apply (i : ℕ) (f : ℝ[X]) : simExt ν b m a g i f = ∑ r ∈ range (a + 1),
    simCo (nodes a) (fun s => rayW b m s * ν s) r f • simImage ν b m a g i r := by
  simp [simExt, LinearMap.sum_apply]

theorem simImage_eval (i r : ℕ) (y : ℤ) : (simImage ν b m a g i r).eval (y : ℝ) =
    ∑ l ∈ range (a + 1), if i + 2 * l ≤ r then √((b : ℝ) + 1) * simCoef ν b m a g r i l *
      orthoOP (nodes a) ν (r - i - 2 * l) y else 0 := by
  rw [simImage, eval_finsetSum]
  refine sum_congr rfl fun l _ => ?_
  split_ifs
  · rw [eval_mul, eval_C, simOP_eval]
  · exact eval_zero

theorem simImage_zero {i r : ℕ} (h : r < i) : simImage ν b m a g i r = 0 :=
  sum_eq_zero fun l _ => ite_eq_right (by omega)

theorem simImage_degree (i r : ℕ) : (simImage ν b m a g i r).degree ≤ ((r - i : ℕ) : WithBot ℕ) := by
  rw [← mem_degreeLE]
  refine Submodule.sum_mem _ fun l _ => ?_
  split_ifs
  · rw [mem_degreeLE]
    refine (degree_mul_le _ _).trans ((add_le_add degree_C_le (simOP_degree _ _ _)).trans ?_)
    rw [zero_add]; exact_mod_cast (by omega : r - i - 2 * l ≤ r - i)
  · exact Submodule.zero_mem _

theorem simImage_neg (i r : ℕ) :
    (simImage ν b m a g i r).comp (-X) = C ((-1) ^ (r + i)) * simImage ν b m a g i r := by
  rw [simImage, Polynomial.sum_comp, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  split_ifs with h
  · rw [mul_comp, C_comp, simOP_neg]
    have : ((-1 : ℝ)) ^ (r - i - 2 * l) = (-1) ^ (r + i) := by
      rw [show r + i = (r - i - 2 * l) + 2 * (i + l) by omega, pow_add, pow_mul]; simp
    rw [this]; ring
  · simp

end

section
variable {ν : ℤ → ℚ} {b m a : ℕ} {N : ℕ → ℝ} {K c ε δ : ℝ}

/-- The array represents the orthonormal polynomial of the product weight. -/
theorem simImage_sum (hδ : SimDelta K c δ) (h : Profile ν b m a N K c ε) (hν : EvenW (nodes a) ν)
    (hab : a < b) {r : ℕ} (hr : r ≤ a) {y : ℤ} (hy : y ∈ nodes a) :
    ∑ i ∈ range (a + 1), orthoOP (nodes b) (rayW b m) i y *
      (simImage ν b m a (simCutG δ N) i r).eval (y : ℝ) =
        orthoOP (nodes a) (fun s => rayW b m s * ν s) r y := by
  have g0 : 0 ≤ simCutG δ N r := by unfold simCutG; positivity
  have R0 : (((b : ℝ) + m + 1) / 2) ≠ 0 := by positivity
  have hnull := sim_null (r := r) (M := a + 1) (by omega) ((y : ℝ) / (((b : ℝ) + m + 1) / 2)) (simP b m)
    (linkV ν b m a) (fun i => orthoOP (nodes b) (rayW b m) i y) (fun i => orthoOP (nodes a) ν i y)
    (simA m (simCutG δ N r)) (fun i hi => ?_) (fun i hi => ?_) (fun l => simA_ge m _ (Nat.zero_le l))
    (fun i l hil => ?_)
  · rw [h.represents r hr y hy]
    have e1 : ∑ i ∈ range (r + 1), √((b : ℝ) + 1) * transferV ν b m a r m i * orthoOP (nodes b) (rayW b m) i y *
        orthoOP (nodes a) ν (r - i) y = ∑ i ∈ range (a + 1), ∑ l ∈ range (a + 1), if i + 2 * l ≤ r then
          √((b : ℝ) + 1) * (if l = 0 then transferV ν b m a r m i else 0) *
            (orthoOP (nodes b) (rayW b m) i y * orthoOP (nodes a) ν (r - i - 2 * l) y) else 0 := by
      have a1 : ∀ i ∈ range (a + 1), (∑ l ∈ range (a + 1), if i + 2 * l ≤ r then
          √((b : ℝ) + 1) * (if l = 0 then transferV ν b m a r m i else 0) *
            (orthoOP (nodes b) (rayW b m) i y * orthoOP (nodes a) ν (r - i - 2 * l) y) else 0) =
          if i ≤ r then √((b : ℝ) + 1) * transferV ν b m a r m i * orthoOP (nodes b) (rayW b m) i y *
            orthoOP (nodes a) ν (r - i) y else 0 := by
        intro i _
        rw [sum_eq_single 0]
        · simp only [mul_zero, add_zero, ite_true, Nat.sub_zero]
          split_ifs <;> ring
        · intro l _ hl; rw [ite_eq_right hl]; split_ifs <;> ring
        · intro hh; exact absurd (mem_range.2 (Nat.succ_pos a)) hh
      rw [sum_congr rfl a1, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext i; simp only [mem_filter, mem_range]; omega
    rw [e1]
    refine eq_of_sub_eq_zero (Eq.trans ?_ ((congrArg (√((b : ℝ) + 1) * ·) hnull).trans (mul_zero _)))
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [simImage_eval, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    by_cases h1 : i + 2 * l ≤ r
    · simp only [ite_eq_left h1, simCoef, simCorr]; ring
    · simp only [ite_eq_right h1]; ring
  · have := sim_rec (evenW_rayW b m) (j := i) (by rw [card_nodes]; omega) y
    rw [div_mul_eq_mul_div, this, add_div]
    congr 1
    · unfold simP; rw [Nat.add_sub_cancel]; ring
    · split_ifs
      · unfold simP; ring
      · simp
  · have := sim_rec hν (j := i) (by rw [card_nodes]; omega) y
    rw [div_mul_eq_mul_div, this, add_div]
    congr 1
    · unfold linkV; rw [Nat.add_sub_cancel]; ring
    · split_ifs
      · unfold linkV; ring
      · simp
  · rcases Nat.lt_or_ge i l with hl | hl
    · exact simA_ge m _ hl
    · rcases (simQ_near (n := i + 1) (t := i + 2 * l) hδ h hr (by omega) (by omega)).1 with h1 | h1
      · omega
      · exact simA_cut m l h1

/-- The output at the index `i` in the orthonormal basis. -/
theorem simExt_eval (ν : ℤ → ℚ) (b m a : ℕ) (g : ℕ → ℝ) (i : ℕ) (f : ℝ[X]) (y : ℤ) {X : ℕ → ℝ}
    (hX : ∀ r, X r = if r ≤ a then simCo (nodes a) (fun s => rayW b m s * ν s) r f else 0) :
    (simExt ν b m a g i f).eval (y : ℝ) = ∑ j ∈ range (a + 1), (√((b : ℝ) + 1) *
      ∑ l ∈ range (a + 1), X (i + j + 2 * l) * simCoef ν b m a g (i + j + 2 * l) i l) *
        orthoOP (nodes a) ν j y := by
  rw [simExt_apply, eval_finsetSum]
  have e1 : ∀ r ∈ range (a + 1), (simCo (nodes a) (fun s => rayW b m s * ν s) r f •
      simImage ν b m a g i r).eval (y : ℝ) = ∑ l ∈ range (a + 1), if i + 2 * l ≤ r then
        X r * (√((b : ℝ) + 1) * simCoef ν b m a g r i l * orthoOP (nodes a) ν (r - i - 2 * l) y) else 0 := by
    intro r hr
    rw [eval_smul, smul_eq_mul, simImage_eval, mul_sum, hX r, ite_eq_left (by have := mem_range.1 hr; omega)]
    exact sum_congr rfl fun l _ => by split_ifs <;> ring
  rw [sum_congr rfl e1, sum_comm]
  have e2 : ∀ l ∈ range (a + 1), (∑ r ∈ range (a + 1), if i + 2 * l ≤ r then
        X r * (√((b : ℝ) + 1) * simCoef ν b m a g r i l * orthoOP (nodes a) ν (r - i - 2 * l) y) else 0) =
      ∑ j ∈ range (a + 1), X (i + j + 2 * l) * (√((b : ℝ) + 1) *
        simCoef ν b m a g (i + j + 2 * l) i l * orthoOP (nodes a) ν j y) := by
    intro l _
    rw [sim_reindex (i + 2 * l) (a + 1) fun r => X r * (√((b : ℝ) + 1) * simCoef ν b m a g r i l *
      orthoOP (nodes a) ν (r - i - 2 * l) y)]
    refine sum_congr rfl fun j _ => ?_
    rw [show i + 2 * l + j = i + j + 2 * l by ring, show i + j + 2 * l - i - 2 * l = j by omega]
    split_ifs with hh
    · rfl
    · rw [hX, ite_eq_right (by omega), zero_mul]
  rw [sum_congr rfl e2, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, sum_mul]
  exact sum_congr rfl fun l _ => by ring

end

/-- Section 4: (5)-(8) imply the simultaneous extension, with a constant that depends only on `m` and on
the constants of the profile. -/
theorem extension_of_profile' {m : ℕ} (hm : 1 ≤ m) {K c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ K' : ℝ, ∀ (a b : ℕ) (ν : ℤ → ℚ) (N : ℕ → ℝ), 1 ≤ a → a < b → (b - a) % 2 = 0 →
    (∀ y ∈ nodes a, 0 < ν y) → (∀ y ∈ nodes a, ν (-y) = ν y) → Profile ν b m a N K c ε →
    ∃ g : ℕ → ℝ[X] →ₗ[ℝ] ℝ[X], ∀ f : ℝ[X], f.degree ≤ a →
      (∀ y ∈ nodes a, f.eval (y : ℝ) =
        ∑ i ∈ range (a + 1), orthoOP (nodes b) (rayW b m) i y * (g i f).eval (y : ℝ)) ∧
      (∑ i ∈ range (a + 1), omega m i * ∑ y ∈ nodes a, (ν y : ℝ) * (g i f).eval (y : ℝ) ^ 2 ≤
        K' * (b + 1) * ∑ y ∈ nodes a, (rayW b m y * ν y : ℝ) * f.eval (y : ℝ) ^ 2) ∧
      (∀ r i : ℕ, f.degree ≤ r → (i ≤ r → (g i f).degree ≤ (r - i : ℕ)) ∧ (r < i → g i f = 0)) ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → f.comp (-X) = C ε * f →
        ∀ i, (g i f).comp (-X) = C ((-1) ^ i * ε) * g i f := by
  rcases le_or_gt K 0 with hK | hK
  · exact ⟨0, fun a b ν N ha hab _ _ _ h => absurd (h.simK_pos (by omega)) (not_lt.2 hK)⟩
  obtain ⟨δ, hd, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ c / 4 ∧ δ ≤ 1 / (8 * K) :=
    ⟨min (c / 4) (1 / (8 * K)), lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hδ : SimDelta K c δ := ⟨hK, hd, by linarith, by
    rw [le_div_iff₀ (by positivity)] at d2; linarith⟩
  obtain ⟨K', -, main⟩ := simArray_bound (c := c) (ε := ε) hm hK hd hc hε
  refine ⟨K', fun a b ν N _ hab _ hpos heven h => ?_⟩
  have hν : EvenW (nodes a) ν := ⟨(evenW_rayW a m).neg_mem, heven, hpos⟩
  have hW : EvenW (nodes a) (fun s => rayW b m s * ν s) := by
    refine ⟨hν.neg_mem, fun y hy => ?_, fun y hy => mul_pos ?_ (hpos y hy)⟩
    · simp only [heven y hy]; congr 1; simp [rayW]
    · exact prod_pos fun j hj => quad_pos hab.le (mem_Icc.1 hj).1 hy
  have card : (nodes a).card = a + 1 := card_nodes a
  refine ⟨simExt ν b m a (simCutG δ N), fun f hf => ?_⟩
  have hf' : f.degree < ((nodes a).card : WithBot ℕ) := by
    rw [card]; exact lt_of_le_of_lt hf (by exact_mod_cast Nat.lt_succ_self a)
  have ex := simCo_expand hW hf'
  rw [card] at ex
  have exy : ∀ y : ℤ, f.eval (y : ℝ) = ∑ r ∈ range (a + 1),
      simCo (nodes a) (fun s => rayW b m s * ν s) r f * orthoOP (nodes a) (fun s => rayW b m s * ν s) r y := by
    intro y
    conv_lhs => rw [ex]
    rw [eval_finsetSum]
    exact sum_congr rfl fun r _ => by rw [eval_mul, eval_C, simOP_eval]
  refine ⟨fun y hy => ?_, ?_, fun r i hr => ?_, fun e he hfe i => ?_⟩
  · rw [exy y]
    have : ∀ i ∈ range (a + 1), orthoOP (nodes b) (rayW b m) i y *
        (simExt ν b m a (simCutG δ N) i f).eval (y : ℝ) = ∑ r ∈ range (a + 1),
          simCo (nodes a) (fun s => rayW b m s * ν s) r f * (orthoOP (nodes b) (rayW b m) i y *
            (simImage ν b m a (simCutG δ N) i r).eval (y : ℝ)) := by
      intro i _
      rw [simExt_apply, eval_finsetSum, mul_sum]
      exact sum_congr rfl fun r _ => by rw [eval_smul, smul_eq_mul]; ring
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun r hr => ?_
    rw [← mul_sum, simImage_sum hδ h hν hab (by have := mem_range.1 hr; omega) hy]
  · obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, ∀ r, X r =
        if r ≤ a then simCo (nodes a) (fun s => rayW b m s * ν s) r f else 0 := ⟨_, fun _ => rfl⟩
    have b1 := main hδ h hab X fun r hr => by rw [hX, ite_eq_right (by omega)]
    have b0 : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
    have left : ∀ i, ∑ y ∈ nodes a, (ν y : ℝ) * (simExt ν b m a (simCutG δ N) i f).eval (y : ℝ) ^ 2 =
        ((b : ℝ) + 1) * ∑ j ∈ range (a + 1), (∑ l ∈ range (a + 1),
          X (i + j + 2 * l) * simCoef ν b m a (simCutG δ N) (i + j + 2 * l) i l) ^ 2 := by
      intro i
      simp only [simExt_eval ν b m a (simCutG δ N) i f _ hX]
      rw [sim_parseval hν (d := a + 1) card.ge fun j => √((b : ℝ) + 1) * ∑ l ∈ range (a + 1),
        X (i + j + 2 * l) * simCoef ν b m a (simCutG δ N) (i + j + 2 * l) i l, mul_sum]
      exact sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt b0]
    have right : ∑ y ∈ nodes a, (rayW b m y * ν y : ℝ) * f.eval (y : ℝ) ^ 2 =
        ∑ r ∈ range (a + 1), X r ^ 2 := by
      have := sim_parseval hW (d := a + 1) card.ge
        fun r => simCo (nodes a) (fun s => rayW b m s * ν s) r f
      simp only [← exy] at this
      have e : ∑ r ∈ range (a + 1), X r ^ 2 = ∑ r ∈ range (a + 1),
          simCo (nodes a) (fun s => rayW b m s * ν s) r f ^ 2 :=
        sum_congr rfl fun r hr => by
          rw [hX r, ite_eq_left (show r ≤ a by have := mem_range.1 hr; omega)]
      rw [e, ← this]
      exact sum_congr rfl fun y _ => by push_cast; ring
    rw [right]
    simp only [left]
    calc _ = ((b : ℝ) + 1) * ∑ i ∈ range (a + 1), omega m i * ∑ j ∈ range (a + 1), (∑ l ∈ range (a + 1),
          X (i + j + 2 * l) * simCoef ν b m a (simCutG δ N) (i + j + 2 * l) i l) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ ≤ ((b : ℝ) + 1) * (K' * ∑ r ∈ range (a + 1), X r ^ 2) := mul_le_mul_of_nonneg_left b1 b0
      _ = _ := by ring
  · have zero : ∀ k ∈ range (a + 1), r < k → simCo (nodes a) (fun s => rayW b m s * ν s) k f = 0 := by
      intro k hk hrk
      exact simCo_zero hW (d := r + 1) hrk (by rw [card]; exact mem_range.1 hk)
        (lt_of_le_of_lt hr (by exact_mod_cast Nat.lt_succ_self r))
    rw [simExt_apply]
    constructor
    · intro hir
      rw [← mem_degreeLE]
      refine Submodule.sum_mem _ fun k hk => ?_
      rcases lt_or_ge r k with hrk | hrk
      · rw [zero k hk hrk, zero_smul]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ (mem_degreeLE.2 ((simImage_degree _ _ _ _ _ _ _).trans ?_))
        exact_mod_cast (by omega : k - i ≤ r - i)
    · intro hri
      refine sum_eq_zero fun k hk => ?_
      rcases lt_or_ge r k with hrk | hrk
      · rw [zero k hk hrk, zero_smul]
      · rw [simImage_zero _ _ _ _ _ (by omega), smul_zero]
  · rw [simExt_apply, Polynomial.sum_comp, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    have h1 := simCo_parity hW r hfe
    set x := simCo (nodes a) (fun s => rayW b m s * ν s) r f
    rw [smul_comp, simImage_neg, smul_eq_C_mul, smul_eq_C_mul, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
    congr 2
    have s : ((-1 : ℝ) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
    have h2 : x * (-1) ^ r = e * x := by linear_combination (-1) ^ r * h1 + (e * x) * s
    rw [pow_add]
    linear_combination (-1) ^ i * h2

end LowerDegrees

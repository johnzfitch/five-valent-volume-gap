/-
Helper for `Flat`: the bounds on the norm of `D Z D x` for a vector `x` on the sources, by the product
eigenbasis and the table (4): mixed parities, and two equal spins with `n ≥ 4`.
-/
import ThreeSpin.Rank
import ThreeSpin.FlatSpectral

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

section Sums

variable {b c a : ℕ} {M : ℤ}

/-- An eigenvalue exists only for `B + C + A + M` integral. -/
lemma parity_of_ne_zero (hbc : (b + c) % 2 = 0) {x : raySite b c a M → ℝ} (hx : x ≠ 0) :
    (a + b + c + M) % 2 = 0 := by
  obtain ⟨⟨p, hp⟩, -⟩ := Function.ne_iff.1 hx
  have := mem_raySite.1 hp
  omega

/-- The norm in the class of the sources, and of its image, on the rectangle. -/
lemma ray_sums (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0) {x : raySite b c a M → ℝ}
    (hx : ∀ p, rayCol p = true → x p = 0) :
    ∃ f : ℕ → ℕ → ℝ, IdxSrc b c a M f ∧ (x ≠ 0 → ∃ i j, f i j ≠ 0) ∧
      (∑ p : raySite b c a M, raySq p * x p ^ 2 = ∑ i ∈ range (idxN b c), ∑ j ∈ range (a + 1), f i j ^ 2) ∧
      (∑ p, (rayMatrix b c a M *ᵥ x) p ^ 2 / raySq p = ∑ i ∈ range (idxN b c), ∑ j ∈ range (a + 1),
        idxOp (idxN b c) (idxM b c) (spinLink a) f i j ^ 2) ∧
      (∀ i₀ < idxN b c, ∑ p : raySite b c a M, (if p.1.1 = idxL b c i₀ then raySq p * x p ^ 2 else 0) =
        ∑ j ∈ range (a + 1), f i₀ j ^ 2) ∧
      ∀ i₀ < idxN b c, ∑ p : raySite b c a M, (if p.1.1 = idxL b c i₀ then
        (rayMatrix b c a M *ᵥ x) p ^ 2 / raySq p else 0) =
          ∑ j ∈ range (a + 1), idxOp (idxN b c) (idxM b c) (spinLink a) f i₀ j ^ 2 := by
  have G := rayModel (a := a) hbc hM
  have hf : IdxSrc b c a M (G.ext x) := G.ext_src (col := rayCol) (fun _ _ _ => rfl) hx
  have e1 : ∀ i j (hp : rayPt b c a M i j ∈ raySite b c a M),
      raySq (rayPt b c a M i j) * x ⟨rayPt b c a M i j, hp⟩ ^ 2 = G.ext x i j ^ 2 := fun i j hp => by
    rw [G.ext_of_mem _ hp, mul_pow, Real.sq_sqrt (raySq_pos hp).le]
  have e2 : ∀ i j (hp : rayPt b c a M i j ∈ raySite b c a M),
      (rayMatrix b c a M *ᵥ x) ⟨rayPt b c a M i j, hp⟩ ^ 2 / raySq (rayPt b c a M i j) =
        idxOp (idxN b c) (idxM b c) (spinLink a) (G.ext x) i j ^ 2 := fun i j hp => by
    rw [G.mulVec_apply x hp, mul_pow, Real.sq_sqrt (raySq_pos hp).le,
      mul_div_cancel_left₀ _ (raySq_pos hp).ne']
  have z1 : ∀ i j, i < idxN b c → j < a + 1 → (i, j) ∉ idxSites b c a M → G.ext x i j ^ 2 = 0 :=
    fun i j _ _ h => by
      have : G.ext x i j = 0 := by by_contra h0; exact h (hf i j h0).1
      rw [this]; ring
  have z2 : ∀ i j, i < idxN b c → j < a + 1 → (i, j) ∉ idxSites b c a M →
      idxOp (idxN b c) (idxM b c) (spinLink a) (G.ext x) i j ^ 2 = 0 := fun i j hi hj h => by
    rw [idxOp_eq_zero_of_not_target hbc hM hf hi hj fun h' => h h'.1]; ring
  have hrow : ∀ {i i₀ j}, (rayPt b c a M i j).1 = idxL b c i₀ ↔ i = i₀ := fun {i i₀ j} => by
    unfold rayPt idxL; dsimp only; omega
  have collapse : ∀ (h : ℕ → ℕ → ℝ), ∀ i₀ < idxN b c, ∑ i ∈ range (idxN b c), ∑ j ∈ range (a + 1),
      (if i = i₀ then h i j else 0) = ∑ j ∈ range (a + 1), h i₀ j := fun h i₀ hi₀ => by
    rw [sum_eq_single i₀ (fun i _ hi => sum_eq_zero fun j _ => ite_eq_right hi)
      fun h => absurd (mem_range.2 hi₀) h]
    exact sum_congr rfl fun j _ => ite_eq_left rfl
  refine ⟨G.ext x, hf, fun h0 => ?_, G.sum_eq (F := fun p => raySq p * x p ^ 2) z1 e1,
    G.sum_eq (F := fun p => (rayMatrix b c a M *ᵥ x) p ^ 2 / raySq p) z2 e2, fun i₀ hi₀ => ?_, fun i₀ hi₀ => ?_⟩
  · by_contra hcon
    push Not at hcon
    refine h0 (G.ext_injective (funext fun i => funext fun j => ?_))
    rw [hcon]
    by_cases h : rayPt b c a M i j ∈ raySite b c a M
    · rw [G.ext_of_mem _ h]; simp
    · rw [G.ext_of_notMem _ h]
  · rw [← collapse (fun i j => G.ext x i j ^ 2) i₀ hi₀]
    refine G.sum_eq (F := fun p => if p.1.1 = idxL b c i₀ then raySq p * x p ^ 2 else 0)
      (fun i j hi hj h => ?_) fun i j hp => ?_
    · rw [z1 i j hi hj h, ite_self]
    · rw [← e1 i j hp]; simp only [hrow]
  · rw [← collapse (fun i j => idxOp (idxN b c) (idxM b c) (spinLink a) (G.ext x) i j ^ 2) i₀ hi₀]
    refine G.sum_eq (F := fun p => if p.1.1 = idxL b c i₀ then
      (rayMatrix b c a M *ᵥ x) p ^ 2 / raySq p else 0) (fun i j hi hj h => ?_) fun i j hp => ?_
    · rw [z2 i j hi hj h, ite_self]
    · rw [← e2 i j hp]; simp only [hrow]

lemma mem_source {p : raySite b c a M} (h : rayCol p = false) : p.1 ∈ raySource b c a M :=
  mem_filter.2 ⟨p.2, by simp only [rayCol, decide_eq_false_iff_not] at h; omega⟩

lemma mem_target {p : raySite b c a M} (h : rayCol p = true) : p.1 ∈ rayTarget b c a M :=
  mem_filter.2 ⟨p.2, by simpa [rayCol] using h⟩

end Sums

/-- **Mixed parities, `m ≥ 1`**: `‖2U_z x‖² ≥ 2 ‖x‖²` on the sources. -/
theorem mixed_bound {b c a : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    (hab : (a + b) % 2 = 1) (hne : b ≠ c) {x : raySite b c a M → ℝ}
    (hx : ∀ p, rayCol p = true → x p = 0) :
    2 * ∑ p, x p ^ 2 ≤ ∑ p, (rayMatrix b c a M *ᵥ x) p ^ 2 := by
  obtain ⟨f, hf, -, s1, s2, -, -⟩ := ray_sums hbc hM hx
  have hπ := Real.pi_pos
  have key := rect_lower (idxM_nonneg b c) (nodeChain_spin a) (N := idxN b c)
    (by unfold idxN; omega) fun i j h => hf.eq_zero h
  rw [← s1, ← s2] at key
  have h1 : ∑ p, x p ^ 2 ≤ 2 / Real.pi * ∑ p : raySite b c a M, raySq p * x p ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    cases hp : rayCol p
    · have h := (raySq_source_ge' (mem_source hp)).2
      have h2 : 1 ≤ 2 / Real.pi * raySq p := by
        calc (1 : ℝ) = 2 / Real.pi * (Real.pi / 2) := by field_simp
          _ ≤ _ := by gcongr
      calc x p ^ 2 ≤ 2 / Real.pi * raySq p * x p ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h2
        _ = _ := by ring
    · rw [hx p hp]; simp
  have h2 : 4 / Real.pi * ∑ p, (rayMatrix b c a M *ᵥ x) p ^ 2 / raySq p ≤
      ∑ p, (rayMatrix b c a M *ᵥ x) p ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    have h0 := raySq_pos p.2
    cases hp : rayCol p
    · rw [mulVec_eq_zero_of_class rayMatrix_eq_zero_of_col hx hp]; simp
    · have h := raySq_target_ge (mem_target hp) (by have := mem_raySite.1 p.2; omega)
      rw [mul_div_assoc', div_le_iff₀ h0, mul_comm]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  calc 2 * ∑ p, x p ^ 2 ≤ 2 * (2 / Real.pi * ∑ p : raySite b c a M, raySq p * x p ^ 2) := by linarith
    _ = 4 / Real.pi * ∑ p : raySite b c a M, raySq p * x p ^ 2 := by ring
    _ ≤ 4 / Real.pi * ∑ p, (rayMatrix b c a M *ᵥ x) p ^ 2 / raySq p := by gcongr
    _ ≤ _ := h2

/-- **Two equal spins with `n ≥ 4`**: `‖2U_z x‖² > 3t ‖x‖²` on the sources, `3t = 1.53`. -/
theorem flat_bound {b a : ℕ} {M : ℤ} (hb : 3 ≤ b) (hM : (a + b + b + M) % 2 = 0)
    {x : raySite b b a M → ℝ} (hx : ∀ p, rayCol p = true → x p = 0) (hx0 : x ≠ 0) :
    153 / 100 * ∑ p, x p ^ 2 < ∑ p, (rayMatrix b b a M *ᵥ x) p ^ 2 := by
  obtain ⟨f, hf, hf0, s1, s2, s3, s4⟩ := ray_sums (by omega) hM hx
  have hπ := Real.pi_pos
  have hN : idxN b b = b + 1 := by unfold idxN; rw [min_self]
  have hm : idxM b b = 0 := by unfold idxM; simp
  have hL : ∀ i, idxL b b i = 2 * i := fun i => by unfold idxL; simp
  have hrow0 : ∀ j, f 0 j = 0 := fun j => by
    by_contra h
    obtain ⟨h1, h2⟩ := hf 0 j h
    rw [mem_idxSites] at h1
    simp only [idxCol, decide_eq_false_iff_not] at h2
    rw [hL] at h1 h2
    omega
  have s3 := s3 1 (by omega)
  have s4 := s4 0 (by omega)
  rw [hL] at s3 s4
  -- the first row of the image
  have hr0 : ∑ j ∈ range (a + 1), idxOp (idxN b b) (idxM b b) (spinLink a) f 0 j ^ 2 =
      (((b : ℝ) + 1) ^ 2 - 1) / 3 * ∑ j ∈ range (a + 1), f 1 j ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hl : starkLink (idxN b b) (idxM b b) 1 ^ 2 = (((b : ℝ) + 1) ^ 2 - 1) / 3 := by
      have hbb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have e : starkSq (idxM b b + idxN b b) (idxM b b) (idxM b b + (1 : ℕ)) = (((b : ℝ) + 1) ^ 2 - 1) / 3 := by
        rw [hm, hN]; unfold starkSq; push_cast; norm_num
      unfold starkLink
      rw [e, Real.sq_sqrt (by nlinarith)]
    have e : idxOp (idxN b b) (idxM b b) (spinLink a) f 0 j = starkLink (idxN b b) (idxM b b) 1 * f 1 j := by
      unfold idxOp chainOp
      simp [hrow0]
    rw [e, mul_pow, hl]
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨k1, k2⟩ := rect_flat (N := b + 1) (by omega) (nodeChain_spin a) (f := f)
    (fun i j h => hf.eq_zero (by rw [hN]; exact h)) hrow0 (hf0 hx0)
  rw [hN, hm] at s2 s4 hr0
  rw [hN] at s1
  rw [← s1, ← s2] at k1 k2
  rw [hr0, ← s3] at s4
  rw [hr0, ← s3] at k2
  have h1 : ∑ p, x p ^ 2 ≤ 4 / (3 * Real.pi) * ∑ p : raySite b b a M, raySq p * x p ^ 2 + 2 / (3 * Real.pi) *
      ∑ p : raySite b b a M, (if p.1.1 = 2 * ((1 : ℕ) : ℤ) then raySq p * x p ^ 2 else 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    cases hp : rayCol p
    · by_cases h2 : p.1.1 = 2
      · rw [ite_eq_left (by omega), raySq_source_one (mem_source hp) h2]
        exact le_of_eq (by field_simp; ring)
      · rw [ite_eq_right (by omega)]
        have h := raySq_source_ge (mem_source hp) (by
          have := (raySq_source_ge' (mem_source hp)).1; omega)
        have h3 : 1 ≤ 4 / (3 * Real.pi) * raySq p := by
          calc (1 : ℝ) = 4 / (3 * Real.pi) * (3 * Real.pi / 4) := by field_simp
            _ ≤ _ := by gcongr
        calc x p ^ 2 ≤ 4 / (3 * Real.pi) * raySq p * x p ^ 2 := le_mul_of_one_le_left (sq_nonneg _) h3
          _ = _ := by ring
    · rw [hx p hp]; simp
  have h2 : 4 / Real.pi * (∑ p, (rayMatrix b b a M *ᵥ x) p ^ 2 / raySq p - 1 / 2 *
      ∑ p : raySite b b a M, (if p.1.1 = 2 * ((0 : ℕ) : ℤ) then
        (rayMatrix b b a M *ᵥ x) p ^ 2 / raySq p else 0)) ≤ ∑ p, (rayMatrix b b a M *ᵥ x) p ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun p _ => ?_
    have h0 := raySq_pos p.2
    cases hp : rayCol p
    · rw [mulVec_eq_zero_of_class rayMatrix_eq_zero_of_col hx hp]; simp
    · by_cases h2 : p.1.1 = 0
      · rw [ite_eq_left (by omega), raySq_target_zero (mem_target hp) h2]
        exact le_of_eq (by field_simp; ring)
      · rw [ite_eq_right (by omega)]
        have h := raySq_target_ge (mem_target hp) (by have := mem_raySite.1 p.2; omega)
        rw [mul_zero, sub_zero, mul_div_assoc', div_le_iff₀ h0, mul_comm]
        exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  rw [s4] at h2
  have hF0 : 0 ≤ ∑ p : raySite b b a M, (if p.1.1 = 2 * ((1 : ℕ) : ℤ) then raySq p * x p ^ 2 else 0) :=
    sum_nonneg fun p _ => by
      split_ifs
      · exact mul_nonneg (raySq_pos p.2).le (sq_nonneg _)
      · exact le_rfl
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (by norm_num)) (lt_of_lt_of_le ?_ h2)
  generalize ∑ p : raySite b b a M, (if p.1.1 = 2 * ((1 : ℕ) : ℤ) then raySq p * x p ^ 2 else 0) = F₁ at *
  generalize ∑ p : raySite b b a M, raySq p * x p ^ 2 = F at *
  generalize ∑ p : raySite b b a M, (rayMatrix b b a M *ᵥ x) p ^ 2 / raySq p = R at *
  have e : 153 / 100 * (4 / (3 * Real.pi) * F + 2 / (3 * Real.pi) * F₁) =
      4 / Real.pi * (51 / 100 * F + 51 / 200 * F₁) := by field_simp; ring
  rw [e]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have h5 : 5 * F₁ ≤ (((b : ℝ) + 1) ^ 2 - 1) / 3 * F₁ := mul_le_mul_of_nonneg_right (by nlinarith) hF0
  linarith

end ThreeSpin

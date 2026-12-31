/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Theorem 1.1 (a sharp bound for several
classes). The part for the smallest spin at most `20` has the finite calculation `FiniteShells` as a
hypothesis.
-/
import ThreeSpin.Grid
import ThreeSpin.Flat
import ThreeSpin.Inverse
import ThreeSpin.Wide

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap

/-! ### FROZEN statements -/

/-- The conclusion of Theorem 1.1 for a nonzero level `μ` of `U_z`: it has the modulus
`ν_* = √((5 - 3√2)/2)`, at the spins `1/2, 1, 1` and `|M| = 1/2` only, or its modulus exceeds
`√1.53/2`, which is larger. -/
def SharpLevel (a : Fin 3 → ℕ) (M : ℤ) (μ : ℝ) : Prop :=
  (RayExtremal a M ∧ |μ| = slopeNu) ∨ √1.53 / 2 < |μ|

/-! ### Helpers -/

lemma sqrt_lt_five_fourths : √1.53 < 5 / 4 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma SharpLevel.of_lt {a : Fin 3 → ℕ} {M : ℤ} {μ : ℝ} (h : √1.53 < |2 * μ|) : SharpLevel a M μ := by
  rw [abs_mul, abs_two] at h
  exact Or.inr (by linarith)

lemma SharpLevel.of_five {a : Fin 3 → ℕ} {M : ℤ} {μ : ℝ} (h : 5 / 4 ≤ |2 * μ|) : SharpLevel a M μ :=
  .of_lt (sqrt_lt_five_fourths.trans_le h)

/-- The level in the pairing `(b, c)` with the spectator `d`. -/
lemma level_iff {a : Fin 3 → ℕ} (σ : Equiv.Perm (Fin 3)) {M : ℤ} {μ : ℝ}
    (h : (a (σ 0) + a (σ 1)) % 2 = 0) :
    IsUzEigenvalue a M μ ↔
      HasEigenvalue (toLin' (rayMatrix (a (σ 0)) (a (σ 1)) (a (σ 2)) M)) (2 * μ) := by
  rw [← isUzEigenvalue_perm a σ, ← isUzEigenvalue_iff h]
  have : a ∘ σ = ![a (σ 0), a (σ 1), a (σ 2)] := by ext i; fin_cases i <;> rfl
  rw [← this]

lemma SharpLevel.of_perm {a : Fin 3 → ℕ} (σ : Equiv.Perm (Fin 3)) {M : ℤ} {μ : ℝ}
    (h : SharpLevel (a ∘ σ) M μ) : SharpLevel a M μ := by
  rcases h with ⟨⟨⟨τ, hτ⟩, hM⟩, h⟩ | h
  · exact Or.inl ⟨⟨⟨σ * τ, by rw [← hτ]; rfl⟩, hM⟩, h⟩
  · exact Or.inr h

/-- Two equal spins. -/
lemma sharp_of_equal {a : Fin 3 → ℕ} (ha : ∀ i, 1 ≤ a i) (σ : Equiv.Perm (Fin 3)) (h : a (σ 0) = a (σ 1))
    {M : ℤ} {μ : ℝ} (hμ : IsUzEigenvalue a M μ) (h0 : μ ≠ 0) : SharpLevel a M μ := by
  rw [level_iff σ (by omega), ← h] at hμ
  rcases ray_equal (ha _) (ha _) hμ (by simpa using h0) with ⟨h1, h2, h3, h4⟩ | h1
  · refine Or.inl ⟨⟨⟨σ * Equiv.swap 0 2, ?_⟩, h3⟩, ?_⟩
    · have e : ∀ i, (a ∘ (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 3))) i = a (σ (Equiv.swap 0 2 i)) := fun _ => rfl
      ext i
      rw [e]
      fin_cases i
      · exact h2
      · exact (h.symm.trans h1 : a (σ 1) = 2)
      · exact h1
    · rw [abs_mul, abs_two] at h4; linarith
  · exact .of_lt h1

/-- Two spins of one parity and a third of the other. -/
lemma sharp_of_mixed {a : Fin 3 → ℕ} (ha : ∀ i, 1 ≤ a i) (σ : Equiv.Perm (Fin 3))
    (h : a (σ 0) % 2 = a (σ 1) % 2) (h' : a (σ 2) % 2 ≠ a (σ 1) % 2)
    {M : ℤ} {μ : ℝ} (hμ : IsUzEigenvalue a M μ) (h0 : μ ≠ 0) : SharpLevel a M μ := by
  by_cases he : a (σ 0) = a (σ 1)
  · exact sharp_of_equal ha σ he hμ h0
  rw [level_iff σ (by omega)] at hμ
  refine .of_lt (lt_of_lt_of_le ?_ (ray_gap_mixed (by omega) (by omega) he _ hμ (by simpa using h0)))
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem slopeNu_lt : slopeNu < √1.53 / 2 := by
  unfold slopeNu
  have h1 : (4.242 : ℝ) / 3 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √((5 - 3 * √2) / 2) < √(1.53 / 4) := Real.sqrt_lt_sqrt (by
    have : √2 < 5 / 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith) (by linarith)
  refine h2.trans_eq ?_
  rw [Real.sqrt_div' _ (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The bound is attained. -/
theorem three_spin_attained {a : Fin 3 → ℕ} {M : ℤ} (h : RayExtremal a M) :
    IsUzEigenvalue a M slopeNu := by
  obtain ⟨⟨σ, hσ⟩, hM⟩ := h
  have e : ∀ i, a (σ i) = ![1, 2, 2] i := fun i => congrFun hσ i
  rw [level_iff (σ * Equiv.swap 0 2)]
  · change HasEigenvalue (toLin' (rayMatrix (a (σ 2)) (a (σ 1)) (a (σ 0)) M)) _
    rw [e, e, e]
    exact ray_equal_sharp hM
  · change (a (σ 2) + a (σ 1)) % 2 = 0
    rw [e, e]
    rfl

/-- **Theorem 1.1, part 1**: the spins do not all agree modulo one, or two are equal. -/
theorem three_spin_mixed_or_equal {a : Fin 3 → ℕ} (ha : ∀ i, 1 ≤ a i) {M : ℤ}
    (h : (∃ i j, a i % 2 ≠ a j % 2) ∨ ∃ i j, i ≠ j ∧ a i = a j) {μ : ℝ}
    (hμ : IsUzEigenvalue a M μ) (h0 : μ ≠ 0) : SharpLevel a M μ := by
  by_cases heq : ∃ i j, i ≠ j ∧ a i = a j
  · obtain ⟨i, j, hij, he⟩ := heq
    have hσ : ∀ i j : Fin 3, i ≠ j → ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by decide
    obtain ⟨σ, h1, h2⟩ := hσ i j hij
    exact sharp_of_equal ha σ (by rw [h1, h2, he]) hμ h0
  · obtain ⟨i, j, hij⟩ := h.resolve_right heq
    by_cases h01 : a 0 % 2 = a 1 % 2
    · refine sharp_of_mixed ha 1 h01 ?_ hμ h0
      change a 2 % 2 ≠ a 1 % 2
      fin_cases i <;> fin_cases j <;> simp at hij <;> omega
    by_cases h02 : a 0 % 2 = a 2 % 2
    · refine sharp_of_mixed ha (Equiv.swap 1 2) ?_ ?_ hμ h0
      · exact h02
      · change a 1 % 2 ≠ a 2 % 2
        omega
    · refine sharp_of_mixed ha (Equiv.swap 0 2) ?_ ?_ hμ h0
      · change a 2 % 2 = a 1 % 2
        omega
      · exact h01

/-- **Theorem 1.1, part 2**: `A < B < C` agree modulo one and `C - B ≤ 2`, or `A² ≤ B`, or `C ≥ 3B`, or
`A + |M| ≤ C - B`. -/
theorem three_spin_ordered {a : Fin 3 → ℕ} (ha : ∀ i, 1 ≤ a i) {M : ℤ} (h01 : a 0 < a 1)
    (h12 : a 1 < a 2) (hpar : ∀ i j, a i % 2 = a j % 2)
    (h : a 2 ≤ a 1 + 4 ∨ a 0 ^ 2 ≤ 2 * a 1 ∨ 3 * a 1 ≤ a 2 ∨ (a 0 : ℤ) + |M| ≤ (a 2 : ℤ) - a 1) {μ : ℝ}
    (hμ : IsUzEigenvalue a M μ) (h0 : μ ≠ 0) : SharpLevel a M μ := by
  have h0' : 2 * μ ≠ 0 := by simpa using h0
  have h1 := ha 0
  have p1 := hpar 0 1
  have p2 := hpar 1 2
  obtain ⟨m, hm⟩ : ∃ m, a 2 = a 1 + 2 * m := ⟨(a 2 - a 1) / 2, by omega⟩
  have hμ1 : HasEigenvalue (toLin' (rayMatrix (a 1) (a 1 + 2 * m) (a 0) M)) (2 * μ) := by
    have := (level_iff (a := a) (finRotate 3) (by change (a 1 + a 2) % 2 = 0; omega)).1 hμ
    change HasEigenvalue (toLin' (rayMatrix (a 1) (a 2) (a 0) M)) _ at this
    rwa [hm] at this
  have hμ2 : HasEigenvalue (toLin' (rayMatrix (a 0) (a 1) (a 2) M)) (2 * μ) :=
    (level_iff (a := a) 1 (by change (a 0 + a 1) % 2 = 0; omega)).1 hμ
  by_cases m1 : m = 1
  · subst m1; exact .of_five (ray_one h01 p1 h1 hμ1 h0').le
  by_cases m2 : m = 2
  · subst m2; exact .of_five (ray_two h01 p1 h1 hμ1 h0').le
  rcases h with h | h | h | h
  · omega
  · exact .of_five (ray_wedge h01 p1 (by omega) (wedge_of_sq_le h01 (by omega) h) hμ1 h0').le
  · exact .of_five (ray_moment h01 h12 p1 p2 (moment_of_three_mul_le h01 p1 h1 h) hμ2 h0').le
  · refine .of_five (le_trans ?_ (ray_contained h01 p1 (by omega) (by omega) _ hμ1 h0'))
    have : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    linarith

/-- **Theorem 1.1, part 3**: the smallest spin is at most `20`; from the finite calculation. -/
theorem three_spin_small (hfin : FiniteShells) {a : Fin 3 → ℕ} (ha : ∀ i, 1 ≤ a i) {M : ℤ}
    (h : ∃ i, a i ≤ 40) {μ : ℝ} (hμ : IsUzEigenvalue a M μ) (h0 : μ ≠ 0) : SharpLevel a M μ := by
  by_cases hc : (∃ i j, a i % 2 ≠ a j % 2) ∨ ∃ i j, i ≠ j ∧ a i = a j
  · exact three_spin_mixed_or_equal ha hc hμ h0
  push Not at hc
  obtain ⟨hpar, hne⟩ := hc
  -- order the spins
  set σ := Tuple.sort a with hσ
  have hmono : Monotone (a ∘ σ) := Tuple.monotone_sort a
  refine SharpLevel.of_perm σ ?_
  rw [← isUzEigenvalue_perm a σ] at hμ
  have ha' : ∀ i, 1 ≤ (a ∘ σ) i := fun i => ha _
  have hpar' : ∀ i j, (a ∘ σ) i % 2 = (a ∘ σ) j % 2 := fun i j => hpar _ _
  have hne' : ∀ i j, i ≠ j → (a ∘ σ) i ≠ (a ∘ σ) j := fun i j hij => hne _ _ (σ.injective.ne hij)
  have h40 : (a ∘ σ) 0 ≤ 40 := by
    obtain ⟨i, hi⟩ := h
    have := hmono (Fin.zero_le (σ.symm i))
    rw [Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply] at this
    exact this.trans hi
  have h01 : (a ∘ σ) 0 < (a ∘ σ) 1 := lt_of_le_of_ne (hmono (by decide)) (hne' 0 1 (by decide))
  have h12 : (a ∘ σ) 1 < (a ∘ σ) 2 := lt_of_le_of_ne (hmono (by decide)) (hne' 1 2 (by decide))
  generalize a ∘ σ = d at *
  by_cases hd : d 2 ≤ d 1 + 4 ∨ d 0 ^ 2 ≤ 2 * d 1 ∨ 3 * d 1 ≤ d 2 ∨ (d 0 : ℤ) + |M| ≤ (d 2 : ℤ) - d 1
  · exact three_spin_ordered ha' h01 h12 hpar' hd hμ h0
  push Not at hd
  obtain ⟨d1, d2, d3, -⟩ := hd
  have h0' : 2 * μ ≠ 0 := by simpa using h0
  have h1 := ha' 0
  have p1 := hpar' 0 1
  have p2 := hpar' 1 2
  obtain ⟨m, hm⟩ : ∃ m, d 2 = d 1 + 2 * m := ⟨(d 2 - d 1) / 2, by omega⟩
  have hμ1 : HasEigenvalue (toLin' (rayMatrix (d 1) (d 1 + 2 * m) (d 0) M)) (2 * μ) := by
    have := (level_iff (a := d) (finRotate 3) (by change (d 1 + d 2) % 2 = 0; omega)).1 hμ
    change HasEigenvalue (toLin' (rayMatrix (d 1) (d 2) (d 0) M)) _ at this
    rwa [hm] at this
  have hμ2 : HasEigenvalue (toLin' (rayMatrix (d 0) (d 1) (d 2) M)) (2 * μ) :=
    (level_iff (a := d) 1 (by change (d 0 + d 1) % 2 = 0; omega)).1 hμ
  rcases hfin (d 0) (d 1) m h1 h40 (by omega) d2 p1.symm (by omega) (by omega) with t | t | t | t
  · rw [← hm] at t
    exact .of_five (ray_moment h01 h12 p1 p2 t hμ2 h0').le
  · exact .of_five (ray_wedge h01 p1 (by omega) t hμ1 h0').le
  · have key := ray_row_bound (R := 16 / 25 * (2 * (m : ℝ) + 1) - 1 / 4) h01 p1 (by omega) (fun y hy => by
      have h2 := t y hy
      have h3 : (0 : ℚ) < 2 * m + 1 := by positivity
      rw [div_lt_iff₀ h3] at h2
      have h4 : ((rayR (d 1) m y + 1 / 4 : ℚ) : ℝ) < ((16 / 25 * (2 * (m : ℚ) + 1) : ℚ) : ℝ) := by exact_mod_cast h2
      push_cast at h4
      linarith) hμ1 h0'
    refine .of_five ?_
    have h5 : (0 : ℝ) < 2 * m + 1 := by positivity
    have h6 : (5 / 4 : ℝ) ^ 2 ≤ (2 * μ) ^ 2 := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have := sq_le_sq.1 h6
    rwa [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at this
  · refine .of_five (ray_lift h01 p1 h1 (by omega) (fun r hr => ?_) hμ1 h0').le
    obtain ⟨c, hc⟩ := t r hr
    exact ⟨_, hc.full⟩

end ThreeSpin

/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: the sites of a colour class by their
numbers.
-/
import VolumeGap.SmallRangePoint

namespace VolumeGap.SmallRange

open Finset Matrix

/-- The site with the number `k`. -/
def ptk (S w κ k : ℕ) : ℤ × ℤ :=
  (((2 * (k % w) + κ + (2 * (k / w) + 1) : ℕ) : ℤ), ((S + (2 * (k / w) + 1) - (2 * (k % w) + κ) : ℕ) : ℤ))

variable {S u v a z w κ : ℕ}

/-- What the layout needs. -/
structure Lay (S u v a z w κ : ℕ) : Prop where
  w0 : 3 ≤ w
  w19 : w ≤ 19
  S38 : S ≤ 38
  κ1 : κ ≤ 1
  top : 2 * w + κ = S + 1 ∨ 2 * w + κ = S + 2
  par : (u + v + (κ + 1)) % 2 = 0
  u38 : u ≤ 38
  v38 : v ≤ 38
  a38 : a ≤ 38
  z38 : z ≤ 38

lemma Lay.i_le (h : Lay S u v a z w κ) (k : ℕ) : 2 * (k % w) + κ ≤ S := by
  have := Nat.mod_lt k (show 0 < w by have := h.w0; omega)
  have := h.top
  omega

lemma ptk_colour (h : Lay S u v a z w κ) (k : ℕ) : gridColour S (ptk S w κ k) = false := by
  have := h.i_le k
  unfold gridColour ptk
  simp only [decide_eq_false_iff_not]
  omega

/-- A sum over the grid of a function that lives on the class. -/
lemma sum_class (h : Lay S u v a z w κ) {F : ℤ × ℤ → ℝ} (h0 : ∀ p, p ∉ gridSite S u v a z → F p = 0)
    (h1 : ∀ p, gridColour S p = true → F p = 0) :
    ∑ p ∈ gridSite S u v a z, F p = ∑ k ∈ range (38 * w), F (ptk S w κ k) := by
  have hw : 0 < w := by have := h.w0; omega
  have hinj : ∀ k ∈ range (38 * w), ∀ l ∈ range (38 * w), ptk S w κ k = ptk S w κ l → k = l := by
    intro k _ l _ hkl
    have i1 := h.i_le k
    have i2 := h.i_le l
    unfold ptk at hkl
    have e1 := congrArg Prod.fst hkl
    have e2 := congrArg Prod.snd hkl
    dsimp only at e1 e2
    have e3 : k % w = l % w := by omega
    have e4 : k / w = l / w := by omega
    rw [← Nat.mod_add_div k w, ← Nat.mod_add_div l w, e3, e4]
  rw [← sum_image (f := F) hinj]
  refine (sum_subset (inter_subset_left (s₂ := image (ptk S w κ) (range (38 * w)))) fun p hp hp' => ?_).symm.trans
    (sum_subset inter_subset_right fun p hp hp' => h0 p fun hp'' => hp' (mem_inter.2 ⟨hp'', hp⟩))
  by_contra hF
  refine hp' (mem_inter.2 ⟨hp, mem_image.2 ?_⟩)
  have hc : gridColour S p ≠ true := fun hc => hF (h1 p hc)
  obtain ⟨⟨m1, m2, m3, m4⟩, ⟨m5, m6, m7, m8⟩, m9, m10, m11, m12⟩ := mem_gridSite.1 hp
  obtain ⟨x, y⟩ := p
  dsimp only at m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12
  unfold gridColour at hc
  simp only [ne_eq, decide_eq_true_eq] at hc
  have l1 := h.κ1
  have l2 := h.par
  have l3 := h.u38
  have l4 := h.v38
  have l5 := h.top
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (x - y + S) / 2 by omega)
  obtain ⟨c, hc'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (x + y - S) / 2 by omega)
  have hx : x = i + c := by omega
  have hy : y = S + c - i := by omega
  obtain ⟨r, hr⟩ : ∃ r, c = 2 * r + 1 := ⟨c / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, i = 2 * d + κ := ⟨(i - κ) / 2, by omega⟩
  have hdw : d < w := by omega
  have hr38 : r < 38 := by omega
  refine ⟨d + w * r, mem_range.2 ?_, ?_⟩
  · calc d + w * r < w + w * r := by omega
      _ = w * (r + 1) := by ring
      _ ≤ w * 38 := Nat.mul_le_mul_left _ (by omega)
      _ = 38 * w := by ring
  · unfold ptk
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdw, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hdw]
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-- The neighbours of a site. -/
lemma ptk_up (h : Lay S u v a z w κ) (k : ℕ) : ptk S w κ (k + w) = ((ptk S w κ k).1 + 2, (ptk S w κ k).2 + 2) := by
  have i1 := h.i_le k
  have hw : 0 < w := by have := h.w0; omega
  unfold ptk
  rw [Nat.add_mod_right, Nat.add_div_right _ hw]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

lemma divmod_succ {w k : ℕ} (hk : k % w + 1 < w) : (k + 1) % w = k % w + 1 ∧ (k + 1) / w = k / w := by
  have hw : 0 < w := by omega
  have e : k + 1 = (k % w + 1) + w * (k / w) := by have := Nat.mod_add_div k w; omega
  constructor
  · conv_lhs => rw [e]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  · conv_lhs => rw [e]
    rw [Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hk, zero_add]

lemma ptk_right (h : Lay S u v a z w κ) {k : ℕ} (hk : k % w + 1 < w) :
    ptk S w κ (k + 1) = ((ptk S w κ k).1 + 2, (ptk S w κ k).2 - 2) := by
  have i1 := h.i_le (k + 1)
  obtain ⟨e1, e2⟩ := divmod_succ hk
  rw [e1] at i1
  unfold ptk
  rw [e1, e2]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

lemma ptk_diag (h : Lay S u v a z w κ) {k : ℕ} (hk : k % w + 1 < w) :
    ptk S w κ (k + w + 1) = ((ptk S w κ k).1 + 4, (ptk S w κ k).2) := by
  have := ptk_right h (k := k + w) (by rwa [Nat.add_mod_right])
  rw [this, ptk_up h]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

lemma ptk_left (h : Lay S u v a z w κ) {k : ℕ} (hk : k % w ≠ 0) :
    ptk S w κ (k + w - 1) = ((ptk S w κ k).1, (ptk S w κ k).2 + 4) := by
  have hw : 0 < w := by have := h.w0; omega
  have hk0 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk
    · exact h
  have e : k + w - 1 = k - 1 + w := by omega
  have e1 : (k - 1) % w + 1 < w := by
    have h1 : k - 1 = (k % w - 1) + w * (k / w) := by have := Nat.mod_add_div k w; omega
    have h2 := Nat.mod_lt k hw
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
  have h3 := ptk_right h e1
  rw [Nat.sub_add_cancel hk0] at h3
  rw [e, ptk_up h, h3]
  refine Prod.ext rfl ?_
  dsimp only; ring

/-- A shifted sum of squares. -/
lemma shift_le {z : ℕ → ℝ} {N : ℕ} (hz : ∀ k, N ≤ k → z k = 0) (m : ℕ) :
    ∑ k ∈ range N, z (k + m) ^ 2 ≤ ∑ k ∈ range N, z k ^ 2 := by
  have h1 : ∑ k ∈ range (m + N), z k ^ 2 = ∑ k ∈ range N, z k ^ 2 := by
    refine (sum_subset (range_mono (by omega)) fun k _ hk => ?_).symm
    rw [hz k (by simpa using hk)]; ring
  rw [← h1, sum_range_add]
  have h2 : 0 ≤ ∑ k ∈ range m, z k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [add_comm m]
  linarith

/-- The row in the form. -/
lemma rowF_sp {w : ℕ} (hw : 3 ≤ w) {X : ℕ → ℕ → ℕ} {z : ℕ → ℝ} {k X0 X1 X2 X3 X4 : ℕ} (hX : X k = sp 0 w X0 X1 X2 X3 X4) :
    rowF (w + 1) X z k = X4 * z k ^ 2 + 2 * z k * (X0 * z (k + w + 1) + X1 * z (k + w) + X2 * z (k + w - 1) + X3 * z (k + 1)) := by
  unfold rowF
  rw [hX, sum_range_succ]
  have h4 : sp 0 w X0 X1 X2 X3 X4 (w + 1) = X4 := by
    unfold sp
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have h3 : sp 0 w X0 X1 X2 X3 X4 w = X3 := by
    unfold sp
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  have h0 : ∑ i ∈ range w, ((sp 0 w X0 X1 X2 X3 X4 i : ℕ) : ℝ) * z (k + (w + 1 - i)) =
      ∑ i ∈ range 3, ((sp 0 w X0 X1 X2 X3 X4 i : ℕ) : ℝ) * z (k + (w + 1 - i)) := by
    refine (sum_subset (range_mono hw) fun i hi hi' => ?_).symm
    have h5 := mem_range.1 hi
    have h6 : ¬i < 3 := fun h => hi' (mem_range.2 h)
    have : sp 0 w X0 X1 X2 X3 X4 i = 0 := by
      unfold sp
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [this]; simp
  have s0 : sp 0 w X0 X1 X2 X3 X4 0 = X0 := rfl
  have s1 : sp 0 w X0 X1 X2 X3 X4 1 = X1 := rfl
  have s2 : sp 0 w X0 X1 X2 X3 X4 2 = X2 := rfl
  rw [h0, h4, h3, sum_range_succ, sum_range_succ, sum_range_one, s0, s1, s2, show k + (w + 1 - 0) = k + w + 1 by omega,
    show k + (w + 1 - 1) = k + w by omega, show k + (w + 1 - 2) = k + w - 1 by omega, show k + (w + 1 - w) = k + 1 by omega]

end VolumeGap.SmallRange

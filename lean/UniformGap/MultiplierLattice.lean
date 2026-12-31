/-
"A Uniform Volume Gap at Equal Weights", Section 2.3: summation by parts on the lattice. Functions of
the lattice whose sum vanishes (`Null`), the identity `⟨Z ψ, U ψ⟩ = ∑ W |ψ|²` for the squared links
and the symmetry of `Z`, both for finitely supported functions on the whole lattice.
-/
import UniformGap.Diagonal

namespace UniformGap

open VolumeGap Finset

/-! ### Finitely supported functions with sum zero -/

/-- A finitely supported function on the lattice with sum zero. -/
def Null (G : ℤ × ℤ → ℝ) : Prop := G.support.Finite ∧ ∑ᶠ q, G q = 0

lemma Null.add {F G : ℤ × ℤ → ℝ} (hF : Null F) (hG : Null G) : Null fun q => F q + G q :=
  ⟨(hF.1.union hG.1).subset (Function.support_add F G), by
    rw [finsum_add_distrib hF.1 hG.1, hF.2, hG.2, add_zero]⟩

lemma Null.neg {F : ℤ × ℤ → ℝ} (hF : Null F) : Null fun q => -F q :=
  ⟨by rw [Function.support_fun_neg]; exact hF.1, by rw [finsum_neg_distrib, hF.2, neg_zero]⟩

/-- The translation of the lattice by `(s, t)`. -/
def latShift (s t : ℤ) : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.addRight s).prodCongr (Equiv.addRight t)

lemma shift_mk (s t i j : ℤ) : latShift s t (i, j) = (i + s, j + t) := rfl

lemma null_shift (s t : ℤ) {F : ℤ × ℤ → ℝ} (hF : F.support.Finite) :
    Null fun q => F (latShift s t q) - F q := by
  have h1 : (fun q => F (latShift s t q)).support.Finite :=
    hF.preimage (latShift s t).injective.injOn
  refine ⟨(h1.union hF).subset (Function.support_sub _ F), ?_⟩
  rw [finsum_sub_distrib h1 hF, finsum_comp_equiv (latShift s t), sub_self]

/-- From a null difference to finite sums. -/
lemma Null.sum_le {A B : ℤ × ℤ → ℝ} (h : Null fun q => A q - B q) {I O : Finset (ℤ × ℤ)}
    (hA : ∀ q ∉ O, A q ≤ 0) (hB : ∀ q ∉ I, B q = 0) : ∑ q ∈ I, B q ≤ ∑ q ∈ O, A q := by
  classical
  obtain ⟨hf, h0⟩ := h
  set T := hf.toFinset ∪ (I ∪ O)
  have hT : (fun q => A q - B q).support ⊆ T := fun q hq => by
    simp only [T, coe_union, Set.Finite.coe_toFinset]; exact Or.inl hq
  rw [finsum_eq_sum_of_support_subset _ hT, sum_sub_distrib, sub_eq_zero] at h0
  have hI : ∑ q ∈ I, B q = ∑ q ∈ T, B q :=
    sum_subset (subset_union_left.trans subset_union_right) fun q _ hq => hB q hq
  rw [hI, ← h0, ← sum_sdiff (subset_union_right.trans subset_union_right : O ⊆ T)]
  have : ∑ q ∈ T \ O, A q ≤ 0 := sum_nonpos fun q hq => hA q (mem_sdiff.1 hq).2
  linarith

lemma Null.sum_eq {A B : ℤ × ℤ → ℝ} (h : Null fun q => A q - B q) {I O : Finset (ℤ × ℤ)}
    (hA : ∀ q ∉ O, A q = 0) (hB : ∀ q ∉ I, B q = 0) : ∑ q ∈ I, B q = ∑ q ∈ O, A q := by
  refine le_antisymm (h.sum_le (fun q hq => (hA q hq).le) hB) ?_
  refine Null.sum_le ?_ (fun q hq => (hB q hq).le) hA
  have := h.neg
  simpa only [neg_sub] using this

/-! ### Coordinates -/

lemma eu_add_left (i j : ℤ) : eu (i + 2, j) = eu (i, j) + 1 := by
  unfold eu el ek; push_cast; ring
lemma eu_sub_left (i j : ℤ) : eu (i - 2, j) = eu (i, j) - 1 := by
  unfold eu el ek; push_cast; ring
lemma eu_add_right (i j : ℤ) : eu (i, j + 2) = eu (i, j) + 1 := by
  unfold eu el ek; push_cast; ring
lemma eu_sub_right (i j : ℤ) : eu (i, j - 2) = eu (i, j) - 1 := by
  unfold eu el ek; push_cast; ring
lemma ed_add_left (i j : ℤ) : ed (i + 2, j) = ed (i, j) + 1 := by
  unfold ed el ek; push_cast; ring
lemma ed_sub_left (i j : ℤ) : ed (i - 2, j) = ed (i, j) - 1 := by
  unfold ed el ek; push_cast; ring
lemma ed_add_right (i j : ℤ) : ed (i, j + 2) = ed (i, j) - 1 := by
  unfold ed el ek; push_cast; ring
lemma ed_sub_right (i j : ℤ) : ed (i, j - 2) = ed (i, j) + 1 := by
  unfold ed el ek; push_cast; ring

variable (c : Spins)

/-- The link `x_ℓ` as a function of `2ℓ`. -/
noncomputable def Spins.lx (i : ℤ) : ℝ := √(linkSq c.a c.m ((i : ℝ) / 2))
/-- The link `y_k` as a function of `2k`. -/
noncomputable def Spins.ly (j : ℤ) : ℝ := √(linkSq c.b c.n ((j : ℝ) / 2))

lemma linkX_mk (i j : ℤ) : c.linkX (i, j) = c.lx i := rfl
lemma linkY_mk (i j : ℤ) : c.linkY (i, j) = c.ly j := rfl

/-- The multiplier matrix `U` on a function; the same formula as the frozen `Spins.mulU`. -/
noncomputable def Spins.mulU' (α β : ℝ → ℝ) (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  α (eu p) * ((c.linkX (p.1 + 2, p.2) * v (p.1 + 2, p.2) + c.linkY p * v (p.1, p.2 - 2)) -
      (c.linkX p * v (p.1 - 2, p.2) + c.linkY (p.1, p.2 + 2) * v (p.1, p.2 + 2))) +
    β (ed p) * ((c.linkX (p.1 + 2, p.2) * v (p.1 + 2, p.2) +
        c.linkY (p.1, p.2 + 2) * v (p.1, p.2 + 2)) -
      (c.linkX p * v (p.1 - 2, p.2) + c.linkY p * v (p.1, p.2 - 2)))

/-- The weight (6) with the squares of the links. -/
noncomputable def Spins.WL (α β : ℝ → ℝ) (p : ℤ × ℤ) : ℝ :=
  c.lx p.1 ^ 2 * (α (eu p - 1) + β (ed p - 1))
    - c.lx (p.1 + 2) ^ 2 * (α (eu p + 1) + β (ed p + 1))
    + c.ly p.2 ^ 2 * (β (ed p + 1) - α (eu p - 1))
    + c.ly (p.2 + 2) ^ 2 * (α (eu p + 1) - β (ed p - 1))

lemma support_finite_of_mul {f ψ : ℤ × ℤ → ℝ} (hψ : ψ.support.Finite) (e : ℤ × ℤ ≃ ℤ × ℤ)
    (h : ∀ q, ψ (e q) = 0 → f q = 0) : f.support.Finite :=
  (hψ.preimage e.injective.injOn).subset fun q hq h' => hq (h q h')

/-- **Equation (6)** on the whole lattice: the mixed terms cancel on each unit square. -/
lemma null_multiplier (α β : ℝ → ℝ) {ψ : ℤ × ℤ → ℝ} (hψ : ψ.support.Finite) :
    Null fun q => c.Z ψ q * c.mulU' α β ψ q - c.WL α β q * ψ q ^ 2 := by
  have e0 : ∀ g : ℤ × ℤ → ℝ, (fun q => g q * ψ q ^ 2).support.Finite := fun g =>
    support_finite_of_mul hψ (Equiv.refl _) fun q h => by
      rw [Equiv.refl_apply] at h; simp [h]
  have h1 := null_shift 2 0 (e0 fun q => c.lx q.1 ^ 2 * (α (eu q - 1) + β (ed q - 1)))
  have h2 := null_shift (-2) 0 (e0 fun q => -(c.lx (q.1 + 2) ^ 2 * (α (eu q + 1) + β (ed q + 1))))
  have h3 := null_shift 0 2 (e0 fun q => c.ly q.2 ^ 2 * (β (ed q + 1) - α (eu q - 1)))
  have h4 := null_shift 0 (-2) (e0 fun q => c.ly (q.2 + 2) ^ 2 * (α (eu q + 1) - β (ed q - 1)))
  have h5 := null_shift 2 (-2)
    (F := fun q => 2 * α (eu q) * c.lx q.1 * c.ly (q.2 + 2) * ψ (q.1, q.2 + 2) * ψ (q.1 - 2, q.2))
    (support_finite_of_mul hψ (latShift (-2) 0) fun ⟨i, j⟩ h => by
      rw [shift_mk, add_zero, ← sub_eq_add_neg] at h; simp [h])
  have h6 := null_shift 2 2
    (F := fun q => 2 * β (ed q) * c.lx q.1 * c.ly q.2 * ψ (q.1, q.2 - 2) * ψ (q.1 - 2, q.2))
    (support_finite_of_mul hψ (latShift (-2) 0) fun ⟨i, j⟩ h => by
      rw [shift_mk, add_zero, ← sub_eq_add_neg] at h; simp [h])
  convert ((h1.add h2).add (h3.add h4)).add (h5.add h6) using 2 with q
  obtain ⟨i, j⟩ := q
  simp only [shift_mk, add_zero, ← sub_eq_add_neg, add_sub_cancel_right, sub_add_cancel,
    eu_add_left, eu_sub_left, eu_add_right, eu_sub_right, ed_add_left, ed_sub_left, ed_add_right,
    ed_sub_right, Spins.Z, linkOp, linkX_mk, linkY_mk, Spins.mulU', Spins.WL]
  ring

/-- `Z` is symmetric. -/
lemma null_symm {φ χ : ℤ × ℤ → ℝ} (hφ : φ.support.Finite) :
    Null fun q => φ q * c.Z χ q - χ q * c.Z φ q := by
  have h1 := null_shift 2 0 (F := fun q => c.lx q.1 * φ (q.1 - 2, q.2) * χ q)
    (support_finite_of_mul hφ (latShift (-2) 0) fun ⟨i, j⟩ h => by
      rw [shift_mk, add_zero, ← sub_eq_add_neg] at h; simp [h])
  have h2 := (null_shift 2 0 (F := fun q => c.lx q.1 * χ (q.1 - 2, q.2) * φ q)
    (support_finite_of_mul hφ (Equiv.refl _) fun q h => by
      rw [Equiv.refl_apply] at h; simp [h])).neg
  have h3 := null_shift 0 2 (F := fun q => c.ly q.2 * φ (q.1, q.2 - 2) * χ q)
    (support_finite_of_mul hφ (latShift 0 (-2)) fun ⟨i, j⟩ h => by
      rw [shift_mk, add_zero, ← sub_eq_add_neg] at h; simp [h])
  have h4 := (null_shift 0 2 (F := fun q => c.ly q.2 * χ (q.1, q.2 - 2) * φ q)
    (support_finite_of_mul hφ (Equiv.refl _) fun q h => by
      rw [Equiv.refl_apply] at h; simp [h])).neg
  convert (h1.add h2).add (h3.add h4) using 2 with q
  obtain ⟨i, j⟩ := q
  simp only [shift_mk, add_zero, add_sub_cancel_right, Spins.Z, linkOp, linkX_mk, linkY_mk]
  ring

end UniformGap

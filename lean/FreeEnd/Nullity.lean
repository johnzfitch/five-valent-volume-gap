/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 5: the nullity of the strip from the grids, and the positive list from
the list with the zeros.
-/
import FreeEnd.FormLimit
import FreeEnd.Count
import FreeEnd.NullityCases
import HalfStrip.CompactBand

namespace FreeEnd.Nullity

open HalfStrip Set Filter Topology

variable {m dn : ℕ} {lam : ℤ} {c : ℝ} {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ}

/-- In the end the grids of a sequence are large against the differences of the outer spins. -/
theorem eventually_big (hc : 0 < c) (h : Grids m dn lam c S o) : ∀ᶠ k in atTop, Big (S k) (o k 0) (o k 1) (o k 2) (o k 3) := by
  set D := 2 * m + dn + lam.natAbs with hD
  filter_upwards [(kp_top hc h).eventually_ge_atTop (4 * D + 5 : ℝ), ev_cap hc h 3 (D + 10)] with k h1 h2
  obtain ⟨-, h4, h3⟩ := h.family k
  obtain ⟨h5, h6⟩ := pattern_abs h3
  have h7 := h3.2.2
  have h8 : 8 * D + 9 ≤ S k := by
    unfold kp at h1
    exact_mod_cast (by linarith : (8 * D + 9 : ℝ) ≤ S k)
  have h9 : 3 * S k + 2 * D + 21 ≤ o k 0 + o k 1 := by
    change 3 * (((S k : ℝ) + 1) / 2) + (D + 10) ≤ ((o k 0 : ℝ) + o k 1) / 2 + 1 at h2
    exact_mod_cast (by linarith : (3 * S k + 2 * D + 21 : ℝ) ≤ o k 0 + o k 1)
  clear h1 h2 h3
  generalize o k 0 = x at *
  generalize o k 1 = y at *
  generalize o k 2 = z at *
  generalize o k 3 = w at *
  refine ⟨h4, min (min x y) (min z w), D, ⟨by omega, by omega, by omega, by omega⟩, ?_, by omega, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · omega

/-- **The nullity** of the strip operator, without the limit `c → 0`. -/
theorem nullity (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (hc : 0 < c) :
    Module.finrank ℝ (graphKer (stripGraph m (dn / 2) lam c (Even dn))) = {R | leftFree m dn R ∧ rightFree lam R}.ncard := by
  obtain ⟨S, o, h⟩ := exists_grids m dn lam hpar hc
  obtain ⟨k, h1, h2⟩ := ((h.limits hpar hc).1.and (eventually_big hc h)).exists
  rw [← h1, (Op.finite_isImage (S k) (o k 0) (o k 1) (o k 2) (o k 3)).finrank_ker (mul_pos two_pos (Op.pairSum_pos _ _))]
  have h3 := (h.family k).2.2
  have h4 := (h.family k).2.1
  obtain ⟨h5, h6⟩ := pattern_abs h3
  rcases Nat.mod_two_eq_zero_or_one (S k) with h7 | h7
  · exact srcNull_common_even h2 h3 h7 (hmn (Nat.even_iff.2 (by omega)))
  · exact srcNull_common_odd h2 h3 h7

/-! ### The positive list -/

/-- A common frequency gives exactly one zero value. -/
theorem zeros_encard (hpar : (lam - dn) % 2 = 0) :
    {q | IsRecord dn q ∧ recordValue m dn lam q = 0}.encard = ({R | leftFree m dn R ∧ rightFree lam R}.ncard : ℕ∞) := by
  have h1 : {q | IsRecord dn q ∧ recordValue m dn lam q = 0} = (fun R : ℕ => (R, 0)) '' {R | leftFree m dn R ∧ rightFree lam R} := by
    ext ⟨R, j⟩
    simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hq, h0⟩
      obtain ⟨h2, h3⟩ := (Count.recordValue_eq_zero hq.1).1 h0
      exact ⟨R, h3, rfl, h2.symm⟩
    · rintro ⟨R', h2, rfl, rfl⟩
      have hR : 0 < R' ∧ R' % 2 = dn % 2 := by
        have h3 := h2.2
        unfold rightFree at h3
        have hk := abs_cases lam
        split_ifs at h3 with hl
        · obtain ⟨l, h4, -⟩ := h3; omega
        · obtain ⟨l, h4⟩ := h3; omega
      exact ⟨hR, (Count.recordValue_eq_zero hR.1).2 ⟨rfl, h2⟩⟩
  have hinj : Function.Injective fun R : ℕ => (R, 0) := fun a b hab => (Prod.mk.inj hab).1
  rw [h1, hinj.encard_image, ((leftFree_finite m dn).subset fun R hR => hR.1).cast_ncard_eq]

/-- The positive list is the list with the zeros after the zeros. -/
theorem endLevel_eq_formLevel (hpar : (lam - dn) % 2 = 0) (i : ℕ) :
    endLevel m dn lam i = formLevel m dn lam ({R | leftFree m dn R ∧ rightFree lam R}.ncard + i) := by
  unfold endLevel formLevel
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  rcases lt_or_ge x 0 with hx | hx
  · have h1 : {q | IsRecord dn q ∧ 0 < recordValue m dn lam q ∧ recordValue m dn lam q ≤ x} = ∅ :=
      eq_empty_of_forall_notMem fun q hq => by have := hq.2.1; have := hq.2.2; linarith
    have h2 : {q | IsRecord dn q ∧ recordValue m dn lam q ≤ x} = ∅ :=
      eq_empty_of_forall_notMem fun q hq => by have := Count.recordValue_nonneg (m := m) (dn := dn) (lam := lam) q; have := hq.2; linarith
    simp [h1, h2]
  have h1 : {q | IsRecord dn q ∧ recordValue m dn lam q ≤ x} = {q | IsRecord dn q ∧ recordValue m dn lam q = 0} ∪
      {q | IsRecord dn q ∧ 0 < recordValue m dn lam q ∧ recordValue m dn lam q ≤ x} := by
    ext q
    simp only [mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨h2, h3⟩
      rcases (Count.recordValue_nonneg (m := m) (dn := dn) (lam := lam) q).eq_or_lt with h4 | h4
      · exact .inl ⟨h2, h4.symm⟩
      · exact .inr ⟨h2, h4, h3⟩
    · rintro (⟨h2, h3⟩ | ⟨h2, -, h3⟩)
      · exact ⟨h2, h3.trans_le hx⟩
      · exact ⟨h2, h3⟩
  have h2 : Disjoint {q | IsRecord dn q ∧ recordValue m dn lam q = 0}
      {q | IsRecord dn q ∧ 0 < recordValue m dn lam q ∧ recordValue m dn lam q ≤ x} :=
    Set.disjoint_left.2 fun q h3 h4 => h4.2.1.ne' h3.2
  rw [h1, encard_union_eq h2, zeros_encard hpar, Nat.cast_add]
  exact (ENat.add_lt_add_iff_left (ENat.natCast_ne_top _)).symm

/-- **The low levels**, from the limit of the min-max values and the nullity. -/
theorem low_levels (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    Tendsto (fun c => len c * sigma m (dn / 2) lam (Even dn) c i) (𝓝[>] 0) (𝓝 (endLevel m dn lam i)) := by
  rw [endLevel_eq_formLevel hpar]
  refine (form_limit hpar hmn _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  obtain ⟨-, h1, -⟩ := minMaxValue_eq (stripGraph_isClosed _ _ _ _ _) (fun g hg => stripGraph_closable _ _ _ _ _ hg)
    (stripGraph_compactDomain hpar hc) (sigma_isSingularList (m := m) hpar hc)
  rw [← h1 i, nullity hpar hmn hc]

end FreeEnd.Nullity

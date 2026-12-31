/-
"The Volume Gap at Five-Valent Vertices", Proposition 6.13 (zigzag structure, `sec6_tone.tex`) and the
first formula of Lemma F.1 (`appE_jtwo.tex`, label `lem:rowdiag`): the sites on two neighbouring diagonals
form one path, and `‖T x‖²` is a sum over the diagonals.

All diagonals are doubled: `δ = 2d`, and the neighbours of `δ` are `δ ± 2`. The final statements are in
`Remaining.lean`.
-/
import VolumeGap.Grid

namespace VolumeGap

open Matrix Finset

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The sites on the two neighbouring diagonals `δ` and `δ + 2`. -/
def zigzagSites (S a₂ a₃ a₄ a₅ : ℕ) (δ : ℤ) : Finset (ℤ × ℤ) :=
  gridDiag S a₂ a₃ a₄ a₅ δ ∪ gridDiag S a₂ a₃ a₄ a₅ (δ + 2)

lemma mem_zigzagSites {δ : ℤ} {p : ℤ × ℤ} : p ∈ zigzagSites S a₂ a₃ a₄ a₅ δ ↔
    p ∈ gridSite S a₂ a₃ a₄ a₅ ∧ (p.1 - p.2 = δ ∨ p.1 - p.2 = δ + 2) := by
  unfold zigzagSites gridDiag
  rw [mem_union, mem_filter, mem_filter]
  tauto

/-- The point of the zigzag with `2b + 2c = v`. -/
def zigSite (a₂ a₃ : ℕ) (δ v : ℤ) : ℤ × ℤ :=
  if ((v + δ) / 2 - a₂ - a₃) % 2 = 0 then ((v + δ) / 2, (v - δ) / 2) else ((v + δ) / 2 + 1, (v - δ) / 2 - 1)

lemma zigSite_of_mem {δ : ℤ} {p : ℤ × ℤ} (hp : p ∈ zigzagSites S a₂ a₃ a₄ a₅ δ) :
    zigSite a₂ a₃ δ (p.1 + p.2) = p := by
  rw [mem_zigzagSites, mem_gridSite] at hp
  unfold zigSite
  split_ifs <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

/-- The zigzag has no holes. -/
lemma zigSite_mem {δ v : ℤ} (h1 : -(S : ℤ) ≤ δ) (h2 : δ + 2 ≤ S) {p q : ℤ × ℤ}
    (hp : p ∈ zigzagSites S a₂ a₃ a₄ a₅ δ) (hq : q ∈ zigzagSites S a₂ a₃ a₄ a₅ δ)
    (hpv : p.1 + p.2 ≤ v) (hvq : v ≤ q.1 + q.2) (hv : (v - (p.1 + p.2)) % 2 = 0) :
    zigSite a₂ a₃ δ v ∈ zigzagSites S a₂ a₃ a₄ a₅ δ ∧
      (zigSite a₂ a₃ δ v).1 + (zigSite a₂ a₃ δ v).2 = v := by
  rw [mem_zigzagSites, mem_gridSite] at hp hq ⊢
  obtain ⟨⟨⟨p1, p2, p3, p4⟩, ⟨p5, p6, p7, p8⟩, p9, p10, p11, p12⟩, p13⟩ := hp
  obtain ⟨⟨⟨q1, q2, q3, q4⟩, ⟨q5, q6, q7, q8⟩, q9, q10, q11, q12⟩, q13⟩ := hq
  unfold zigSite
  split_ifs with h <;> dsimp only
  · refine ⟨⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, Or.inl ?_⟩, ?_⟩ <;> omega
  · refine ⟨⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, Or.inr ?_⟩, ?_⟩ <;> omega

lemma tEntry_eq_zero_of_sum {p q : ℤ × ℤ} (h1 : q.1 + q.2 ≠ p.1 + p.2 + 2) (h2 : p.1 + p.2 ≠ q.1 + q.2 + 2) :
    tEntry S a₂ a₃ a₄ a₅ p q = 0 := by
  unfold tEntry linkKernel
  split_ifs <;> first | rfl | omega

lemma tEntry_symm (p q : ℤ × ℤ) : tEntry S a₂ a₃ a₄ a₅ p q = tEntry S a₂ a₃ a₄ a₅ q p := linkKernel_symm p q

/-- **Proposition 6.13, the path.** The sites on two neighbouring diagonals, in the order of `2b + 2c`,
are a chain. -/
theorem zigzag_path {δ : ℤ} (h1 : -(S : ℤ) ≤ δ) (h2 : δ + 2 ≤ S) :
    ∃ (N : ℕ) (c : ℕ → ℝ) (r : ℤ) (e : Fin N ≃ zigzagSites S a₂ a₃ a₄ a₅ δ),
      (∀ i j, tEntry S a₂ a₃ a₄ a₅ (e i) (e j) = jacobi N c i j) ∧ (∀ i, 1 ≤ i → i < N → 0 < c i) ∧
      ∀ i, (e i : ℤ × ℤ).1 - (e i : ℤ × ℤ).2 = if ((i : ℕ) + r) % 2 = 0 then δ else δ + 2 := by
  classical
  rcases (zigzagSites S a₂ a₃ a₄ a₅ δ).eq_empty_or_nonempty with h0 | hne
  · have : IsEmpty (zigzagSites S a₂ a₃ a₄ a₅ δ) := by rw [h0]; infer_instance
    exact ⟨0, fun _ => 0, 0, Equiv.equivOfIsEmpty _ _, fun i => i.elim0, fun i _ h => by omega, fun i => i.elim0⟩
  obtain ⟨p, hp, hpm⟩ := exists_min_image _ (fun p : ℤ × ℤ => p.1 + p.2) hne
  obtain ⟨q, hq, hqm⟩ := exists_max_image _ (fun p : ℤ × ℤ => p.1 + p.2) hne
  have par : ∀ r ∈ zigzagSites S a₂ a₃ a₄ a₅ δ, (r.1 + r.2 - (p.1 + p.2)) % 2 = 0 := fun r hr => by
    have h3 := (mem_gridSite.1 (mem_zigzagSites.1 hr).1).2.2.2.2.2
    have h4 := (mem_gridSite.1 (mem_zigzagSites.1 hp).1).2.2.2.2.2
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, q.1 + q.2 = p.1 + p.2 + 2 * m :=
    ⟨((q.1 + q.2 - (p.1 + p.2)) / 2).toNat, by have := hpm q hq; have := par q hq; omega⟩
  have mem : ∀ i : Fin (m + 1), zigSite a₂ a₃ δ (p.1 + p.2 + 2 * (i : ℕ)) ∈ zigzagSites S a₂ a₃ a₄ a₅ δ ∧
      (zigSite a₂ a₃ δ (p.1 + p.2 + 2 * (i : ℕ))).1 + (zigSite a₂ a₃ δ (p.1 + p.2 + 2 * (i : ℕ))).2 =
        p.1 + p.2 + 2 * (i : ℕ) := fun i =>
    zigSite_mem h1 h2 hp hq (by omega) (by have := i.2; omega) (by omega)
  let f : Fin (m + 1) → zigzagSites S a₂ a₃ a₄ a₅ δ := fun i => ⟨_, (mem i).1⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have h3 := congrArg (fun r : zigzagSites S a₂ a₃ a₄ a₅ δ => (r : ℤ × ℤ).1 + (r : ℤ × ℤ).2) hij
      dsimp only [f] at h3
      rw [(mem i).2, (mem j).2] at h3
      exact Fin.ext (by omega)
    · rintro ⟨r, hr⟩
      have h3 := hpm r hr
      have h4 := hqm r hr
      have h5 := par r hr
      refine ⟨⟨((r.1 + r.2 - (p.1 + p.2)) / 2).toNat, by omega⟩, Subtype.ext ?_⟩
      dsimp only [f]
      rw [show p.1 + p.2 + 2 * ((((r.1 + r.2 - (p.1 + p.2)) / 2).toNat : ℕ) : ℤ) = r.1 + r.2 by omega]
      exact zigSite_of_mem hr
  let s : ℕ → ℤ × ℤ := fun i => zigSite a₂ a₃ δ (p.1 + p.2 + 2 * (i : ℕ))
  refine ⟨m + 1, fun i => tEntry S a₂ a₃ a₄ a₅ (s (i - 1)) (s i), (p.1 + p.2 + δ) / 2 - a₂ - a₃,
    Equiv.ofBijective f hf, fun i j => ?_, fun i hi hi' => ?_, fun i => ?_⟩
  · change tEntry S a₂ a₃ a₄ a₅ (s i) (s j) = _
    simp only [jacobi]
    split_ifs with h3 h4
    · rw [h3, Nat.add_sub_cancel]
    · rw [h4, Nat.add_sub_cancel, tEntry_symm]
    · have e1 := (mem i).2
      have e2 := (mem j).2
      exact tEntry_eq_zero_of_sum (by simp only [s]; omega) (by simp only [s]; omega)
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    change 0 < tEntry S a₂ a₃ a₄ a₅ (s j) (s (j + 1))
    have m1 := (mem ⟨j, by omega⟩).1
    have m2 := (mem ⟨j + 1, hi'⟩).1
    have m3 := (mem ⟨j, by omega⟩).2
    have m4 := (mem ⟨j + 1, hi'⟩).2
    change s j ∈ _ at m1
    change s (j + 1) ∈ _ at m2
    change (s j).1 + (s j).2 = _ at m3
    change (s (j + 1)).1 + (s (j + 1)).2 = _ at m4
    have m5 : (s (j + 1) = ((s j).1 + 2, (s j).2)) ∨ (s (j + 1) = ((s j).1, (s j).2 + 2)) := by
      rw [mem_zigzagSites, mem_gridSite] at m1 m2
      simp only [Prod.ext_iff]
      dsimp only at m3 m4
      push_cast at m4
      omega
    have m1' := (mem_zigzagSites.1 m1).1
    have m2' := (mem_zigzagSites.1 m2).1
    unfold tEntry
    rcases m5 with h | h
    · rw [h] at m2' ⊢
      rw [linkKernel_right]
      exact div_pos (gridX_pos_of_mem m2' (by simpa using m1')) (by norm_num)
    · rw [h] at m2' ⊢
      rw [linkKernel_up]
      exact div_pos (gridD_pos_of_mem m2' (by simpa using m1')) (by norm_num)
  · change (zigSite a₂ a₃ δ (p.1 + p.2 + 2 * (i : ℕ))).1 - (zigSite a₂ a₃ δ (p.1 + p.2 + 2 * (i : ℕ))).2 = _
    have h3 := mem_zigzagSites.1 hp
    have h4 := (mem_gridSite.1 h3.1).2.2.2.2.2
    unfold zigSite
    split_ifs <;> dsimp only <;> omega

/-- **Proposition 6.13, the imbalance**: the numbers of sites on two neighbouring diagonals differ by at
most one. -/
theorem zigzag_imbalance {δ : ℤ} (h1 : -(S : ℤ) ≤ δ) (h2 : δ + 2 ≤ S) :
    |((gridDiag S a₂ a₃ a₄ a₅ δ).card : ℤ) - (gridDiag S a₂ a₃ a₄ a₅ (δ + 2)).card| ≤ 1 := by
  classical
  obtain ⟨N, c, r, e, -, -, he⟩ := zigzag_path (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅) h1 h2
  have count : ∀ δ', δ' = δ ∨ δ' = δ + 2 → ((gridDiag S a₂ a₃ a₄ a₅ δ').card : ℤ) =
      ∑ i ∈ range N, if (if ((i : ℤ) + r) % 2 = 0 then δ else δ + 2) = δ' then 1 else 0 := by
    intro δ' hδ'
    have e1 : gridDiag S a₂ a₃ a₄ a₅ δ' = (zigzagSites S a₂ a₃ a₄ a₅ δ).filter fun p => p.1 - p.2 = δ' := by
      ext p
      rw [mem_filter, mem_zigzagSites, gridDiag, mem_filter]
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨⟨h3, by omega⟩, h4⟩
      · rintro ⟨⟨h3, -⟩, h4⟩; exact ⟨h3, h4⟩
    rw [e1, card_filter, Nat.cast_sum, ← sum_coe_sort, ← Equiv.sum_comp e,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => if (if ((i : ℤ) + r) % 2 = 0 then δ else δ + 2) = δ'
        then (1 : ℤ) else 0)]
    exact sum_congr rfl fun i _ => by rw [he i]; push_cast; rfl
  rw [count δ (Or.inl rfl), count (δ + 2) (Or.inr rfl), ← sum_sub_distrib]
  have key : ∀ N : ℕ, ∑ i ∈ range N, (((if (if ((i : ℤ) + r) % 2 = 0 then δ else δ + 2) = δ then 1 else 0) : ℤ) -
      if (if ((i : ℤ) + r) % 2 = 0 then δ else δ + 2) = δ + 2 then 1 else 0) =
        if (N : ℤ) % 2 = 0 then 0 else if r % 2 = 0 then 1 else -1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, ih]
      push_cast
      split_ifs <;> omega
  rw [key]
  split_ifs <;> norm_num

/-- **Lemma F.1, the first formula**, for a vector on the whole grid: `‖T x‖²` is the sum over the
diagonals `ρ` of `‖Z(ρ - 1, ρ) x_{ρ-1} + Z(ρ + 1, ρ) x_{ρ+1}‖²`. -/
theorem norm_sq_by_diagonals (P : ℤ → Prop) [DecidablePred P] (x : ℤ × ℤ → ℝ) :
    ∑ p ∈ gridSite S a₂ a₃ a₄ a₅ with P (p.1 - p.2),
        (∑ q ∈ gridSite S a₂ a₃ a₄ a₅, tEntry S a₂ a₃ a₄ a₅ p q * x q) ^ 2 =
      ∑ ρ ∈ (Icc (-(S : ℤ)) S).filter P, ∑ r : gridDiag S a₂ a₃ a₄ a₅ ρ,
        ((zBlock S a₂ a₃ a₄ a₅ (ρ - 2) ρ *ᵥ fun q => x q) r +
          (zBlock S a₂ a₃ a₄ a₅ (ρ + 2) ρ *ᵥ fun q => x q) r) ^ 2 := by
  classical
  have row : ∀ ρ, ∀ r ∈ gridDiag S a₂ a₃ a₄ a₅ ρ,
      ∑ q ∈ gridSite S a₂ a₃ a₄ a₅, tEntry S a₂ a₃ a₄ a₅ r q * x q =
        ∑ q ∈ gridDiag S a₂ a₃ a₄ a₅ (ρ - 2), tEntry S a₂ a₃ a₄ a₅ r q * x q +
          ∑ q ∈ gridDiag S a₂ a₃ a₄ a₅ (ρ + 2), tEntry S a₂ a₃ a₄ a₅ r q * x q := by
    intro ρ r hr
    have hr' := (mem_filter.1 hr).2
    unfold gridDiag
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    by_cases h3 : q.1 - q.2 = ρ - 2
    · rw [ite_eq_left h3, ite_eq_right (by omega), add_zero]
    · by_cases h4 : q.1 - q.2 = ρ + 2
      · rw [ite_eq_right h3, ite_eq_left h4, zero_add]
      · rw [ite_eq_right h3, ite_eq_right h4, add_zero]
        have : tEntry S a₂ a₃ a₄ a₅ r q = 0 := linkKernel_eq_zero_of_diag (by omega) (by omega)
        rw [this, zero_mul]
  rw [← sum_fiberwise_of_maps_to (s := (gridSite S a₂ a₃ a₄ a₅).filter fun p => P (p.1 - p.2))
    (t := (Icc (-(S : ℤ)) S).filter P) (g := fun p => p.1 - p.2) (fun p hp => ?_)]
  · refine sum_congr rfl fun ρ hρ => ?_
    have e1 : ((gridSite S a₂ a₃ a₄ a₅).filter fun p => P (p.1 - p.2)).filter (fun p => p.1 - p.2 = ρ) =
        gridDiag S a₂ a₃ a₄ a₅ ρ := by
      ext p
      rw [mem_filter, mem_filter, gridDiag, mem_filter]
      constructor
      · rintro ⟨⟨h3, -⟩, h4⟩; exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩; exact ⟨⟨h3, h4 ▸ (mem_filter.1 hρ).2⟩, h4⟩
    rw [e1, ← sum_coe_sort]
    refine sum_congr rfl fun r _ => ?_
    rw [row ρ r r.2, ← sum_coe_sort (gridDiag S a₂ a₃ a₄ a₅ (ρ - 2)),
      ← sum_coe_sort (gridDiag S a₂ a₃ a₄ a₅ (ρ + 2))]
    rfl
  · obtain ⟨h3, h4⟩ := mem_filter.1 hp
    have := mem_gridSite.1 h3
    exact mem_filter.2 ⟨mem_Icc.2 (by omega), h4⟩

end VolumeGap

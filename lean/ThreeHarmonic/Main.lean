/-
"Three Harmonic Numbers" (`uniform_gap/growth/patterns/three.tex`): the second term of the first level for half-odd common spin, and the patterns
with the smallest level. All spins are doubled.
-/
import PhaseRule.Main
import FixedDifferences.Spins
import ThreeHarmonic.MainSorted
import ThreeHarmonic.MainGrids
import ThreeHarmonic.MainTable

namespace ThreeHarmonic

open HalfStrip VolumeGap FreeEnd FixedDifferences Filter Topology

/-! ### FROZEN definitions

`p 0, p 1, p 2` are the three doubled spins of equal parity, and `p₀` is the fourth one. -/

/-- `k_i = p₁ + p₂ + p₃ - 2 p_i - p₀ - 1/2`, display (1), from the doubled spins. -/
def shift (p : Fin 3 → ℕ) (p₀ : ℕ) (i : Fin 3) : ℤ := ((∑ j, (p j : ℤ)) - 2 * p i - p₀ - 1) / 2

/-- `d = |k + 1/2| - 1/2`. -/
def cell (k : ℤ) : ℕ := if 0 ≤ k then k.toNat else (-k - 1).toNat

/-- The sum of the three harmonic numbers. -/
noncomputable def cost (p : Fin 3 → ℕ) (p₀ : ℕ) : ℝ := ∑ i, (harmonic (cell (shift p p₀ i)) : ℝ)

/-- The number of nonnegative shifts. -/
def signs (p : Fin 3 → ℕ) (p₀ : ℕ) : ℕ := (Finset.univ.filter fun i => 0 ≤ shift p p₀ i).card

/-- `a_* = π / 2` if an odd number of shifts are nonnegative, and `π` otherwise. -/
noncomputable def lead (p : Fin 3 → ℕ) (p₀ : ℕ) : ℝ := if Odd (signs p p₀) then Real.pi / 2 else Real.pi

/-- The three spins have equal parity, and the fourth has the other one. -/
def IsOdd (p : Fin 3 → ℕ) (p₀ : ℕ) : Prop := (∀ i, p i % 2 = p 0 % 2) ∧ p₀ % 2 ≠ p 0 % 2

/-- The four spins. -/
def quad (p : Fin 3 → ℕ) (p₀ : ℕ) : Fin 4 → ℕ := ![p 0, p 1, p 2, p₀]

/-! ### The shifts and the effective length -/

theorem two_shift {p : Fin 3 → ℕ} {p₀ : ℕ} (hp : IsOdd p p₀) (i : Fin 3) :
    2 * shift p p₀ i + 1 = (p 0 : ℤ) + p 1 + p 2 - 2 * p i - p₀ := by
  obtain ⟨h1, h2⟩ := hp
  have e1 := h1 1
  have e2 := h1 2
  rw [shift, Fin.sum_univ_three]
  omega

theorem signs_eq (p : Fin 3 → ℕ) (p₀ : ℕ) : signs p p₀ = MainTable.count (shift p p₀ 0) (shift p p₀ 1) (shift p p₀ 2) := by
  rw [signs, Finset.card_filter, Fin.sum_univ_three, MainTable.count]

theorem cost_eq (p : Fin 3 → ℕ) (p₀ : ℕ) : cost p p₀ = (harmonic (cell (shift p p₀ 0)) : ℝ) + harmonic (cell (shift p p₀ 1)) +
    harmonic (cell (shift p p₀ 2)) := by
  rw [cost, Fin.sum_univ_three]

theorem cell_eq (k : ℤ) : cell k = ((2 * k + 1).natAbs - 1) / 2 := by
  rw [cell]
  split_ifs <;> omega

theorem lead_pos (p : Fin 3 → ℕ) (p₀ : ℕ) : 0 < lead p p₀ := by
  rw [lead]
  split_ifs <;> positivity

/-- The first level of four spins with half-odd common spin has the length `L + 4 - 5 log 2 - γ - ∑ H_{d_i}` at the leading term `a_*`. -/
theorem hasLength {p : Fin 3 → ℕ} {p₀ : ℕ} (hp : IsOdd p p₀) :
    PhaseRule.IntegralLength.HasLength (fun c => spinSigma (quad p p₀) c 0) (lead p p₀) (PhaseRule.IntegralSorted.base - cost p p₀) := by
  classical
  have k0 := two_shift hp 0
  have k1 := two_shift hp 1
  have k2 := two_shift hp 2
  obtain ⟨h1, h2⟩ := hp
  have e1 := h1 1
  have h3 := RulesFirst.hasPattern_of (c := p 2) (d := p₀) e1.symm
  have h4 := PhaseRule.IntegralSorted.half_spin (o := quad p p₀) 1 h3 (Nat.odd_iff.2 (by have := h1 2; omega))
  have h5 : (if Xor (((p 2 : ℤ) - p₀).natAbs < 2 * (((p 0 : ℤ) - p 1).natAbs / 2)) (0 < (p 0 : ℤ) + p 1 - (p 2 + p₀)) then Real.pi / 2 else Real.pi) =
      lead p p₀ := by
    rw [lead]
    refine if_congr ?_ rfl rfl
    rw [signs_eq, MainTable.count, Nat.odd_iff, Xor]
    by_cases s0 : 0 ≤ shift p p₀ 0 <;> by_cases s1 : 0 ≤ shift p p₀ 1 <;> by_cases s2 : 0 ≤ shift p p₀ 2 <;>
      norm_num only [s0, s1, s2, ite_true, ite_false, iff_true, iff_false] <;> omega
  rw [h5] at h4
  have h6 : (harmonic ((2 * (((p 0 : ℤ) - p 1).natAbs / 2) + ((p 2 : ℤ) - p₀).natAbs - 1) / 2) : ℝ) +
      harmonic (((2 * (((((p 0 : ℤ) - p 1).natAbs / 2 : ℕ)) : ℤ) - (((p 2 : ℤ) - p₀).natAbs : ℕ)).natAbs - 1) / 2) +
        harmonic ((((p 0 : ℤ) + p 1 - (p 2 + p₀)).natAbs - 1) / 2) = cost p p₀ := by
    rw [cost_eq, cell_eq, cell_eq, cell_eq, show ((p 0 : ℤ) + p 1 - (p 2 + p₀)) = 2 * shift p p₀ 2 + 1 by omega]
    congr 1
    by_cases h : ((p 0 : ℤ) - p 1 ≤ 0 ∧ (p 2 : ℤ) - p₀ ≤ 0) ∨ (0 ≤ (p 0 : ℤ) - p 1 ∧ 0 ≤ (p 2 : ℤ) - p₀)
    · rw [add_comm]
      congr 4 <;> omega
    · congr 4 <;> omega
  rw [h6] at h4
  exact h4

/-- The four spins have the shape of others if the three do up to their order, with the same difference for the fourth. -/
theorem sameShape_quad {p q : Fin 3 → ℕ} {p₀ q₀ : ℕ} (π : Equiv.Perm (Fin 3)) (t : ℤ) (h : ∀ i, (p (π i) : ℤ) = q i + t)
    (h0 : (p₀ : ℤ) = q₀ + t) : SameShape (quad p p₀) (quad q q₀) := by
  obtain ⟨ρ, r0, r1, r2, r3⟩ := MainTable.extend π
  have key : ∀ i : Fin 3, quad p p₀ i.castSucc = p i := fun i => by fin_cases i <;> rfl
  refine ⟨t, ρ, fun r => ?_⟩
  fin_cases r
  · change ((quad p p₀ (ρ 0) : ℕ) : ℤ) = q 0 + t; rw [r0, key, h]
  · change ((quad p p₀ (ρ 1) : ℕ) : ℤ) = q 1 + t; rw [r1, key, h]
  · change ((quad p p₀ (ρ 2) : ℕ) : ℤ) = q 2 + t; rw [r2, key, h]
  · change ((quad p p₀ (ρ 3) : ℕ) : ℤ) = q₀ + t; rw [r3]; exact h0

/-! ### FROZEN statements -/

/-- **Theorems 1.1 and 7.1**: `σ(c) = a_*/L + (a_*/L²) (5 log 2 - 4 + γ + ∑ H_{d_i}) + o(L⁻²)`. -/
theorem second_term {p : Fin 3 → ℕ} {p₀ : ℕ} (hp : IsOdd p p₀) :
    Tendsto (fun c => len c ^ 2 * (spinSigma (quad p p₀) c 0 - lead p p₀ / len c)) (𝓝[>] 0)
      (𝓝 (lead p p₀ * (5 * Real.log 2 - 4 + Real.eulerMascheroniConstant + cost p p₀))) := by
  have h := (hasLength hp).second
  rwa [show -(lead p p₀ * (PhaseRule.IntegralSorted.base - cost p p₀)) =
    lead p p₀ * (5 * Real.log 2 - 4 + Real.eulerMascheroniConstant + cost p p₀) by rw [PhaseRule.IntegralSorted.base]; ring] at h

/-- Patterns with a smaller leading term, or with the same leading term and a smaller cost, have smaller levels for small `c`. -/
theorem eventually_lt {p q : Fin 3 → ℕ} {p₀ q₀ : ℕ} (hp : IsOdd p p₀) (hq : IsOdd q q₀)
    (h : lead p p₀ < lead q q₀ ∨ (lead p p₀ = lead q q₀ ∧ cost p p₀ < cost q q₀)) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, spinSigma (quad p p₀) c 0 < spinSigma (quad q q₀) c 0 := by
  apply PhaseRule.Rule.exists_Ioo
  rcases h with h | ⟨h, h'⟩
  · exact PhaseRule.IntegralLength.eventually_lt_of_limit (hasLength hp).limit (hasLength hq).limit h
  · exact (h ▸ hasLength hp).lt (hasLength hq) (by linarith)

/-- **Corollary 1.2**: `(B - 1/2, B, B, B)` has a strictly smaller level than any other pattern, for all small `c`. -/
theorem winner {o : Fin 4 → ℕ} (ho : ¬SameShape o ![0, 1, 1, 1]) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, spinSigma ![0, 1, 1, 1] c 0 < spinSigma o c 0 := by
  exact PhaseRule.Rule.exists_Ioo (MainSorted.winner_eventually ho)

/-- **Corollary 1.2** for the finite levels: at equal second smallest spin and equal common spin, on all large grids near such a `c`. The spins are
given in an order with the pattern `(m, n, λ)`. -/
theorem winner_grids {m dn : ℕ} {lam : ℤ} (ho : ¬(∃ o : Fin 4 → ℕ, HasPattern m dn lam (o 0) (o 1) (o 2) (o 3) ∧ SameShape o ![0, 1, 1, 1])) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, ∃ δ > (0 : ℝ), ∃ B₀ : ℕ, ∀ S B o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ →
      IsFamily 0 1 1 S B B B (B - 1) → secondSmallest o₂ o₃ o₄ o₅ = B → B₀ ≤ B → |ratio S B B - c| ≤ δ →
        level (gridMatrix 2 2 S B B B (B - 1)) 0 < level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) 0 := by
  by_cases hex : ∃ o : Fin 4 → ℕ, HasPattern m dn lam (o 0) (o 1) (o 2) (o 3)
  · obtain ⟨o, h⟩ := hex
    obtain ⟨c₀, hc₀, h1⟩ := winner fun h' => ho ⟨o, h, h'⟩
    refine ⟨c₀, hc₀, fun c hc => MainGrids.grids hc.1 ?_⟩
    have h2 := h1 c hc
    have h3 : HasPattern 0 1 1 (![0, 1, 1, 1] ((Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 0)) (![0, 1, 1, 1] ((Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 1))
        (![0, 1, 1, 1] ((Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 2)) (![0, 1, 1, 1] ((Equiv.swap 0 3 : Equiv.Perm (Fin 4)) 3)) := by
      change |((1 : ℕ) : ℤ) - (1 : ℕ)| = _ ∧ |((1 : ℕ) : ℤ) - (0 : ℕ)| = _ ∧ ((1 : ℕ) : ℤ) + (1 : ℕ) - ((1 : ℕ) + (0 : ℕ)) = _
      simp
    rw [spinSigma_eq _ h3 hc.1, spinSigma_eq (o := o) 1 h hc.1] at h2
    exact h2
  · exact ⟨1, one_pos, fun c _ => ⟨1, one_pos, 0, fun S B o₂ o₃ o₄ o₅ hf => absurd ⟨![o₂, o₃, o₄, o₅], hf.2.2⟩ hex⟩⟩

/-- The table: the shifts, in some order, of the patterns with leading term `π / 2` and cost at most two. -/
theorem cost_le_two {p : Fin 3 → ℕ} {p₀ : ℕ} (hp : IsOdd p p₀) : (lead p p₀ = Real.pi / 2 ∧ cost p p₀ ≤ 2) ↔
    ∃ π : Equiv.Perm (Fin 3), (fun i => shift p p₀ (π i)) ∈ ({![0, 0, 0], ![1, -1, -1], ![2, 0, 0], ![3, -1, -1], ![0, -2, -2]} : Set (Fin 3 → ℤ)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have k0 := two_shift hp 0
    have k1 := two_shift hp 1
    have k2 := two_shift hp 2
    have e1 := hp.1 1
    have e2 := hp.1 2
    have h3 : signs p p₀ % 2 = 1 := by
      by_contra h
      rw [lead, ite_eq_right (mt Nat.odd_iff.1 h)] at h1
      linarith [Real.pi_pos]
    rw [signs_eq] at h3
    rw [cost_eq] at h2
    obtain ⟨π, h4⟩ := MainTable.check (by omega) (by omega) h3 h2
    have h5 : ∀ i, ![shift p p₀ 0, shift p p₀ 1, shift p p₀ 2] i = shift p p₀ i := fun i => by fin_cases i <;> rfl
    rw [h5, h5, h5] at h4
    have h6 : (fun i => shift p p₀ (π i)) = ![shift p p₀ (π 0), shift p p₀ (π 1), shift p p₀ (π 2)] := by
      funext i; fin_cases i <;> rfl
    refine ⟨π, ?_⟩
    rw [h6]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h4
    rcases h4 with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;> simp
  · rintro ⟨π, h⟩
    have h1 : cost p p₀ = (harmonic (cell (shift p p₀ (π 0))) : ℝ) + harmonic (cell (shift p p₀ (π 1))) + harmonic (cell (shift p p₀ (π 2))) := by
      rw [cost, ← Equiv.sum_comp π, Fin.sum_univ_three]
    have h2 : signs p p₀ = MainTable.count (shift p p₀ (π 0)) (shift p p₀ (π 1)) (shift p p₀ (π 2)) := by
      rw [signs, Finset.card_filter, ← Equiv.sum_comp π, Fin.sum_univ_three, MainTable.count]
    have key : ∀ {a b c : ℤ}, (fun i => shift p p₀ (π i)) = ![a, b, c] → MainTable.count a b c % 2 = 1 → cell a ≤ 3 → cell b ≤ 3 → cell c ≤ 3 →
        MainTable.six (cell a) + MainTable.six (cell b) + MainTable.six (cell c) ≤ 12 → lead p p₀ = Real.pi / 2 ∧ cost p p₀ ≤ 2 :=
      fun {a b c} h h3 ha hb hc h4 => by
        have e0 : shift p p₀ (π 0) = a := congrFun h 0
        have e1 : shift p p₀ (π 1) = b := congrFun h 1
        have e2 : shift p p₀ (π 2) = c := congrFun h 2
        rw [e0, e1, e2] at h1 h2
        refine ⟨by rw [lead, ite_eq_left (Nat.odd_iff.2 (h2 ▸ h3))], ?_⟩
        have h5 : ((MainTable.six (cell a) + MainTable.six (cell b) + MainTable.six (cell c) : ℕ) : ℝ) ≤ 12 := by exact_mod_cast h4
        push_cast at h5
        rw [MainTable.six_eq ha, MainTable.six_eq hb, MainTable.six_eq hc] at h5
        linarith
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h | h <;> exact key h (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The shifts determine the pattern. -/
theorem shape_of_shifts {p q : Fin 3 → ℕ} {p₀ q₀ : ℕ} (hp : IsOdd p p₀) (hq : IsOdd q q₀) (π : Equiv.Perm (Fin 3))
    (h : ∀ i, shift p p₀ (π i) = shift q q₀ i) : SameShape (quad p p₀) (quad q q₀) := by
  have a0 := two_shift hp (π 0)
  have a1 := two_shift hp (π 1)
  have a2 := two_shift hp (π 2)
  have b0 := two_shift hq 0
  have b1 := two_shift hq 1
  have b2 := two_shift hq 2
  rw [h] at a0 a1 a2
  have h1 : (p (π 0) : ℤ) + p (π 1) + p (π 2) = p 0 + p 1 + p 2 := by
    have := Equiv.sum_comp π fun i => (p i : ℤ)
    rwa [Fin.sum_univ_three, Fin.sum_univ_three] at this
  refine sameShape_quad π ((p (π 0) : ℤ) - q 0) (fun i => ?_) (by omega)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

/-- **Corollary 1.3** (fixed diameter): for each `D = d / 2 > 0` the pattern `(B - 1/2, B, B + D - 1/2, B + D - 1/2)` has the smallest level among the
patterns with this diameter, with one bound for `c`. -/
theorem fixed_diameter {d : ℕ} (hd : 1 ≤ d) : diameter ![0, 1, d, d] = d ∧ ∃ c₀ > (0 : ℝ), ∀ c ∈ Set.Ioo 0 c₀, ∀ o : Fin 4 → ℕ, diameter o = d →
    ¬SameShape o ![0, 1, d, d] → spinSigma ![0, 1, d, d] c 0 < spinSigma o c 0 := by
  exact MainSorted.fixed hd

/-- **Corollary 6.2** (reflection), `p ↦ C - p`: the leading terms are `π / 2` and `π`, and the quotient of the larger and the smaller level is
`2 + o(1 / L)`. -/
theorem reflection {p p' : Fin 3 → ℕ} {p₀ p₀' : ℕ} (hp : IsOdd p p₀) {C : ℕ} (h : ∀ i, p i + p' i = C) (h0 : p₀ + p₀' = C)
    (h1 : lead p p₀ = Real.pi / 2) : lead p' p₀' = Real.pi ∧ cost p' p₀' = cost p p₀ ∧
      Tendsto (fun c => len c * (spinSigma (quad p' p₀') c 0 / spinSigma (quad p p₀) c 0 - 2)) (𝓝[>] 0) (𝓝 0) := by
  have hp' : IsOdd p' p₀' := by
    have e := h 0
    have e1 := hp.2
    refine ⟨fun i => ?_, by omega⟩
    have := h i
    have := hp.1 i
    omega
  have k : ∀ i, shift p' p₀' i = -shift p p₀ i - 1 := fun i => by
    have := two_shift hp i
    have := two_shift hp' i
    have := h 0
    have := h 1
    have := h 2
    have := h i
    omega
  have hcell : ∀ i, cell (shift p' p₀' i) = cell (shift p p₀ i) := fun i => by
    rw [k, cell_eq, cell_eq]
    omega
  have hcost : cost p' p₀' = cost p p₀ := by simp only [cost, hcell]
  have hlead : lead p' p₀' = Real.pi := by
    have h3 : signs p p₀ % 2 = 1 := by
      by_contra h
      rw [lead, ite_eq_right (mt Nat.odd_iff.1 h)] at h1
      linarith [Real.pi_pos]
    rw [lead, ite_eq_right]
    rw [Nat.odd_iff]
    rw [signs_eq, MainTable.count] at h3 ⊢
    rw [k, k, k]
    split_ifs at h3 ⊢ <;> first | omega | norm_num at h3 ⊢
  refine ⟨hlead, hcost, ?_⟩
  have h3 := hasLength hp
  have h4 := hasLength hp'
  rw [h1] at h3
  rw [hlead, hcost] at h4
  have h5 := ((h3.2.sub h4.2).mul h4.ratio).const_mul 2
  rw [sub_self, zero_mul, mul_zero] at h5
  refine h5.congr' ?_
  filter_upwards [h3.pos, h4.pos] with c hc hc'
  have := Real.pi_pos.ne'
  field_simp
  ring

end ThreeHarmonic

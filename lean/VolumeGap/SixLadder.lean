/-
The six-valent ladder of Appendix H as equations on coefficients. Only the moduli of the entries enter,
the phases are free. A site is `(ρ, i, side)`: the row `ρ` (`true` is `c₊`), the block `i ≤ n`, and the side
`L` or `R`. The chain with the row `c₊` at even `i` is solved from the block `n` down to the block `0`.
-/
import VolumeGap.SixGrowth

namespace VolumeGap

open Finset

/-- The rung strength `x`. -/
noncomputable def sixX (n : ℕ) : ℝ := √((n : ℝ) * (n + 2)) / 4

/-- The moduli of Proposition H.1: the rung vectors `u = (uL, uR)` and the dimers `η`. -/
structure SixData (n : ℕ) (uL uR η : Bool → ℕ → ℂ) : Prop where
  Lp : ∀ i ≤ n, ‖uL true i‖ ^ 2 = ((n : ℝ) + 1 - i) / (2 * n + 4)
  Rp : ∀ i ≤ n, ‖uR true i‖ ^ 2 = ((n : ℝ) + 3 + i) / (2 * n + 4)
  Lm : ∀ i ≤ n, ‖uL false i‖ ^ 2 = ((n : ℝ) + 2 + i) * i / (n * (2 * i + 2))
  Rm : ∀ i ≤ n, ‖uR false i‖ ^ 2 = ((n : ℝ) - i) * (i + 2) / (n * (2 * i + 2))
  link : ∀ ρ i, i ≤ n + 1 → ‖η ρ i‖ ^ 2 = ((n : ℝ) + 1 - i) * (n + 2 + i) * i * (i + 1) / 16

/-- The component of the coefficients along the rung vector. -/
noncomputable def sixQ (uL uR L R : Bool → ℕ → ℂ) (ρ : Bool) (i : ℕ) : ℂ :=
  star (uL ρ i) * L ρ i + star (uR ρ i) * R ρ i

/-- The coefficient of `(X - Y) ψ` at the site `(ρ, i, L)`. -/
noncomputable def sixEqL (n : ℕ) (uL uR η L R : Bool → ℕ → ℂ) (ρ : Bool) (i : ℕ) : ℂ :=
  sixX n * uL ρ i * sixQ uL uR L R (!ρ) i - η ρ i * R ρ (i - 1)

/-- The coefficient of `(X - Y) ψ` at the site `(ρ, i, R)`. -/
noncomputable def sixEqR (n : ℕ) (uL uR η L R : Bool → ℕ → ℂ) (ρ : Bool) (i : ℕ) : ℂ :=
  sixX n * uR ρ i * sixQ uL uR L R (!ρ) i - star (η ρ (i + 1)) * L ρ (i + 1)

/-- The row of the second chain in the block `i`. -/
def sixRow (i : ℕ) : Bool := decide (i % 2 = 0)

lemma sixRow_succ (i : ℕ) : sixRow (i + 1) = !sixRow i := by
  unfold sixRow
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have : (i + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (i + 1) % 2 = 0 := by omega
    simp [h, this]

variable {n : ℕ} {uL uR η : Bool → ℕ → ℂ}

lemma sixX_pos (hn : 1 ≤ n) : 0 < sixX n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold sixX; positivity

lemma ne_zero_of_sq {z : ℂ} {r : ℝ} (h : ‖z‖ ^ 2 = r) (hr : 0 < r) : z ≠ 0 := by
  rintro rfl
  simp at h
  linarith

lemma eq_zero_of_sq {z : ℂ} {r : ℝ} (h : ‖z‖ ^ 2 = r) (hr : r = 0) : z = 0 := by
  rw [hr] at h
  simpa using h

namespace SixData

variable (h : SixData n uL uR η)
include h

lemma link_ne (ρ : Bool) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : η ρ i ≠ 0 := by
  refine ne_zero_of_sq (h.link ρ i (by omega)) ?_
  have a1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have a2 : (i : ℝ) ≤ n := by exact_mod_cast h2
  have : 0 < (n : ℝ) + 1 - i := by linarith
  positivity

lemma link_zero (ρ : Bool) : η ρ 0 = 0 :=
  eq_zero_of_sq (h.link ρ 0 (by omega)) (by simp)

lemma link_end (ρ : Bool) : η ρ (n + 1) = 0 :=
  eq_zero_of_sq (h.link ρ (n + 1) le_rfl) (by push_cast; ring)

lemma L_ne {ρ : Bool} {i : ℕ} (h2 : i ≤ n) (hρ : ρ = true ∨ 1 ≤ i) : uL ρ i ≠ 0 := by
  have a2 : (i : ℝ) ≤ n := by exact_mod_cast h2
  have : 0 < (n : ℝ) + 1 - i := by linarith
  cases ρ with
  | true => exact ne_zero_of_sq (h.Lp i h2) (by positivity)
  | false =>
    have a1 : (1 : ℝ) ≤ i := by exact_mod_cast (hρ.resolve_left (by simp))
    exact ne_zero_of_sq (h.Lm i h2) (by have : (0 : ℝ) < n := (by linarith); positivity)

lemma R_ne {ρ : Bool} {i : ℕ} (h2 : i ≤ n) (hρ : ρ = true ∨ i < n) : uR ρ i ≠ 0 := by
  cases ρ with
  | true => exact ne_zero_of_sq (h.Rp i h2) (by positivity)
  | false =>
    have h3 : i < n := hρ.resolve_left (by simp)
    have a1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast h3
    have a0 : (0 : ℝ) ≤ i := by positivity
    have : (0 : ℝ) < n - i := by linarith
    exact ne_zero_of_sq (h.Rm i h2) (by have : (0 : ℝ) < n := (by linarith); positivity)

lemma L_zero : uL false 0 = 0 := eq_zero_of_sq (h.Lm 0 (by omega)) (by simp)

lemma R_zero : uR false n = 0 := eq_zero_of_sq (h.Rm n le_rfl) (by simp)

lemma unit (hn : 1 ≤ n) (ρ : Bool) {i : ℕ} (hi : i ≤ n) : ‖uL ρ i‖ ^ 2 + ‖uR ρ i‖ ^ 2 = 1 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  cases ρ with
  | true => rw [h.Lp i hi, h.Rp i hi]; field_simp; ring
  | false => rw [h.Lm i hi, h.Rm i hi]; field_simp; ring

lemma L_le (hn : 1 ≤ n) (ρ : Bool) {i : ℕ} (hi : i ≤ n) : ‖uL ρ i‖ ≤ 1 := by
  have := h.unit hn ρ hi
  nlinarith [norm_nonneg (uL ρ i), sq_nonneg ‖uR ρ i‖]

lemma R_le (hn : 1 ≤ n) (ρ : Bool) {i : ℕ} (hi : i ≤ n) : ‖uR ρ i‖ ≤ 1 := by
  have := h.unit hn ρ hi
  nlinarith [norm_nonneg (uR ρ i), sq_nonneg ‖uL ρ i‖]

/-! ### Uniqueness -/

variable {L R : Bool → ℕ → ℂ}

lemma forward (hn : 1 ≤ n) (hR : R false n = 0) {ρ : Bool} {i : ℕ} (hi : i + 1 ≤ n)
    (e1 : sixEqR n uL uR η L R (!ρ) i = 0) (e2 : sixEqL n uL uR η L R ρ (i + 1) = 0)
    (z1 : L ρ i = 0) (z2 : R ρ i = 0) : L (!ρ) (i + 1) = 0 ∧ R (!ρ) (i + 1) = 0 := by
  have hx : (sixX n : ℂ) ≠ 0 := by exact_mod_cast (sixX_pos hn).ne'
  have q0 : sixQ uL uR L R ρ i = 0 := by simp [sixQ, z1, z2]
  have a1 : L (!ρ) (i + 1) = 0 := by
    rw [sixEqR, Bool.not_not, q0, mul_zero, zero_sub, neg_eq_zero] at e1
    exact (mul_eq_zero.1 e1).resolve_left (star_ne_zero.2 (h.link_ne _ (by omega) hi))
  have a2 : sixQ uL uR L R (!ρ) (i + 1) = 0 := by
    rw [sixEqL, Nat.add_sub_cancel, z2, mul_zero, sub_zero] at e2
    exact (mul_eq_zero.1 e2).resolve_left (mul_ne_zero hx (h.L_ne hi (Or.inr (by omega))))
  refine ⟨a1, ?_⟩
  rw [sixQ, a1, mul_zero, zero_add] at a2
  by_cases hc : (!ρ) = true ∨ i + 1 < n
  · exact (mul_eq_zero.1 a2).resolve_left (star_ne_zero.2 (h.R_ne hi hc))
  · push Not at hc
    have : (!ρ) = false := by simpa using hc.1
    rw [this, show i + 1 = n by omega, hR]

lemma backward (hn : 1 ≤ n) (hL : L false 0 = 0) {ρ : Bool} {i : ℕ} (hi : i + 1 ≤ n)
    (e1 : sixEqR n uL uR η L R ρ i = 0) (e2 : sixEqL n uL uR η L R (!ρ) (i + 1) = 0)
    (z1 : L ρ (i + 1) = 0) (z2 : R ρ (i + 1) = 0) : L (!ρ) i = 0 ∧ R (!ρ) i = 0 := by
  have hx : (sixX n : ℂ) ≠ 0 := by exact_mod_cast (sixX_pos hn).ne'
  have q0 : sixQ uL uR L R ρ (i + 1) = 0 := by simp [sixQ, z1, z2]
  have a1 : R (!ρ) i = 0 := by
    rw [sixEqL, Bool.not_not, q0, mul_zero, zero_sub, neg_eq_zero, Nat.add_sub_cancel] at e2
    exact (mul_eq_zero.1 e2).resolve_left (h.link_ne _ (by omega) hi)
  have a2 : sixQ uL uR L R (!ρ) i = 0 := by
    rw [sixEqR, z1, mul_zero, sub_zero] at e1
    exact (mul_eq_zero.1 e1).resolve_left (mul_ne_zero hx (h.R_ne (by omega) (Or.inr (by omega))))
  refine ⟨?_, a1⟩
  rw [sixQ, a1, mul_zero, add_zero] at a2
  by_cases hc : (!ρ) = true ∨ 1 ≤ i
  · exact (mul_eq_zero.1 a2).resolve_left (star_ne_zero.2 (h.L_ne (by omega) hc))
  · push Not at hc
    have : (!ρ) = false := by simpa using hc.1
    rw [this, show i = 0 by omega, hL]

/-- A solution of all equations that vanishes at the right end of the second chain vanishes. For odd `n`
the equations force this. -/
theorem unique (hn : 1 ≤ n) (hL : L false 0 = 0) (hR : R false n = 0)
    (eL : ∀ ρ, ∀ i ≤ n, sixEqL n uL uR η L R ρ i = 0) (eR : ∀ ρ, ∀ i ≤ n, sixEqR n uL uR η L R ρ i = 0)
    (htop : Even n → L true n = 0 ∧ R true n = 0) :
    ∀ ρ, ∀ i ≤ n, L ρ i = 0 ∧ R ρ i = 0 := by
  have hx : (sixX n : ℂ) ≠ 0 := by exact_mod_cast (sixX_pos hn).ne'
  -- the first chain
  have c1 : ∀ i ≤ n, L (!sixRow i) i = 0 ∧ R (!sixRow i) i = 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      change L false 0 = 0 ∧ R false 0 = 0
      refine ⟨hL, ?_⟩
      have e := eL true 0 (by omega)
      rw [sixEqL, h.link_zero, zero_mul, sub_zero] at e
      have q := (mul_eq_zero.1 e).resolve_left (mul_ne_zero hx (h.L_ne (by omega) (Or.inl rfl)))
      rw [sixQ, Bool.not_true, hL, mul_zero, zero_add] at q
      exact (mul_eq_zero.1 q).resolve_left (star_ne_zero.2 (h.R_ne (by omega) (Or.inr (by omega))))
    | succ i ih =>
      intro hi
      obtain ⟨z1, z2⟩ := ih (by omega)
      rw [sixRow_succ]
      exact h.forward hn hR hi (eR _ _ (by omega)) (eL _ _ hi) z1 z2
  -- the right end of the second chain
  have top : L (sixRow n) n = 0 ∧ R (sixRow n) n = 0 := by
    rcases Nat.even_or_odd n with he | ho
    · have : sixRow n = true := by simp [sixRow, Nat.even_iff.1 he]
      rw [this]; exact htop he
    · have : sixRow n = false := by simp [sixRow, Nat.odd_iff.1 ho]
      rw [this]
      refine ⟨?_, hR⟩
      have e := eR true n le_rfl
      rw [sixEqR, h.link_end, star_zero, zero_mul, sub_zero] at e
      have q := (mul_eq_zero.1 e).resolve_left (mul_ne_zero hx (h.R_ne le_rfl (Or.inl rfl)))
      rw [sixQ, Bool.not_true, hR, mul_zero, add_zero] at q
      exact (mul_eq_zero.1 q).resolve_left (star_ne_zero.2 (h.L_ne le_rfl (Or.inr hn)))
  have c2 : ∀ k i, i + k = n → L (sixRow i) i = 0 ∧ R (sixRow i) i = 0 := by
    intro k
    induction k with
    | zero => rintro i rfl; exact top
    | succ k ih =>
      intro i hi
      obtain ⟨z1, z2⟩ := ih (i + 1) (by omega)
      have := h.backward hn hL (ρ := sixRow (i + 1)) (by omega) (eR _ _ (by omega)) (eL _ _ (by omega)) z1 z2
      rwa [sixRow_succ, Bool.not_not] at this
  intro ρ i hi
  by_cases hρ : ρ = sixRow i
  · rw [hρ]; exact c2 (n - i) i (by omega)
  · have : ρ = !sixRow i := by revert hρ; cases ρ <;> cases sixRow i <;> simp
    rw [this]; exact c1 i hi

end SixData

/-! ### The solution of the second chain -/

/-- The recursion from the right end, for any coefficients. -/
lemma chain_exists (n : ℕ) (vL vR p s t r : ℕ → ℂ) (hv : ∀ j < n, vL j ≠ 0) (hs : ∀ j < n, s j ≠ 0)
    (hr : ∀ j < n, r j ≠ 0) (l₀ r₀ : ℂ) :
    ∃ L R : ℕ → ℂ, L n = l₀ ∧ R n = r₀ ∧
      (∀ j < n, p j * (vL (j + 1) * L (j + 1) + vR (j + 1) * R (j + 1)) = r j * R j) ∧
      (∀ j < n, s j * (vL j * L j + vR j * R j) = t j * L (j + 1)) := by
  induction n generalizing l₀ r₀ with
  | zero => exact ⟨fun _ => l₀, fun _ => r₀, rfl, rfl, by simp, by simp⟩
  | succ n ih =>
    set R1 := p n * (vL (n + 1) * l₀ + vR (n + 1) * r₀) / r n with hR1
    set L1 := (t n * l₀ / s n - vR n * R1) / vL n with hL1
    obtain ⟨L, R, h1, h2, h3, h4⟩ := ih (fun j hj => hv j (by omega)) (fun j hj => hs j (by omega))
      (fun j hj => hr j (by omega)) L1 R1
    refine ⟨fun j => if j = n + 1 then l₀ else L j, fun j => if j = n + 1 then r₀ else R j, by simp,
      by simp, fun j hj => ?_, fun j hj => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · have a1 : j ≠ n + 1 := by omega
        have a2 : j + 1 ≠ n + 1 := by omega
        simp only [a1, a2, ite_false]
        exact h3 j hj'
      · have a1 : j ≠ j + 1 := by omega
        simp only [a1, ite_false, ite_true]
        rw [h2, hR1, mul_div_cancel₀ _ (hr j (by omega))]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
      · have a1 : j ≠ n + 1 := by omega
        have a2 : j + 1 ≠ n + 1 := by omega
        simp only [a1, a2, ite_false]
        exact h4 j hj'
      · have a1 : j ≠ j + 1 := by omega
        simp only [a1, ite_false, ite_true]
        rw [h1, h2, hL1, mul_div_cancel₀ _ (hv j (by omega)), sub_add_cancel, mul_div_cancel₀ _ (hs j (by omega))]

/-- The solution of the second chain: all equations hold, except the one at `(c₊, n, R)` for odd `n`. -/
theorem SixData.solution (h : SixData n uL uR η) (hn : 1 ≤ n) (l₀ r₀ : ℂ) (h0 : Odd n → r₀ = 0) :
    ∃ L R : Bool → ℕ → ℂ, L (sixRow n) n = l₀ ∧ R (sixRow n) n = r₀ ∧ L false 0 = 0 ∧ R false n = 0 ∧
      (∀ ρ, ∀ i ≤ n, sixEqL n uL uR η L R ρ i = 0) ∧
      (∀ ρ, ∀ i ≤ n, ¬ (i = n ∧ ρ = true ∧ Odd n) → sixEqR n uL uR η L R ρ i = 0) ∧
      (Odd n → sixEqR n uL uR η L R true n = sixX n * uR true n * (star (uL false n) * l₀)) := by
  have hx : (sixX n : ℂ) ≠ 0 := by exact_mod_cast (sixX_pos hn).ne'
  obtain ⟨L, R, h1, h2, h3, h4⟩ := chain_exists n (fun j => star (uL (sixRow j) j))
    (fun j => star (uR (sixRow j) j)) (fun j => sixX n * uL (sixRow j) (j + 1))
    (fun j => sixX n * uR (!sixRow j) j) (fun j => star (η (!sixRow j) (j + 1))) (fun j => η (sixRow j) (j + 1))
    (fun j hj => star_ne_zero.2 (h.L_ne (by omega) (by
      rcases Nat.eq_zero_or_pos j with rfl | h' <;> [left; right] <;> [rfl; omega])))
    (fun j hj => mul_ne_zero hx (h.R_ne (by omega) (Or.inr hj)))
    (fun j hj => h.link_ne _ (by omega) hj) l₀ r₀
  let L' : Bool → ℕ → ℂ := fun ρ i => if ρ = sixRow i then L i else 0
  let R' : Bool → ℕ → ℂ := fun ρ i => if ρ = sixRow i then R i else 0
  have hne : ∀ b : Bool, (!b) ≠ b := by decide
  have Lon : ∀ i, L' (sixRow i) i = L i := fun i => by simp [L']
  have Ron : ∀ i, R' (sixRow i) i = R i := fun i => by simp [R']
  have Loff : ∀ i, L' (!sixRow i) i = 0 := fun i => by simp [L', hne]
  have Roff : ∀ i, R' (!sixRow i) i = 0 := fun i => by simp [R', hne]
  have Qon : ∀ i, sixQ uL uR L' R' (sixRow i) i = star (uL (sixRow i) i) * L i + star (uR (sixRow i) i) * R i :=
    fun i => by rw [sixQ, Lon, Ron]
  have Qoff : ∀ i, sixQ uL uR L' R' (!sixRow i) i = 0 := fun i => by rw [sixQ, Loff, Roff]; simp
  have hrow : ∀ (ρ : Bool) (i : ℕ), ρ = sixRow i ∨ ρ = !sixRow i := by
    intro ρ i; cases ρ <;> cases sixRow i <;> simp
  have hodd : ∀ m, Odd m → sixRow m = false := fun m hm => by simp [sixRow, Nat.odd_iff.1 hm]
  have hev : ∀ m, ¬ Odd m → sixRow m = true := fun m hm => by
    simp [sixRow, Nat.even_iff.1 (Nat.not_odd_iff_even.1 hm)]
  refine ⟨L', R', by rw [Lon, h1], by rw [Ron, h2], Loff 0, ?_, fun ρ i hi => ?_, fun ρ i hi hex => ?_, fun ho => ?_⟩
  · by_cases ho : Odd n
    · rw [← hodd n ho, Ron, h2, h0 ho]
    · have := Roff n
      rwa [hev n ho] at this
  · rcases hrow ρ i with rfl | rfl
    · rw [sixEqL, Qoff, mul_zero, zero_sub, neg_eq_zero]
      rcases i with _ | i
      · rw [h.link_zero, zero_mul]
      · rw [Nat.add_sub_cancel, sixRow_succ, Roff, mul_zero]
    · rw [sixEqL, Bool.not_not, Qon]
      rcases i with _ | i
      · rw [h.link_zero, zero_mul, sub_zero]
        change _ * uL false 0 * _ = 0
        rw [h.L_zero]; simp
      · have := h3 i (by omega)
        rw [Nat.add_sub_cancel, sixRow_succ, Bool.not_not, Ron, sub_eq_zero, ← this, sixRow_succ]
  · rcases hrow ρ i with rfl | rfl
    · rw [sixEqR, Qoff, mul_zero, zero_sub, neg_eq_zero]
      have := Loff (i + 1)
      rw [sixRow_succ, Bool.not_not] at this
      rw [this, mul_zero]
    · rw [sixEqR, Bool.not_not, Qon]
      rcases Nat.lt_or_eq_of_le hi with hi' | rfl
      · have := h4 i hi'
        have e := Lon (i + 1)
        rw [sixRow_succ] at e
        rw [e, sub_eq_zero, ← this]
      · rw [h.link_end, star_zero, zero_mul, sub_zero]
        have ho : ¬ Odd i := fun ho => hex ⟨rfl, by rw [hodd i ho]; rfl, ho⟩
        rw [hev i ho, Bool.not_true, h.R_zero]; simp
  · have e := Qon n
    rw [hodd n ho, h1, h2, h0 ho, mul_zero, add_zero] at e
    rw [sixEqR, Bool.not_true, e, h.link_end, star_zero, zero_mul, sub_zero]

end VolumeGap

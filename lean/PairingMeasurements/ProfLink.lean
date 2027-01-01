/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: the operator `((J₁ + J₅)² - c) / b` in the rows of the grid near the low end, for the common spin one: the limits of
the links (`link_mid`, `link_up`), of the diagonal (`diag_lim`), and of a state in one row (`row_dn`, `row_mid`, `row_up`).
-/
import PairingMeasurements.ProfSite
import PairingMeasurements.StateColX

namespace PairingMeasurements.Prof

open Matrix VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave Filter Topology Finset PairingMeasurements.StateSite

variable {i : ℕ}

lemma cast_top : Tendsto (fun b : ℕ => (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

lemma inv_top (c : ℝ) : Tendsto (fun b : ℕ => c / (b : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop cast_top

/-- The factor of the second pair. -/
lemma pair_lim (L : ℝ) : Tendsto (fun b : ℕ => √(pairLinkSq b b L) / (b : ℝ)) atTop (𝓝 (√(L ^ 2 / (4 * L ^ 2 - 1)))) := by
  have h1 : Tendsto (fun b : ℕ => ((1 + 1 / (b : ℝ)) ^ 2 - (L / b) ^ 2) * L ^ 2 / (4 * L ^ 2 - 1)) atTop (𝓝 (((1 + 0) ^ 2 - 0 ^ 2) * L ^ 2 / (4 * L ^ 2 - 1))) :=
    ((((tendsto_const_nhds.add (inv_top 1)).pow 2).sub ((inv_top L).pow 2)).mul_const _).div_const _
  have h2 := h1.sqrt
  rw [show ((1 + 0 : ℝ) ^ 2 - 0 ^ 2) * L ^ 2 / (4 * L ^ 2 - 1) = L ^ 2 / (4 * L ^ 2 - 1) by ring] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with b hb
  have hb : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← Real.sqrt_sq hb.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hb.le]
  congr 1
  unfold pairLinkSq
  field_simp
  ring

lemma grid_part (b : ℕ) (l k : ℤ) : gridD 2 b b (pt l k) / (2 * k) / b = √(pairLinkSq b b k) / b * (√(gridF 1 (l - k + 1 / 2) * gridG 1 (l + k)) / (2 * k)) := by
  unfold gridD pt
  push_cast
  rw [show (2 * k : ℝ) / 2 = k by ring, show ((2 * l : ℝ) - 2 * k) / 2 + 1 / 2 = l - k + 1 / 2 by ring, show ((2 * l : ℝ) + 2 * k) / 2 = l + k by ring, show (2 : ℝ) / 2 = 1 by norm_num]
  ring

/-- The link between `(l, l - 1)` and `(l, l)`, for `l = n + 1`. -/
lemma link_mid (n : ℕ) : Tendsto (fun b : ℕ => gridD 2 b b (pt (n + 1) (n + 1)) / (2 * ((n : ℝ) + 1)) / b) atTop (𝓝 (√((n + 2) / (2 * n + 3)))) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h := (pair_lim ((n : ℝ) + 1)).mul_const (√(gridF 1 ((n + 1 : ℝ) - (n + 1) + 1 / 2) * gridG 1 ((n + 1 : ℝ) + (n + 1))) / (2 * (n + 1)))
  have e : √(((n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + 1) ^ 2 - 1)) * (√(gridF 1 ((n + 1 : ℝ) - (n + 1) + 1 / 2) * gridG 1 ((n + 1 : ℝ) + (n + 1))) / (2 * (n + 1))) = √((n + 2) / (2 * n + 3)) := by
    have h4 : (4 * ((n : ℝ) + 1) ^ 2 - 1) = (2 * n + 1) * (2 * n + 3) := by ring
    have h5 : ∀ A : ℝ, √A / (2 * (n + 1)) = √(A / (2 * (n + 1)) ^ 2) := fun A => by rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [h5, ← Real.sqrt_mul (by rw [h4]; positivity), h4]
    congr 1
    unfold gridF gridG
    field_simp
    ring
  rw [e] at h
  refine h.congr fun b => ?_
  have := grid_part b (n + 1) (n + 1)
  push_cast at this
  exact this.symm

/-- The link between `(l, l)` and `(l, l + 1)`. -/
lemma link_up (n : ℕ) : Tendsto (fun b : ℕ => gridD 2 b b (pt n (n + 1)) / (2 * ((n : ℝ) + 1)) / b) atTop (𝓝 (√(n / (2 * n + 1)))) := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h := (pair_lim ((n : ℝ) + 1)).mul_const (√(gridF 1 ((n : ℝ) - (n + 1) + 1 / 2) * gridG 1 ((n : ℝ) + (n + 1))) / (2 * (n + 1)))
  have e : √(((n : ℝ) + 1) ^ 2 / (4 * ((n : ℝ) + 1) ^ 2 - 1)) * (√(gridF 1 ((n : ℝ) - (n + 1) + 1 / 2) * gridG 1 ((n : ℝ) + (n + 1))) / (2 * (n + 1))) = √(n / (2 * n + 1)) := by
    have h4 : (4 * ((n : ℝ) + 1) ^ 2 - 1) = (2 * n + 1) * (2 * n + 3) := by ring
    have h5 : ∀ A : ℝ, √A / (2 * (n + 1)) = √(A / (2 * (n + 1)) ^ 2) := fun A => by rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [h5, ← Real.sqrt_mul (by rw [h4]; positivity), h4]
    congr 1
    unfold gridF gridG
    field_simp
    ring
  rw [e] at h
  refine h.congr fun b => ?_
  have := grid_part b n (n + 1)
  push_cast at this
  exact this.symm

/-- The diagonal is `c + O(1)`. -/
lemma diag_lim (l k : ℤ) : Tendsto (fun b : ℕ => (xm (spins 2 0 b) (pt l k) (pt l k) - casR b) / b) atTop (𝓝 0) := by
  refine (inv_top (2 - (k : ℝ) * (k + 1) - (2 - l * (l + 1) - k * (k + 1)) / 2)).congr fun b => ?_
  have e0 : spins 2 0 b 0 = 2 := rfl
  have e3 : spins 2 0 b 3 = b := rfl
  have e4 : spins 2 0 b 4 = b := rfl
  unfold xm pt
  rw [ite_eq_left rfl, e0, e3, e4]
  have : casR 2 = 2 := by unfold casR; norm_num
  rw [this]
  push_cast
  congr 1; ring

lemma fld_off {x : St i} {s : ℤ × ℤ} (h : s ∉ Gs (spins 2 0 x.1)) : fld x s = 0 := by unfold fld; exact dite_eq_right h

lemma grid_iff {b : ℕ} {l k : ℤ} : pt l k ∈ Gs (spins 2 0 b) ↔ (|l - k| ≤ 1 ∧ 1 ≤ l + k) ∧ l ≤ b ∧ k ≤ b := by
  have e0 : spins 2 0 b 0 = 2 := rfl
  have e1 : spins 2 0 b 1 = b := rfl
  have e2 : spins 2 0 b 2 = b := rfl
  have e3 : spins 2 0 b 3 = b := rfl
  have e4 : spins 2 0 b 4 = b := rfl
  unfold Gs pt
  rw [mem_gridSite, e0, e1, e2, e3, e4, abs_le]
  dsimp only
  omega

variable {ζ : St i → ℂ} (hζ : ∀ l : ℕ,
    Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt l (l + 1)))) (Fl i) (𝓝 ((1 / √((l : ℝ) + 1) : ℝ) : ℂ)) ∧
    Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt (l + 1) l))) (Fl i) (𝓝 ((1 / √((l : ℝ) + 1) : ℝ) : ℂ)) ∧
    Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt (l + 1) (l + 1)))) (Fl i) (𝓝 0))

/-- The limits at `(l, l - 1)` and `(l, l + 1)`. -/
noncomputable def lo (l : ℕ) : ℝ := if l = 0 then 0 else 1 / √l

@[inherit_doc lo]
noncomputable def hi (l : ℕ) : ℝ := 1 / √((l : ℝ) + 1)

include hζ in
lemma row_dn (l : ℕ) : Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt l (l - 1)))) (Fl i) (𝓝 (lo l : ℂ)) := by
  rcases l with - | n
  · unfold lo
    rw [ite_eq_left rfl, Complex.ofReal_zero]
    refine tendsto_const_nhds.congr fun x => ?_
    rw [fld_off (by rw [grid_iff]; rintro ⟨⟨h1, h2⟩, -⟩; push_cast at h2), mul_zero, mul_zero]
  · unfold lo
    rw [ite_eq_right n.succ_ne_zero]
    have h := (hζ n).2.1
    push_cast at h ⊢
    simpa using h

include hζ in
lemma row_mid (l : ℕ) : Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt l l))) (Fl i) (𝓝 0) := by
  rcases l with - | n
  · refine tendsto_const_nhds.congr fun x => ?_
    rw [fld_off (by rw [grid_iff]; rintro ⟨⟨h1, h2⟩, -⟩; push_cast at h2), mul_zero, mul_zero]
  · have h := (hζ n).2.2
    push_cast at h ⊢
    exact h

include hζ in
lemma row_up (l : ℕ) : Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt l (l + 1)))) (Fl i) (𝓝 (hi l : ℂ)) := (hζ l).1

end PairingMeasurements.Prof

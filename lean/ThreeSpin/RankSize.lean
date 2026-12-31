/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Lemma 2.1 (matrix part) and equation (4):
the grid matrix of the limit is `D Z D`, and the size of a site.

Interface:
* `raySq p = D² = 2 γ((ℓ + g)/2) γ((ℓ - g)/2)` at `p = (2ℓ, 2g)`;
* `rayLinkX b c`, `rayLinkY a M`: the links `x_ℓ`, `y_g` of (1);
* `rayMatrix_eq_DZD`: the matrix of `2 U_z` is `D Z D`;
* `raySq_target_*`, `raySq_source_*`: the table (4).
-/
import ThreeSpin.Defs
import UniformGap.DiagonalSites

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap

/-- `D²` at the site `(2ℓ, 2g)`. -/
noncomputable def raySq (p : ℤ × ℤ) : ℝ :=
  2 * gam (((p.1 : ℝ) + p.2) / 4) * gam (((p.1 : ℝ) - p.2) / 4)

/-- The link `x_ℓ` at its upper end. -/
noncomputable def rayLinkX (b c : ℕ) (p : ℤ × ℤ) : ℝ := √(pairLinkSq b c ((p.1 : ℝ) / 2))

/-- The link `y_g` at its upper end. -/
noncomputable def rayLinkY (a : ℕ) (M : ℤ) (p : ℤ × ℤ) : ℝ :=
  √(((a : ℝ) / 2 + 1 - (M : ℝ) / 2 - (p.2 : ℝ) / 2) * ((a : ℝ) / 2 + (M : ℝ) / 2 + (p.2 : ℝ) / 2))

lemma mem_raySite {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} : p ∈ raySite b c a M ↔
    ((b : ℤ) - c ≤ p.1 ∧ (c : ℤ) - b ≤ p.1 ∧ p.1 ≤ b + c ∧ (p.1 - b - c) % 2 = 0 ∧ p.1 % 2 = 0) ∧
    (-(a : ℤ) - M ≤ p.2 ∧ p.2 ≤ a - M ∧ (p.2 - a - M) % 2 = 0 ∧ p.2 % 2 = 0) ∧
      p.2 ≤ p.1 ∧ -p.2 ≤ p.1 := by
  simp only [raySite, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨_, _⟩, _, _⟩, _, _, _, _, _, _, _, _⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> assumption
  · rintro ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _⟩, _, _⟩
    refine ⟨⟨⟨by omega, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption

/-- The coordinates `f = ℓ + g`, `e = ℓ - g` of a site. -/
lemma ray_coords {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} (hp : p ∈ raySite b c a M) :
    ∃ f e : ℕ, p.1 = f + e ∧ p.2 = f - e := by
  have h := mem_raySite.1 hp
  exact ⟨((p.1 + p.2) / 2).toNat, ((p.1 - p.2) / 2).toNat, by omega, by omega⟩

lemma raySq_of_coords {p : ℤ × ℤ} {f e : ℕ} (h1 : p.1 = f + e) (h2 : p.2 = f - e) :
    raySq p = 2 * gam ((f : ℝ) / 2) * gam ((e : ℝ) / 2) := by
  unfold raySq
  rw [h1, h2, show (((f + e : ℤ) : ℝ) + ((f - e : ℤ) : ℝ)) / 4 = (f : ℝ) / 2 by push_cast; ring,
    show (((f + e : ℤ) : ℝ) - ((f - e : ℤ) : ℝ)) / 4 = (e : ℝ) / 2 by push_cast; ring]

lemma raySq_pos {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} (hp : p ∈ raySite b c a M) : 0 < raySq p := by
  obtain ⟨f, e, h1, h2⟩ := ray_coords hp
  rw [raySq_of_coords h1 h2]
  have := gam_half_nat_pos f
  have := gam_half_nat_pos e
  positivity

lemma rayX_eq_DZD {b c a : ℕ} {M : ℤ} {p q : ℤ × ℤ} (hp : p ∈ raySite b c a M)
    (hq : q ∈ raySite b c a M) (h1 : p.1 = q.1 + 2) (h2 : p.2 = q.2) :
    rayX b c p = √(raySq p) * rayLinkX b c p * √(raySq q) := by
  obtain ⟨f, e, e1, e2⟩ := ray_coords hq
  obtain ⟨f', e', f1, f2⟩ := ray_coords hp
  obtain rfl : f' = f + 1 := by omega
  obtain rfl : e' = e + 1 := by omega
  have key : ((p.1 : ℝ) / 2) ^ 2 - ((p.2 : ℝ) / 2) ^ 2 = raySq p * raySq q := by
    rw [raySq_of_coords f1 f2, raySq_of_coords e1 e2, f1, f2]
    have h3 := gam_nat_mul f
    have h4 := gam_nat_mul e
    calc _ = 4 * (((f : ℝ) + 1) / 2) * ((e + 1) / 2) := by push_cast; ring
      _ = _ := by rw [← h3, ← h4]; ring
  unfold rayX rayLinkX
  rw [key, Real.sqrt_mul (raySq_pos hp).le]
  ring

lemma rayY_eq_DZD {b c a : ℕ} {M : ℤ} {p q : ℤ × ℤ} (hp : p ∈ raySite b c a M)
    (hq : q ∈ raySite b c a M) (h1 : p.1 = q.1) (h2 : p.2 = q.2 + 2) :
    rayY a M p = √(raySq p) * rayLinkY a M p * √(raySq q) := by
  obtain ⟨f, e, e1, e2⟩ := ray_coords hq
  obtain ⟨f', e', f1, f2⟩ := ray_coords hp
  obtain rfl : f' = f + 1 := by omega
  obtain rfl : e = e' + 1 := by omega
  have key : (((p.1 : ℝ) + p.2) / 2) * (((p.1 : ℝ) - p.2) / 2 + 1) = raySq p * raySq q := by
    rw [raySq_of_coords f1 f2, raySq_of_coords e1 e2, f1, f2]
    have h3 := gam_nat_mul f
    have h4 := gam_nat_mul e'
    calc _ = 4 * (((f : ℝ) + 1) / 2) * ((e' + 1) / 2) := by push_cast; ring
      _ = _ := by rw [← h3, ← h4]; ring
  unfold rayY rayLinkY
  rw [key, Real.sqrt_mul (raySq_pos hp).le]
  ring

/-- **Lemma 2.1, matrix part**: the matrix of `2 U_z` on the grid is `D Z D`. -/
theorem rayMatrix_eq_DZD (b c a : ℕ) (M : ℤ) (p q : raySite b c a M) :
    rayMatrix b c a M p q =
      √(raySq p) * linkKernel (rayLinkX b c) (rayLinkY a M) p q * √(raySq q) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  unfold rayMatrix linkKernel
  dsimp only
  split_ifs with h1 h2 h3 h4
  · rw [rayX_eq_DZD hq hp h1.1 h1.2]; ring
  · rw [rayX_eq_DZD hp hq h2.1 h2.2]
  · rw [rayY_eq_DZD hq hp h3.1 h3.2]; ring
  · rw [rayY_eq_DZD hp hq h4.1 h4.2]
  · ring

theorem rayMatrix_isHermitian (b c a : ℕ) (M : ℤ) : (rayMatrix b c a M).IsHermitian :=
  Matrix.IsHermitian.ext fun p q => by
    simp only [rayMatrix, star_trivial]
    exact linkKernel_symm _ _

/-! ### The table (4) -/

lemma gam_half_mono : Monotone fun n : ℕ => gam ((n : ℝ) / 2) := monotone_nat_of_le_succ gam_nat_le

lemma gam_one_eq : gam 1 = 2 * gam 0 := by
  have := gam_add_one (le_refl (0 : ℝ))
  rw [zero_add] at this; linarith

lemma gam_three_half_eq : gam (3 / 2) = 3 / 2 * gam (1 / 2) := by
  have := gam_add_one (t := 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at this; linarith

/-- The parities of `ℓ + g`, `ℓ - g` at a target: `ℓ + g = 2r`, `ℓ - g = 2s`. -/
lemma target_coords {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} (hp : p ∈ rayTarget b c a M) :
    ∃ r s : ℕ, p.1 = (2 * r : ℕ) + (2 * s : ℕ) ∧ p.2 = (2 * r : ℕ) - (2 * s : ℕ) := by
  obtain ⟨h, h'⟩ := mem_filter.1 hp
  have h := mem_raySite.1 h
  exact ⟨((p.1 + p.2) / 4).toNat, ((p.1 - p.2) / 4).toNat, by omega, by omega⟩

/-- The parities of `ℓ + g`, `ℓ - g` at a source. -/
lemma source_coords {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} (hp : p ∈ raySource b c a M) :
    ∃ r s : ℕ, p.1 = (2 * r + 1 : ℕ) + (2 * s + 1 : ℕ) ∧
      p.2 = (2 * r + 1 : ℕ) - (2 * s + 1 : ℕ) := by
  obtain ⟨h, h'⟩ := mem_filter.1 hp
  have h := mem_raySite.1 h
  exact ⟨((p.1 + p.2) / 4).toNat, ((p.1 - p.2) / 4).toNat, by omega, by omega⟩

/-- `D_P² = 2/π` in the row `ℓ = 0`. -/
theorem raySq_target_zero {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} (hp : p ∈ rayTarget b c a M)
    (h : p.1 = 0) : raySq p = 2 / Real.pi := by
  obtain ⟨r, s, h1, h2⟩ := target_coords hp
  obtain rfl : r = 0 := by omega
  obtain rfl : s = 0 := by omega
  rw [raySq_of_coords h1 h2]
  have := gam_zero_sq
  norm_num
  linear_combination 2 * this

/-- `D_P² = 4/π` in the row `ℓ = 1`. -/
theorem raySq_target_one {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} (hp : p ∈ rayTarget b c a M)
    (h : p.1 = 2) : raySq p = 4 / Real.pi := by
  obtain ⟨r, s, h1, h2⟩ := target_coords hp
  have h0 := gam_zero_sq
  have h3 := gam_one_eq
  rw [raySq_of_coords h1 h2]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) := by omega
  all_goals norm_num; rw [h3]; linear_combination 4 * h0

/-- `D_P² ≥ 4/π` in the rows `ℓ ≥ 1`. -/
theorem raySq_target_ge {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} (hp : p ∈ rayTarget b c a M)
    (h : 0 < p.1) : 4 / Real.pi ≤ raySq p := by
  obtain ⟨r, s, h1, h2⟩ := target_coords hp
  have h0 := gam_zero_sq
  have h3 := gam_one_eq
  have h4 : 0 < gam 0 := gam_pos le_rfl
  rw [raySq_of_coords h1 h2]
  have key : ∀ r s : ℕ, 1 ≤ r →
      4 / Real.pi ≤ 2 * gam (((2 * r : ℕ) : ℝ) / 2) * gam (((2 * s : ℕ) : ℝ) / 2) := fun r s hr => by
    have e1 := gam_half_mono (show 2 ≤ 2 * r by omega)
    have e2 := gam_half_mono (show 0 ≤ 2 * s by omega)
    have e3 := gam_half_nat_pos (2 * r)
    simp only [Nat.cast_ofNat, Nat.cast_zero, zero_div] at e1 e2
    rw [show (2 : ℝ) / 2 = 1 by norm_num, h3] at e1
    calc 4 / Real.pi = 2 * (2 * gam 0) * gam 0 := by linear_combination -4 * h0
      _ ≤ _ := by gcongr
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have := key s r (by omega)
    linarith
  · exact key r s hr

/-- `D_S² = π/2` in the row `ℓ = 1`. -/
theorem raySq_source_one {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} (hp : p ∈ raySource b c a M)
    (h : p.1 = 2) : raySq p = Real.pi / 2 := by
  obtain ⟨r, s, h1, h2⟩ := source_coords hp
  obtain rfl : r = 0 := by omega
  obtain rfl : s = 0 := by omega
  rw [raySq_of_coords h1 h2]
  have := gam_half_sq
  norm_num at this ⊢
  linear_combination 2 * this

/-- `D_S² ≥ 3π/4` in the rows `ℓ ≥ 2`. -/
theorem raySq_source_ge {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} (hp : p ∈ raySource b c a M)
    (h : 2 < p.1) : 3 * Real.pi / 4 ≤ raySq p := by
  obtain ⟨r, s, h1, h2⟩ := source_coords hp
  have h0 := gam_half_sq
  have h3 := gam_three_half_eq
  have h4 : 0 < gam (1 / 2) := gam_pos (by norm_num)
  rw [raySq_of_coords h1 h2]
  have key : ∀ r s : ℕ, 1 ≤ r → 3 * Real.pi / 4 ≤
      2 * gam (((2 * r + 1 : ℕ) : ℝ) / 2) * gam (((2 * s + 1 : ℕ) : ℝ) / 2) := fun r s hr => by
    have e1 := gam_half_mono (show 3 ≤ 2 * r + 1 by omega)
    have e2 := gam_half_mono (show 1 ≤ 2 * s + 1 by omega)
    have e3 := gam_half_nat_pos (2 * r + 1)
    simp only [Nat.cast_ofNat, Nat.cast_one] at e1 e2
    rw [h3] at e1
    calc 3 * Real.pi / 4 = 2 * (3 / 2 * gam (1 / 2)) * gam (1 / 2) := by linear_combination -3 * h0
      _ ≤ _ := by gcongr
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have := key s r (by omega)
    linarith
  · exact key r s hr

/-- `D_S² ≥ π/2` at every source; no source lies in the row `ℓ = 0`. -/
theorem raySq_source_ge' {b c a : ℕ} {M : ℤ} {p : ℤ × ℤ} (hp : p ∈ raySource b c a M) :
    2 ≤ p.1 ∧ Real.pi / 2 ≤ raySq p := by
  obtain ⟨r, s, h1, h2⟩ := source_coords hp
  refine ⟨by omega, ?_⟩
  by_cases h : p.1 = 2
  · exact (raySq_source_one hp h).ge
  · have := raySq_source_ge hp (by omega)
    linarith [Real.pi_pos]

end ThreeSpin

/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the normalized end coefficients of the exact solutions as first-order
expansions `1 + ρ A + O(ρ² L^N)` along a filter.
-/
import HearingSpins.ExpSize
import HearingSpins.ExpEps

namespace HearingSpins.ExpOne

open Complex Filter Topology Set PhaseRule PhaseRule.Connection ExpForm ExpLeft ExpRight ExpSize

variable {ι : Type*} {l : Filter ι} {ρ L : ι → ℝ}

theorem choose_ev {α : Type*} [Nonempty α] {P : ι → α → Prop} (h : ∀ᶠ i in l, ∃ a, P i a) : ∃ a : ι → α, ∀ᶠ i in l, P i (a i) := by
  classical
  refine ⟨fun i => if h : ∃ a, P i a then h.choose else Classical.arbitrary α, h.mono fun i hi => ?_⟩
  simp only [hi, dite_true]
  exact hi.choose_spec

theorem of_side (h : Scale l ρ L) {β M b₀ A A' : ι → ℂ} {X : ι → ℝ} (hX : Sm l ρ L 2 X) (h0 : ∀ᶠ i in l, b₀ i ≠ 0) (hb : Sm l ρ L 0 fun i => (b₀ i)⁻¹)
    (hA : Sm l ρ L 0 A) (hA' : Sm l ρ L 0 A')
    (hs : ∀ᶠ i in l, ∃ a : ℂ, ‖a * β i - b₀ i * (1 + ρ i * A i)‖ ≤ X i ∧ ‖a * M i - (1 + ρ i * A' i)‖ ≤ X i) :
    (∀ᶠ i in l, M i ≠ 0) ∧ One l ρ L (fun i => β i / M i / b₀ i) fun i => A i - A' i := by
  obtain ⟨a, ha⟩ := choose_ev hs
  have hone : ∀ {A : ι → ℂ}, Sm l ρ L 0 A → One l ρ L (fun i => 1 + ρ i * A i) A := fun hA => ⟨hA, (Sm.zero 2).congr (Eventually.of_forall fun i => sub_self _)⟩
  have h1 : Sm l ρ L 2 fun i => a i * (β i / b₀ i) - (1 + ρ i * A i) := by
    refine (Sm.mul h ((hX.of_le (x := fun i => a i * β i - b₀ i * (1 + ρ i * A i)) ?_)) hb).congr ?_
    · filter_upwards [ha] with i hi using hi.1.trans (le_abs_self _)
    · filter_upwards [h0] with i hi
      field_simp
  have h2 : Sm l ρ L 2 fun i => a i * M i - (1 + ρ i * A' i) := hX.of_le (by filter_upwards [ha] with i hi using hi.2.trans (le_abs_self _))
  obtain ⟨h3, h4⟩ := One.of_quot h h1 h2 (hone hA) (hone hA')
  exact ⟨h3, by simpa only [div_right_comm] using h4⟩

theorem errX_sm (h : Scale l ρ L) {δ b e : ι → ℂ} (hδ : Sm l ρ L 2 δ) (hb : Sm l ρ L 0 b) (he : Sm l ρ L 0 e) : Sm l ρ L 2 fun i => errX (ρ i) (δ i) (b i) (e i) := by
  have hr2 : Sm l ρ L 2 fun i => ρ i ^ 2 := ((Sm.rho h).mul h (Sm.rho h)).congr (Eventually.of_forall fun i => pow_two _)
  have h1 : Sm l ρ L 0 fun _ => (1 : ℝ) := Sm.const h 1
  have h2 := (hr2.add h hδ.norm).mul h (h1.add h ((((Sm.rho h).mono h (Nat.zero_le 1)).mul h hb.norm)))
  have h3 := (hr2.mul h (h1.add h he.norm)).mul h hb.norm
  exact h2.add h h3

/-- The size of the parameter `σ = ±κ` along the filter. -/
structure Good (l : Filter ι) (ρ L : ι → ℝ) (Z : ℝ) (σ : ι → ℂ) : Prop where
  im : ∀ᶠ i in l, (σ i).im ≠ 0
  le : ∀ᶠ i in l, ‖σ i‖ ≤ Z
  sq : ∀ᶠ i in l, ‖σ i ^ 2 / 4‖ ≤ Z ^ 2
  ne : ∀ᶠ i in l, σ i ^ 2 - 1 ≠ 0
  sm : Sm l ρ L 0 σ
  inv : Sm l ρ L 0 fun i => (σ i ^ 2 - 1)⁻¹
  sub : Sm l ρ L 0 fun i => (1 - σ i)⁻¹
  add : Sm l ρ L 0 fun i => (1 + σ i)⁻¹
  mu : Sm l ρ L 0 fun i => ‖mu (σ i) - mu (-σ i)‖⁻¹

variable {Z : ℝ} {σ E : ι → ℂ}

theorem Good.neg (hσ : Good l ρ L Z σ) : Good l ρ L Z fun i => -σ i where
  im := hσ.im.mono fun i hi => by simpa using hi
  le := hσ.le.mono fun i hi => by rwa [norm_neg]
  sq := hσ.sq.mono fun i hi => by rwa [neg_sq]
  ne := hσ.ne.mono fun i hi => by rwa [neg_sq]
  sm := hσ.sm.neg
  inv := by simpa only [neg_sq] using hσ.inv
  sub := by simpa only [sub_neg_eq_add] using hσ.add
  add := by simpa only [← sub_eq_add_neg] using hσ.sub
  mu := by simpa only [neg_neg, norm_sub_rev] using hσ.mu

theorem Good.bl (h : Scale l ρ L) (hσ : Good l ρ L Z σ) (lam : ℝ) : Sm l ρ L 0 fun i => bl lam (σ i) :=
  ((Sm.const h (lam / 2 / 2 : ℂ)).mul h hσ.inv).congr (Eventually.of_forall fun i => by unfold ExpForm.bl; rw [← div_div]; rfl)

theorem Good.e1 (h : Scale l ρ L) (hσ : Good l ρ L Z σ) (m n lam : ℝ) : Sm l ρ L 0 fun i => e1 m n lam (σ i) :=
  ((Sm.const h (lam / 2 * (m ^ 2 - n ^ 2) / 4 : ℂ)).mul h hσ.inv).congr (Eventually.of_forall fun i => by unfold ExpForm.e1; rw [← div_div]; rfl)

theorem Good.br (h : Scale l ρ L) (hσ : Good l ρ L Z σ) (m n : ℝ) : Sm l ρ L 0 fun i => br m n (σ i) :=
  ((Sm.const h (-2 * (m ^ 2 - n ^ 2) : ℂ)).mul h hσ.inv).congr (Eventually.of_forall fun _ => rfl)

/-- The first-order term of the normalized singular coefficient. -/
noncomputable def AL (m : ℕ) (n lam : ℝ) (σ : ℂ) : ℂ := -(bl lam σ * m) - bl lam σ * (σ - 3) / 4 * ((m ^ 2 - n ^ 2) / (1 - σ))

/-- The first-order term of the normalized growing coefficient. -/
noncomputable def AR (m n lam : ℝ) (σ : ℂ) : ℂ := br m n σ / 8 - br m n σ * (σ + 3) / 2 * (lam / 16 / (1 + σ))

theorem left_one (h : Scale l ρ L) (m : ℕ) (n lam : ℝ) (hσ : Good l ρ L Z σ) {s : ℝ} (hs : 0 < s) {f g : ι → ℂ → ℂ} {β : ι → ℂ}
    (hE : ∀ᶠ i in l, ‖E i‖ ≤ Z ^ 2) (hδ : Sm l ρ L 2 fun i => E i - σ i ^ 2 / 4 - ρ i * e1 m n lam (σ i))
    (hd : Sm l ρ L 0 fun i => dat (fl m n lam (-σ i)) s) (hb0 : ∀ᶠ i in l, cL m * Tz m n (-σ i) ≠ 0) (hb : Sm l ρ L 0 fun i => (cL m * Tz m n (-σ i))⁻¹)
    (hf : ∀ᶠ i in l, Sol (qL m n lam (ρ i) (E i)) (f i) ∧ Sol (qL m n lam (ρ i) (E i)) (g i) ∧ HasMultiplier (mu (σ i)) (f i) ∧
      HasMultiplier (mu (-σ i)) (g i) ∧ (f i s, deriv (f i) s) ≠ 0 ∧ (g i s, deriv (g i) s) ≠ 0 ∧ SingularAt m (f i) (β i)) :
    (∀ᶠ i in l, mean (σ i) (f i) s ≠ 0) ∧ One l ρ L (fun i => β i / mean (σ i) (f i) s / (cL m * Tz m n (-σ i))) fun i => AL m n lam (σ i) := by
  obtain ⟨C, hC, hmain⟩ := left_second m n lam Z (Z ^ 2) hs
  have hA : Sm l ρ L 0 fun i => -(bl lam (σ i) * m) := ((hσ.bl h lam).mul h (Sm.const h (m : ℂ))).neg
  have hA' : Sm l ρ L 0 fun i => bl lam (σ i) * (σ i - 3) / 4 * ((m ^ 2 - n ^ 2) / (1 - σ i)) :=
    ((((hσ.bl h lam).mul h (hσ.sm.sub h (Sm.const h 3))).mul h (Sm.const h (4⁻¹ : ℂ))).mul h ((Sm.const h (m ^ 2 - n ^ 2 : ℂ)).mul h hσ.sub)).congr
      (Eventually.of_forall fun i => by simp only [div_eq_mul_inv])
  have hX := (Sm.const h C).mul h (((errX_sm h hδ (hσ.bl h lam) (hσ.e1 h m n lam)).mul h hd).mul h hσ.mu)
  refine of_side h (hX.mono h (by norm_num)) hb0 hb hA hA' ?_
  filter_upwards [hf, hE, h.basic, hσ.im, hσ.le, hσ.sq, hσ.ne] with i h1 h2 h3 h4 h5 h6 h7
  obtain ⟨a, k1, k2⟩ := hmain (ρ i) (E i) (σ i) (f i) (g i) (β i) h3.2.1.le h3.2.2 h2 h6 h5 h4 h7 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2
  exact ⟨a, k1, k2⟩

theorem right_one (h : Scale l ρ L) (m : ℕ) (n lam : ℝ) (hσ : Good l ρ L Z σ) {s : ℝ} (hs : 1 ≤ s) {f g : ι → ℂ → ℂ} {β : ι → ℂ}
    (hE : ∀ᶠ i in l, ‖E i‖ ≤ Z ^ 2) (hδ : Sm l ρ L 2 fun i => E i - σ i ^ 2 / 4 - ρ i * e1 m n lam (σ i))
    (hd : Sm l ρ L 0 fun i => dat (ks (lam / 2) (σ i)) s) (hb0 : ∀ᶠ i in l, gz (lam / 2) (σ i) ≠ 0) (hb : Sm l ρ L 0 fun i => (gz (lam / 2) (σ i))⁻¹)
    (hf : ∀ᶠ i in l, Sol (qR m n lam (ρ i) (E i)) (f i) ∧ Sol (qR m n lam (ρ i) (E i)) (g i) ∧ HasMultiplier (mu (σ i)) (f i) ∧
      HasMultiplier (mu (-σ i)) (g i) ∧ (f i s, deriv (f i) s) ≠ 0 ∧ (g i s, deriv (g i) s) ≠ 0 ∧ GrowsLike lam 1 (f i) (β i)) :
    (∀ᶠ i in l, mean (σ i) (f i) s ≠ 0) ∧ One l ρ L (fun i => β i / mean (σ i) (f i) s / gz (lam / 2) (σ i)) fun i => AR m n lam (σ i) := by
  obtain ⟨C, hC, hmain⟩ := right_second m n lam Z (Z ^ 2) hs
  have hA : Sm l ρ L 0 fun i => br m n (σ i) / 8 := ((hσ.br h m n).mul h (Sm.const h (8⁻¹ : ℂ))).congr (Eventually.of_forall fun i => div_eq_mul_inv _ _)
  have hA' : Sm l ρ L 0 fun i => br m n (σ i) * (σ i + 3) / 2 * (lam / 16 / (1 + σ i)) :=
    ((((hσ.br h m n).mul h (hσ.sm.add h (Sm.const h 3))).mul h (Sm.const h (2⁻¹ : ℂ))).mul h ((Sm.const h (lam / 16 : ℂ)).mul h hσ.add)).congr
      (Eventually.of_forall fun i => by simp only [div_eq_mul_inv])
  have hX := (Sm.const h C).mul h (((errX_sm h hδ (hσ.br h m n) (hσ.e1 h m n lam)).mul h hd).mul h hσ.mu)
  refine of_side h (hX.mono h (by norm_num)) hb0 hb hA hA' ?_
  filter_upwards [hf, hE, h.basic, hσ.im, hσ.le, hσ.sq, hσ.ne] with i h1 h2 h3 h4 h5 h6 h7
  obtain ⟨a, k1, k2⟩ := hmain (ρ i) (E i) (σ i) (f i) (g i) (β i) h3.2.1.le h3.2.2 h2 h6 h5 h4 h7 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2.1 h1.2.2.2.2.2.2
  exact ⟨a, k1, k2⟩

/-- The energy: `E = κ² / 4 + ρ e₁ + O(ρ² L^N)`. -/
theorem eps_sm (h : Scale l ρ L) (m : ℕ) (n lam : ℝ) (hσ : Good l ρ L Z σ) {f g : ι → ℂ → ℂ}
    (hE : ∀ᶠ i in l, ‖E i‖ ≤ Z ^ 2) (hδ : Sm l ρ L 1 fun i => E i - σ i ^ 2 / 4)
    (hd : Sm l ρ L 0 fun i => dat (ks (lam / 2) (σ i)) (1 : ℝ)) (hd' : Sm l ρ L 0 fun i => dat (ks (lam / 2) (-σ i)) (1 : ℝ))
    (hf : ∀ᶠ i in l, Sol (qR m n lam (ρ i) (E i)) (f i) ∧ Sol (qR m n lam (ρ i) (E i)) (g i) ∧ HasMultiplier (mu (σ i)) (f i) ∧
      HasMultiplier (mu (-σ i)) (g i) ∧ (f i (1 : ℝ), deriv (f i) (1 : ℝ)) ≠ 0 ∧ (g i (1 : ℝ), deriv (g i) (1 : ℝ)) ≠ 0) :
    Sm l ρ L 2 fun i => E i - σ i ^ 2 / 4 - ρ i * e1 m n lam (σ i) := by
  obtain ⟨C, hC, hmain⟩ := ExpEps.eps_bound m n lam Z (Z ^ 2)
  set T : ι → ℝ := fun i => 1 + ‖br m n (σ i)‖ + ‖e1 m n lam (σ i)‖ + dat (ks (lam / 2) (σ i)) (1 : ℝ) + dat (ks (lam / 2) (-σ i)) (1 : ℝ) +
    ‖mu (σ i) - mu (-σ i)‖⁻¹ with hT
  have hTs : Sm l ρ L 0 T := ((((((Sm.const h (1 : ℝ)).add h (hσ.br h m n).norm).add h (hσ.e1 h m n lam).norm).add h hd).add h hd').add h hσ.mu)
  have hx := (Sm.rho h).add h hδ.norm
  have hX := ((Sm.const h C).mul h (hTs.pow h 5)).mul h (hx.mul h hx)
  refine (hX.mono h (by norm_num) : Sm l ρ L 2 _).of_le ?_
  filter_upwards [hf, hE, h.basic, hσ.im, hσ.le, hσ.sq, hσ.ne, hx.small (k := 0) h one_pos] with i h1 h2 h3 h4 h5 h6 h7 h8
  have n1 := norm_nonneg (br m n (σ i))
  have n2 := norm_nonneg (e1 m n lam (σ i))
  have n3 := dat_nonneg (ks (lam / 2) (σ i)) (1 : ℝ)
  have n4 := dat_nonneg (ks (lam / 2) (-σ i)) (1 : ℝ)
  have n5 : 0 ≤ ‖mu (σ i) - mu (-σ i)‖⁻¹ := by positivity
  refine (hmain (ρ i) (T i) (E i) (σ i) (f i) (g i) h3.2.1.le ((le_abs_self _).trans h8) h2 h6 h5 h4 h7 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
    ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  iterate 6 · simp only [hT]; linarith
  · rw [pow_two (ρ i + _)]; exact le_abs_self _

end HearingSpins.ExpOne

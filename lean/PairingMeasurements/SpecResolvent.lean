/-
Preparations for the lower bound of the levels near the bottom: the resolvent on a spectral subspace, the gaps, and the mass at the ends.
-/
import PairingMeasurements.SpecBoxUp

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ} {T : V →ₗ[ℂ] V} {w : OrthonormalBasis (Fin n) ℂ V} {e : Fin n → ℝ}

/-- The resolvent on a spectral subspace. -/
lemma Dia.resolvent (h : Dia T w e) {J : Finset (Fin n)} {m g : ℝ} (hg : 0 < g) (hJ : ∀ j ∈ J, g ≤ |e j - m|) {v : V} (hv : v ∈ spec w J) :
    ∃ u ∈ spec w J, T u - (m : ℂ) • u = v ∧ ‖u‖ ≤ ‖v‖ / g := by
  let u : V := ∑ j ∈ J, (((e j - m)⁻¹ : ℝ) : ℂ) • inner ℂ (w j) v • w j
  have hu : u ∈ spec w J := Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩))
  have cu : ∀ j ∈ J, inner ℂ (w j) u = (((e j - m)⁻¹ : ℝ) : ℂ) * inner ℂ (w j) v := fun j hj => by
    simp only [u]
    rw [inner_sum]
    simp only [inner_smul_right, w.inner_eq_ite, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, ite_eq_left hj]
  have hne : ∀ j ∈ J, e j - m ≠ 0 := fun j hj h0 => by have := hJ j hj; rw [h0, abs_zero] at this; linarith
  refine ⟨u, hu, ?_, ?_⟩
  · rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sq w]
    refine sum_eq_zero fun j _ => ?_
    rw [sq_eq_zero_iff, norm_eq_zero]
    rw [inner_sub_right, inner_sub_right, h.comp, inner_smul_right, sub_eq_zero]
    by_cases hj : j ∈ J
    · rw [cu j hj]
      have : ((e j - m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne j hj
      push_cast at this ⊢; field_simp
    · rw [spec_zero hu hj, spec_zero hv hj]; simp
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [div_pow, norm_sq w, norm_sq w v, sum_div]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ J
    · rw [cu j hj, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv, inv_pow, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_left₀ hg.le (hJ j hj) 2)) (sq_nonneg _)
    · rw [spec_zero hu hj, spec_zero hv hj]; simp

/-- A vector of a spectral subspace that is orthogonal to `s` vectors. -/
lemma exists_perp {J : Finset (Fin n)} {s : ℕ} (hs : s < J.card) (u : ℕ → V) : ∃ v ∈ spec w J, v ≠ 0 ∧ ∀ i < s, inner ℂ (u i) v = 0 := by
  have : FiniteDimensional ℂ (spec w J) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let Φ : spec w J →ₗ[ℂ] (Fin s → ℂ) := (LinearMap.pi fun i : Fin s => (innerSL ℂ (u i)).toLinearMap).domRestrict (spec w J)
  have h := ker_dim Φ
  rw [finrank_spec, finrank_fin_fun] at h
  have h2 : Φ.ker ≠ ⊥ := fun h0 => by rw [h0, finrank_bot] at h; omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  exact ⟨x, x.2, fun h0 => hx0 (Subtype.ext h0), fun i hi => congrFun (show Φ x = 0 from hx) ⟨i, hi⟩⟩

end Abstract

/-- The gaps above the bottom. -/
lemma gap_low {q X Y : ℝ} (hq : 0 < q) (hY : 0 ≤ Y) (s : ℕ) (hX0 : 0 ≤ X) (hX : X < cq q * (Real.pi * (s + 1)) ^ 2) : ∃ c L₀ : ℝ, 0 < c ∧ ∀ L, L₀ ≤ L → 1 ≤ L → ∀ s' : ℕ, s + 1 ≤ s' → |ys L s'| ≤ Y →
    c * ((s' : ℝ) ^ 2 / L ^ 2) ≤ lev q L s' - (mm q 0 + X / L ^ 2) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC, h1⟩ := mm_small hq
  obtain ⟨c, hc, h2⟩ := mm_lower hq (show 0 ≤ 2 * Y by linarith)
  obtain ⟨X₁, dX⟩ : ∃ X₁, X₁ = cq q * (Real.pi * (s + 1)) ^ 2 := ⟨_, rfl⟩
  rw [← dX] at hX
  obtain ⟨X₂, dX₂⟩ : ∃ X₂, X₂ = (X + X₁) / 2 := ⟨_, rfl⟩
  have hX₂ : 0 < X₂ := by rw [dX₂]; linarith
  have hθ : 0 < 1 - X / X₂ := by rw [sub_pos, div_lt_one hX₂, dX₂]; linarith
  refine ⟨(1 - X / X₂) * (c * Real.pi ^ 2), C * (Real.pi * (s + 1)) ^ 4 / (X₁ - X₂), by positivity, fun L hL hL1 s' hs hy => ?_⟩
  have hL0 : 0 < L := by linarith
  have hd : 0 < X₁ - X₂ := by rw [dX₂]; linarith
  have hs' : ((s : ℝ) + 1) ≤ s' := by exact_mod_cast hs
  have a1 : mm q (Real.pi * (s + 1) / L) ≤ lev q L s' := mm_mono hq (by positivity) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs' hπ.le) hL0.le)
  have a2 := (h1 (Real.pi * (s + 1) / L)).2
  rw [← mm_zero hq] at a2
  have a3 : X₂ / L ^ 2 ≤ cq q * (Real.pi * (s + 1) / L) ^ 2 - C * (Real.pi * (s + 1) / L) ^ 4 := by
    rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← dX]
    rw [div_le_iff₀ hd] at hL
    have e : X₁ / L ^ 2 - C * (Real.pi * (s + 1)) ^ 4 / L ^ 4 = (X₁ * L ^ 2 - C * (Real.pi * (s + 1)) ^ 4) / L ^ 4 := by field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have : X₂ * L ^ 2 ≤ X₁ * L ^ 2 - C * (Real.pi * (s + 1)) ^ 4 := by nlinarith [mul_pos hL0 hd]
    have := mul_le_mul_of_nonneg_right this (sq_nonneg L)
    linarith [show X₂ * L ^ 2 * L ^ 2 = X₂ * L ^ 4 by ring]
  have a4 := h2 (Real.pi * s' / L) (by positivity) (by
    unfold ys at hy
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)] at hy
    rw [div_le_iff₀ hL0]; linarith)
  rw [← mm_zero hq] at a4
  change c * (Real.pi * s' / L) ^ 2 ≤ lev q L s' - mm q 0 at a4
  have a5 : X₂ / L ^ 2 ≤ lev q L s' - mm q 0 := by linarith
  have a6 : X / L ^ 2 ≤ X / X₂ * (lev q L s' - mm q 0) := by
    have := mul_le_mul_of_nonneg_left a5 (show 0 ≤ X / X₂ by positivity)
    rwa [show X / X₂ * (X₂ / L ^ 2) = X / L ^ 2 by field_simp] at this
  have a7 := mul_le_mul_of_nonneg_left a4 hθ.le
  rw [show (1 - X / X₂) * (c * Real.pi ^ 2) * ((s' : ℝ) ^ 2 / L ^ 2) = (1 - X / X₂) * (c * (Real.pi * s' / L) ^ 2) by ring]
  linarith

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ C₀ Ct L : ℝ}

/-- A finite number of labels at an end. -/
lemma few (r : ℕ) (f : ℕ → ℂ) (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (hp : ∀ i, p i → i < r) : ∑ i ∈ range n, (if p i then 1 else 0) * ‖f i‖ ^ 2 ≤ (r : ℝ) * ∑ i ∈ range n, ‖f i‖ ^ 2 / (1 + (i : ℝ)) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi : (0 : ℝ) < 1 + i := by positivity
  split_ifs with h
  · have : 1 + (i : ℝ) ≤ r := by have := hp i h; have h2 : i + 1 ≤ r := this; have h3 : ((i + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast h2
                                 push_cast at h3; linarith
    rw [one_mul, mul_div_assoc', le_div_iff₀ hi, mul_comm]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  · rw [zero_mul]; positivity

open Classical in
/-- The exceptional indices carry a small mass if the ends do. -/
lemma Sec.bad_ends (h : Sec al be Δ C₀ Ct D D' P P' L) (hL : |L - Real.log D.n| ≤ 1) (hL0 : 0 ≤ L) (l T : ℕ) (hT : 7 ≤ T) (hTL : T ≤ ⌊L⌋₊) {E : ℝ} (v : ℕ → ℂ) (hE : En D P L v ≤ E * nsq D v) :
    ∑ i ∈ range D.n with isBad D.n l i, ‖v i‖ ^ 2 ≤ 2 * (E + Ct) / (T - 6) * nsq D v + (l + 2 * T * ⌈Real.exp (T : ℝ)⌉₊) * ends D P v := by
  have hT' : (7 : ℝ) ≤ T := by exact_mod_cast hT
  have h1 := h.bad hL hL0 D.hn l T hT hTL v hE
  have h2 := few l v D.n (fun i => i < l) fun i hi => hi
  have h3 := few ⌈Real.exp (T : ℝ)⌉₊ (tv D P v) D.n (fun κ => Form.band (D.kay κ) < T) fun κ hκ => low_band hκ
  have e2 : ∑ i ∈ range D.n with i < l, ‖v i‖ ^ 2 = ∑ i ∈ range D.n, (if i < l then 1 else 0) * ‖v i‖ ^ 2 := by
    rw [sum_filter]; exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [e2] at h1
  have g1 : 0 ≤ ∑ i ∈ range D.n, ‖v i‖ ^ 2 / (1 + (i : ℝ)) := sum_nonneg fun i _ => by positivity
  have g2 : 0 ≤ ∑ κ ∈ range D.n, ‖tv D P v κ‖ ^ 2 / (1 + (κ : ℝ)) := sum_nonneg fun i _ => by positivity
  set a := ∑ i ∈ range D.n, ‖v i‖ ^ 2 / (1 + (i : ℝ)) with ha
  set b := ∑ κ ∈ range D.n, ‖tv D P v κ‖ ^ 2 / (1 + (κ : ℝ)) with hb
  have he : ends D P v = a + b := rfl
  set r : ℝ := (⌈Real.exp (T : ℝ)⌉₊ : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  refine h1.trans ?_
  rw [he, add_div]
  have h4 : (2 * T * ∑ κ ∈ range D.n, (if Form.band (D.kay κ) < T then 1 else 0) * ‖tv D P v κ‖ ^ 2) / (T - 6) ≤ 2 * T * (r * b) := by
    have h5 : 0 ≤ ∑ κ ∈ range D.n, (if Form.band (D.kay κ) < T then 1 else 0) * ‖tv D P v κ‖ ^ 2 := sum_nonneg fun κ _ => mul_nonneg (by split_ifs <;> norm_num) (sq_nonneg _)
    exact (div_le_self (mul_nonneg (by linarith) h5) (by linarith)).trans (mul_le_mul_of_nonneg_left h3 (by linarith))
  have p1 : 0 ≤ 2 * T * (r * a) := by positivity
  have p2 : 0 ≤ l * b := by positivity
  have e5 : 2 * ((E + Ct) * nsq D v) / (T - 6) = 2 * (E + Ct) / (T - 6) * nsq D v := by ring
  rw [e5]
  have e6 : ((l : ℝ) + 2 * T * r) * (a + b) = l * a + 2 * T * (r * b) + 2 * T * (r * a) + l * b := by ring
  rw [e6]
  linarith

end PairingMeasurements.Spec

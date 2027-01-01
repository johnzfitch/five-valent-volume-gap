/-
"What the Three Pairings Measure" (`digammas.tex`), the theorem on the first levels: a unit eigenvector of the level `s` in a sector has an overlap with the standing wave `wav (s + 1)` that tends to
the norm of the wave (`vec_limit`).
-/
import PairingMeasurements.SpecVecB

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ} {T : V →ₗ[ℂ] V} {w : OrthonormalBasis (Fin n) ℂ V} {e : Fin n → ℝ}

/-- The abstract step: `u` has an energy near the bottom, its components at the other low levels are small, and the window has at most one level. -/
lemma Dia.single (h : Dia T w e) {u φ : V} {x μ X₀ Xb K r δ ε : ℝ} {J : ℕ} {W : Fin n → Prop} [DecidablePred W] (hW : (univ.filter W).card ≤ 1) (hx : ∀ j, e j = x → W j) (hφ : ‖φ‖ = 1) (hT : T φ = (x : ℂ) • φ)
    (hray : (inner ℂ u (T u)).re ≤ (μ + X₀ * r) * ‖u‖ ^ 2) (hbot : ∀ j, μ - δ ≤ e j) (hlow : (univ.filter fun j => e j ≤ μ + Xb * r).card ≤ J)
    (hoth : ∀ j, e j ≤ μ + Xb * r → ¬W j → ‖inner ℂ (w j) u‖ ≤ K) (hr : 0 < r) (hδ : δ ≤ r) (hδ0 : 0 ≤ δ) (hε : 0 < ε) (hXb : Xb = 2 * (X₀ + 1) / ε) (hX₀ : 0 ≤ X₀) (hK : J * K ^ 2 ≤ ε / 2 * ‖u‖ ^ 2) :
    (1 - ε) * ‖u‖ ^ 2 ≤ ‖inner ℂ u φ‖ ^ 2 := by
  have hXp : 0 < Xb := by rw [hXb]; positivity
  have hN := norm_sq w u
  obtain ⟨a, ha⟩ : ∃ a : Fin n → ℝ, a = fun j => ‖inner ℂ (w j) u‖ ^ 2 := ⟨_, rfl⟩
  have ha0 : ∀ j, 0 ≤ a j := fun j => by rw [ha]; positivity
  have hN' : ‖u‖ ^ 2 = ∑ j, a j := by rw [hN, ha]
  have hE : ∑ j, e j * a j ≤ (μ + X₀ * r) * ∑ j, a j := by
    rw [← hN']; refine le_of_eq_of_le ?_ hray; rw [h.form, ha]
  -- the levels above
  have hhigh : ∑ j with ¬(e j ≤ μ + Xb * r), a j ≤ ε / 2 * ‖u‖ ^ 2 := by
    have h1 : Xb * r * ∑ j with ¬(e j ≤ μ + Xb * r), a j ≤ ∑ j, (e j - μ + δ) * a j := by
      rw [mul_sum]
      refine le_trans (sum_le_sum fun j hj => ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => mul_nonneg (by linarith [hbot j]) (ha0 j))
      have := (mem_filter.1 hj).2
      push Not at this
      exact mul_le_mul_of_nonneg_right (by linarith) (ha0 j)
    have h2 : ∑ j, (e j - μ + δ) * a j = ∑ j, e j * a j + (δ - μ) * ∑ j, a j := by rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    have h3 : 0 ≤ ∑ j, a j := sum_nonneg fun j _ => ha0 j
    have h4 : δ * ∑ j, a j ≤ r * ∑ j, a j := mul_le_mul_of_nonneg_right hδ h3
    have h5 : Xb * r * ∑ j with ¬(e j ≤ μ + Xb * r), a j ≤ (X₀ + 1) * r * ∑ j, a j := by
      rw [h2] at h1; linarith
    rw [hN']
    have h6 : Xb * r * (ε / 2 * ∑ j, a j) = (X₀ + 1) * r * ∑ j, a j := by rw [hXb]; field_simp
    rw [← h6] at h5
    exact le_of_mul_le_mul_left h5 (by positivity)
  -- the other low levels
  have hmid : ∑ j with (e j ≤ μ + Xb * r ∧ ¬W j), a j ≤ ε / 2 * ‖u‖ ^ 2 := by
    refine le_trans (sum_le_card_nsmul _ _ (K ^ 2) fun j hj => ?_) (le_trans ?_ hK)
    · obtain ⟨h1, h2⟩ := (mem_filter.1 hj).2
      rw [ha]; exact pow_le_pow_left₀ (norm_nonneg _) (hoth j h1 h2) 2
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg K)
      have hsub : (univ.filter fun j => e j ≤ μ + Xb * r ∧ ¬W j) ⊆ univ.filter fun j => e j ≤ μ + Xb * r := fun j hj => mem_filter.2 ⟨mem_univ j, (mem_filter.1 hj).2.1⟩
      exact_mod_cast (card_le_card hsub).trans hlow
  -- the window
  have hwin : (1 - ε) * ‖u‖ ^ 2 ≤ ∑ j with W j, a j := by
    have h1 : ∑ j, a j ≤ ∑ j with ¬(e j ≤ μ + Xb * r), a j + ∑ j with (e j ≤ μ + Xb * r ∧ ¬W j), a j + ∑ j with W j, a j := by
      rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      have := ha0 j
      by_cases c1 : e j ≤ μ + Xb * r <;> by_cases c2 : W j <;> simp [c1, c2, this]
    rw [← hN'] at h1
    linarith
  -- the eigenvector
  have hzero : ∀ j, e j ≠ x → inner ℂ (w j) φ = 0 := fun j hj => by
    have h1 := h.comp φ j
    rw [hT, inner_smul_right] at h1
    have h2 : ((x : ℂ) - e j) * inner ℂ (w j) φ = 0 := by rw [sub_mul, h1, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 fun h3 => hj (by exact_mod_cast h3.symm))
  have hφ2 := norm_sq w φ
  rw [hφ, one_pow] at hφ2
  obtain ⟨j₀, hj₀⟩ : ∃ j, e j = x := by
    by_contra hc
    push Not at hc
    rw [sum_eq_zero fun j _ => by rw [hzero j (hc j), norm_zero, zero_pow two_ne_zero]] at hφ2
    exact one_ne_zero hφ2
  have hmem : j₀ ∈ univ.filter W := mem_filter.2 ⟨mem_univ _, hx j₀ hj₀⟩
  have honly : univ.filter W = {j₀} := eq_singleton_iff_unique_mem.2 ⟨hmem, fun y hy => card_le_one.1 hW y hy j₀ hmem⟩
  have hz2 : ∀ j, j ≠ j₀ → inner ℂ (w j) φ = 0 := fun j hj => hzero j fun h1 => hj (mem_singleton.1 (honly ▸ mem_filter.2 ⟨mem_univ _, hx j h1⟩))
  rw [sum_eq_single_of_mem j₀ (mem_univ _) fun j _ hj => by rw [hz2 j hj, norm_zero, zero_pow two_ne_zero]] at hφ2
  rw [honly, sum_singleton] at hwin
  rw [inner_expand w, sum_eq_single_of_mem j₀ (mem_univ _) fun j _ hj => by rw [hz2 j hj, mul_zero], norm_mul, norm_star, mul_pow, ← hφ2, mul_one]
  rw [ha] at hwin; exact hwin

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ C₀ Ct L : ℝ}

/-- **The eigenvectors near the bottom of a sector** are the standing waves. -/
theorem vec_limit (al be Δ C₀ Ct : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hC₀ : 0 ≤ C₀) (hCt : 0 ≤ Ct) (s : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n →
    ∀ (φ : EuclideanSpace ℂ (Fin D.n)) (x : ℝ), ‖φ‖ = 1 → opT D P L φ = (x : ℂ) • φ → |x - (mm ((al - be + 1) / 2) 0 + xs ((al - be + 1) / 2) s / L ^ 2)| ≤ eta ((al - be + 1) / 2) / L ^ 2 →
      (1 - ε) * ‖wav D L (s + 1)‖ ^ 2 ≤ ‖inner ℂ (wav D L (s + 1)) φ‖ ^ 2 := by
  have hq : 0 < (al - be + 1) / 2 := by have := (abs_le.1 hbe).2; linarith
  obtain ⟨q, dq⟩ : ∃ q, q = (al - be + 1) / 2 := ⟨_, rfl⟩
  have hX : 0 ≤ xs q s := by rw [← dq] at hq; have := (xs_step hq s).2; have := eta_pos hq; linarith
  obtain ⟨Xb, hXb⟩ : ∃ Xb, Xb = 2 * (xs q s + 1 + 1) / ε := ⟨_, rfl⟩
  have hXb0 : 0 ≤ Xb := by rw [hXb]; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (Xb / (cq q * Real.pi ^ 2))
  have hcq : 0 < cq q * Real.pi ^ 2 := by rw [← dq] at hq; have := cq_pos hq; positivity
  have hXJ : Xb < cq q * (Real.pi * (J + 1)) ^ 2 := by
    rw [div_lt_iff₀ hcq] at hJ
    have hJ0 : (0 : ℝ) ≤ J := J.cast_nonneg
    calc Xb < J * (cq q * Real.pi ^ 2) := hJ
      _ ≤ (J + 1) ^ 2 * (cq q * Real.pi ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith) hcq.le
      _ = _ := by ring
  obtain ⟨n₁, h1⟩ := window al be Δ C₀ Ct hbe hΔ hC₀ hCt s
  obtain ⟨n₂, h2⟩ := ray al be Δ C₀ Ct hbe hΔ hC₀ s
  obtain ⟨n₃, h3⟩ := box_lower al be Δ C₀ Ct hbe hΔ hC₀ hCt J hXb0 (by rw [← dq]; exact hXJ)
  obtain ⟨K, n₄, hK, h4⟩ := low_other al be Δ C₀ Ct hbe hΔ hC₀ s hXb0
  obtain ⟨n₅, hn₅⟩ := small_n al be Δ C₀ Ct hC₀
  obtain ⟨c, C₃, hc, hC₃, hcoer⟩ := coer al be Δ C₀ Ct
  obtain ⟨c₁, C₁, n₆, hc₁, hC₁, hsz⟩ := wav_size al be Δ C₀ Ct hbe hC₀ s
  obtain ⟨n₇, hn₇⟩ := large_L al be Δ C₀ Ct hC₀ (C₃ + 2 * (J * K ^ 2) / (ε * c₁))
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇, fun D D' P P' L h hn φ x hφ hT hx => ?_⟩
  obtain ⟨w, e, hd⟩ := exists_dia (D := D) (P := P) L
  obtain ⟨-, t2⟩ := hn₅ D D' P P' L h (by omega)
  obtain ⟨hL1, -, k1, -⟩ := hsz D D' P P' L h (by omega)
  obtain ⟨hL, -⟩ := hn₇ D D' P P' L h (by omega)
  have hz : 0 ≤ 2 * (J * K ^ 2) / (ε * c₁) := by positivity
  have hL0 : 0 < L := by linarith
  have a1 := h1 D D' P P' L h (by omega) w e hd
  have a2 := h2 D D' P P' L h (by omega)
  have a3 := h3 D D' P P' L h (by omega) w e hd
  have a4 := h4 D D' P P' L h (by omega)
  have a5 := fun j => hcoer D D' P P' L h (ex (w j))
  rw [← dq] at *
  have hr : 0 < 1 / L ^ 2 := by positivity
  refine hd.single (μ := mm q 0) (X₀ := xs q s + 1) (Xb := Xb) (K := K) (r := 1 / L ^ 2) (δ := C₃ / L ^ 3) (J := J) (W := fun j => |e j - (mm q 0 + xs q s / L ^ 2)| ≤ eta q / L ^ 2) a1
    (fun j hj => by rw [hj]; exact hx) hφ hT (by rw [mul_one_div]; exact a2) (fun j => ?_) (by rw [mul_one_div]; exact a3) (fun j b1 b2 => ?_) hr ?_ (by positivity) hε hXb (by positivity) ?_
  · have b := a5 j
    rw [← opT_form, hd.eig, inner_smul_right, inner_self_eq_norm_sq_to_K, nsq_ex, w.orthonormal.1 j] at b
    have hE := mul_nonneg hc.le (ends_le h.two.sys (ex (w j))).1
    have b2 : mm q 0 - C₃ / D.n ≤ e j := by
      have b3 := hE.trans b
      simp only [one_pow, mul_one] at b3
      simpa using b3
    have b4 : C₃ / D.n ≤ C₃ / L ^ 3 := by rw [div_eq_mul_one_div, div_eq_mul_one_div C₃ (L ^ 3)]; exact mul_le_mul_of_nonneg_left t2 hC₃
    linarith
  · rw [mul_one_div] at b1
    push Not at b2
    have b3 := a4 (w j) (e j) (w.orthonormal.1 j) (hd.eig j) b1 b2
    rwa [← inner_conj_symm, RCLike.norm_conj]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : C₃ ≤ L := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg L)]
  · have b1 : 2 * (J * K ^ 2) / (ε * c₁) ≤ L := by linarith
    rw [div_le_iff₀ (by positivity)] at b1
    have b2 := mul_le_mul_of_nonneg_left k1 hε.le
    linarith

end PairingMeasurements.Spec

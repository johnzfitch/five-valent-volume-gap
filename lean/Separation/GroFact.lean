/-
Two of the three facts for the count of the levels: every joint pair has a label, and for each label there is one pair.
-/
import Separation.GroUniq
import Separation.GroCount

namespace Separation.Win

open Complex Filter Topology PhaseRule Separation.Lab Separation.Gro HalfStrip

variable {m dn : ℕ} {lam : ℤ}

lemma ev_small (A : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ κ / L ≤ 1 ∧ A * Real.exp (-L) ≤ (κ / L) ^ 2 := by
  have h1 : Tendsto (fun L : ℝ => A * (L ^ 2 * Real.exp (-L))) atTop (𝓝 (A * 0)) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul A
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_le_const (by positivity : (0 : ℝ) < κ ^ 2), eventually_ge_atTop 1, eventually_ge_atTop κ] with L a1 a2 a3
  have L0 : 0 < L := by linarith
  refine ⟨a2, (div_le_one L0).2 a3, ?_⟩
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith

/-- **Every joint pair has a label.** -/
theorem has_label (hpar : (lam - dn) % 2 = 0) (K : ℝ) (hK : 0 < K) : ∀ᶠ L in atTop, ∀ σ μ, K ≤ L * σ → JP m dn lam L σ μ →
    ∃ R : ℕ, (0 < R ∧ R % 2 = dn % 2) ∧ |xx m dn lam L σ μ - R| ≤ 1 / 4 := by
  obtain ⟨C, hC, hb⟩ := Volt.tr_bounds m (dn / 2) lam one_pos
  filter_upwards [ev_small (1000000 * C) (by positivity : 0 < K / 8)] with L ⟨L1, η1, hs⟩ σ μ hσK h
  have L0 : 0 < L := by linarith
  have hσ : 0 < σ := pos_of_mul_pos_right (hK.trans_le hσK) L0.le
  obtain ⟨x0, y0, xy, -⟩ := zz_spec (m := m) (dn := dn) (lam := lam) (L := L) (μ := μ) hσ
  have c1 := (cond hpar hσ h).1
  have b1 := (hb (Real.exp (-L)) (Real.exp_pos _).le (Real.exp_le_one_iff.2 (by linarith)) (zz m dn lam L σ μ) y0.le).1
  have ρ0 := Real.exp_pos (-L)
  have hx : xx m dn lam L σ μ = 4 * (zz m dn lam L σ μ).re := rfl
  rw [hx]
  have f1 := first y0 (norm_nonneg _) c1 b1
  set z := zz m dn lam L σ μ
  have n1 : z.im ≤ ‖z‖ := (le_abs_self _).trans (abs_im_le_norm _)
  have n2 : z.re ≤ ‖z‖ := (le_abs_self _).trans (abs_re_le_norm _)
  set η := K / 8 / L with hη
  have η0 : 0 < η := by positivity
  have hησ : η ≤ z.re * z.im := by
    rw [xy, hη, div_le_iff₀ L0]; linarith
  have ηη : η ^ 2 ≤ η := by nlinarith
  have low : η ≤ min 1 z.im * (1 + ‖z‖) := by
    rcases le_total 1 z.im with h1 | h1
    · rw [min_eq_left h1]; linarith [norm_nonneg z]
    · rw [min_eq_right h1]; nlinarith
  have s1 : |SS (dn % 2) z.re| ≤ 1 / 4 := by
    refine le_of_mul_le_mul_right ?_ η0
    have := (mul_le_mul_of_nonneg_left low (abs_nonneg (SS (dn % 2) z.re))).trans f1
    linarith
  obtain ⟨k, hk⟩ := SS_near (dn % 2) z.re
  have hk' := abs_le.1 (hk.trans s1)
  have R0 : (0 : ℤ) ≤ 2 * k - (dn % 2 : ℕ) := by
    have : (-1 : ℝ) < ((2 * k - (dn % 2 : ℕ) : ℤ) : ℝ) := by linarith [hk'.2]
    have : (-1 : ℤ) < 2 * k - (dn % 2 : ℕ) := by exact_mod_cast this
    omega
  have R1 : 2 * k - (dn % 2 : ℕ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, sub_zero, abs_of_pos (by positivity)] at hk
    have h1 := (mul_le_mul_of_nonneg_left (min_low y0 n1) (abs_nonneg (SS (dn % 2) z.re))).trans f1
    have h2 := mul_le_mul_of_nonneg_right hk y0.le
    have h3 := mul_pos hC ρ0
    linarith
  obtain ⟨R, hR⟩ := Int.eq_ofNat_of_zero_le R0
  refine ⟨R, ⟨by omega, by omega⟩, ?_⟩
  rw [hR] at hk
  exact_mod_cast hk.trans s1

/-- **For each label there is one pair.** -/
theorem one_pair (hpar : (lam - dn) % 2 = 0) (K : ℝ) (hK : 0 < K) (R : ℕ) (hR : 0 < R ∧ R % 2 = dn % 2) : ∀ᶠ L in atTop, ∀ σ μ μ', K ≤ L * σ → |xx m dn lam L σ μ - R| ≤ 1 / 4 → |xx m dn lam L σ μ' - R| ≤ 1 / 4 →
    ∀ z ∈ JS m dn lam (cL L) σ μ, ∀ z' ∈ JS m dn lam (cL L) σ μ', ¬ LinearIndependent ℝ ![z, z'] := by
  obtain ⟨C, hC, hb⟩ := Volt.tr_bounds m (dn / 2) lam one_pos
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR.1
  filter_upwards [ev_small (1000000 * C) (by positivity : 0 < K / (8 * R))] with L ⟨L1, η1, hs⟩ σ μ μ' hσK w w' v hv v' hv' hi
  have L0 : 0 < L := by linarith
  have hσ : 0 < σ := pos_of_mul_pos_right (hK.trans_le hσK) L0.le
  have ρ0 := Real.exp_pos (-L)
  have ρ1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have j1 : JP m dn lam L σ μ := ⟨v, hv, hi.ne_zero 0⟩
  have j2 : JP m dn lam L σ μ' := ⟨v', hv', hi.ne_zero 1⟩
  obtain ⟨x0, y0, xy, r⟩ := zz_spec (m := m) (dn := dn) (lam := lam) (L := L) (μ := μ) hσ
  obtain ⟨x0', y0', xy', r'⟩ := zz_spec (m := m) (dn := dn) (lam := lam) (L := L) (μ := μ') hσ
  set η := K / (8 * R) / L with hη
  have η0 : 0 < η := by positivity
  have ηη : η ^ 2 ≤ η := by nlinarith
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (R : ℤ) = 2 * k - (dn % 2 : ℕ) := ⟨(R + (dn % 2 : ℕ)) / 2, by omega⟩
  have low : ∀ x y : ℝ, 0 < x → x * y = σ / 8 → |4 * x - R| ≤ 1 / 4 → η ≤ y := fun x y hx hxy hw => by
    refine le_of_mul_le_mul_left ?_ hx
    have h1 : x ≤ R := by linarith [(abs_le.1 hw).2]
    have h2 : R * η = K / (8 * L) := by rw [hη]; field_simp
    have h3 : K / (8 * L) ≤ σ / 8 := by rw [div_le_iff₀ (by positivity)]; linarith
    rw [hxy]
    exact (mul_le_mul_of_nonneg_right h1 η0.le).trans (h2.le.trans h3)
  have ly := low _ _ x0 xy w
  have ly' := low _ _ x0' xy' w'
  have hRk : (R : ℝ) = ((2 * k - (dn % 2 : ℕ) : ℤ) : ℝ) := by rw [← hk]; simp
  have R1 : 1 ≤ 2 * k - ((dn % 2 : ℕ) : ℤ) := by omega
  have c1 := cond hpar hσ j1
  have c2 := cond hpar hσ j2
  have b1 := hb (Real.exp (-L)) ρ0.le ρ1 (zz m dn lam L σ μ) y0.le
  have b2 := hb (Real.exp (-L)) ρ0.le ρ1 (zz m dn lam L σ μ') y0'.le
  have hx : (zz m dn lam L σ μ).re = (zz m dn lam L σ μ').re := by
    rcases le_total (zz m dn lam L σ μ).re (zz m dn lam L σ μ').re with h | h
    · exact uniq_le hC ρ0 η0 (by linarith) η1 x0 x0' y0 y0' xy xy' R1 (by rw [← hRk]; exact w) (by rw [← hRk]; exact w') ly' c1.1 c2.1 b1.1 b2.1 (b1.2 _ y0'.le) h
    · exact (uniq_le hC ρ0 η0 (by linarith) η1 x0' x0 y0' y0 xy' xy R1 (by rw [← hRk]; exact w') (by rw [← hRk]; exact w) ly c2.1 c1.1 b2.1 b1.1 (b2.2 _ y0.le) h).symm
  have hy : (zz m dn lam L σ μ).im = (zz m dn lam L σ μ').im := by
    refine mul_left_cancel₀ x0.ne' ?_
    rw [xy, hx, xy']
  obtain rfl : μ = μ' := by rw [hx, hy, r'] at r; linarith
  obtain ⟨t0, t4⟩ := trace_ne (Nat.mod_two_eq_zero_or_one dn) hC ρ0 η0 (by linarith) η1 y0 ly (Tr0_eq hσ) c1.2 c1.1 b1.1
  exact Tr0_one hpar hσ t0 t4 hv hv' hi

end Separation.Win

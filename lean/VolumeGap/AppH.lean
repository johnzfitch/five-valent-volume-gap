/-
"The Volume Gap at Five-Valent Vertices", Appendix H: Proposition H.1 (the ladder), Lemma H.2 (quasimode),
Lemma H.3 (determinant) and Lemma H.4 (cone). The definitions are in `VolumeGap.AppHDefs`.

Proposition H.1 fixes the matrices up to signs. The lemmas hold for every choice `s : Signs`, so they hold for the
signs that belong to any real recoupling basis.
-/
import VolumeGap.AppHQuasi
import VolumeGap.AppHSpectrum

namespace VolumeGap.AppH

open Matrix Finset

variable {n : ℕ}

/-- **Proposition H.1.** A real basis `𝔅₂` exists, and in every such basis `X = i X_r`, `Y = i Y_r` with the matrices
`ladX n s`, `ladY n s` for some signs `s`. (X) is the definition of `ladX`. (Y): the links of `Y_r` are exactly
`R_c(h-1)`--`L_c(h)`, of modulus `y_h`, and its zero rows are exactly `L₊(0)` and `R₊(n)`. The last clauses are the squares
of the coefficients. -/
theorem proposition_H1 (hn : 1 ≤ n) :
    (∃ e, IsRealSixBasis n e) ∧ (∀ e, IsRealSixBasis n e → ∃ s : Signs, Represents n e s) ∧
    (∀ (s : Signs) (p q : Site n),
      (ladY n s p q ≠ 0 ↔ ∃ ρ h, 1 ≤ h ∧ h ≤ n ∧ ((p.1 = (ρ, h - 1, true) ∧ q.1 = (ρ, h, false)) ∨
        (q.1 = (ρ, h - 1, true) ∧ p.1 = (ρ, h, false)))) ∧
      ∀ ρ h, 1 ≤ h → p.1 = (ρ, h - 1, true) → q.1 = (ρ, h, false) → |ladY n s p q| = yh n h) ∧
    (∀ (s : Signs) (p : Site n), (∀ q, ladY n s p q = 0) ↔ p.1 = (true, 0, false) ∨ p.1 = (true, n, true)) ∧
    ∀ (s : Signs) (i : ℕ), i ≤ n →
      uA n s false i ^ 2 = ((n : ℝ) + 2 + i) * i / (n * (2 * i + 2)) ∧
      uB n s false i ^ 2 = ((n : ℝ) - i) * (i + 2) / (n * (2 * i + 2)) ∧
      uA n s true i ^ 2 = ((n : ℝ) + 1 - i) / (2 * n + 4) ∧
      uB n s true i ^ 2 = ((n : ℝ) + 3 + i) / (2 * n + 4) := by
  refine ⟨exists_real_basis hn, fun e he => ladder_real hn he, ladY_links, ladY_zero_rows, fun s i hi => ?_⟩
  rw [← sq_abs, ← sq_abs (uB n s false i), ← sq_abs (uA n s true i), ← sq_abs (uB n s true i), abs_uA, abs_uB, abs_uA,
    abs_uB]
  exact ⟨alpha_false_sq i, beta_false_sq hi, alpha_true_sq (by omega), beta_true_sq i⟩

/-! ### The ends of the chains -/

/-- At the left end `𝖪 ψ = 0` forces `U_0 = 0`. -/
theorem left_end (hn : 1 ≤ n) {s : Signs} {ψ : Site n → ℝ} (h : ladK n s *ᵥ ψ = 0) : UC s ψ 0 = 0 := by
  have hx := (xh_pos hn).ne'
  have e := (ladK_rows (s := s) ψ 0).1 ⟨Nat.zero_le n, by simp⟩
  rw [h, dY_zero, zero_mul, add_zero, Pi.zero_apply] at e
  have m : mC s ψ 0 = 0 :=
    (mul_eq_zero.1 e.symm).resolve_left (mul_ne_zero hx (uA_ne hn (Nat.zero_le n) (Or.inl rfl)))
  have b := mC_eq (s := s) ψ 0
  rw [m, uA_zero, zero_mul, zero_add] at b
  have b' := (mul_eq_zero.1 b.symm).resolve_left (uB_ne (Or.inr (by omega)))
  ext j; fin_cases j
  · simpa [UC] using m
  · simpa [UC] using b'

/-- At the right end `𝖪 ψ = 0` forces `W_{n-1} = 0`. -/
theorem right_end (hn : 1 ≤ n) {s : Signs} {ψ : Site n → ℝ} (h : ladK n s *ᵥ ψ = 0) : WC s ψ (n - 1) = 0 := by
  have hx := (xh_pos hn).ne'
  have hy : ∀ ρ, dY n s ρ n ≠ 0 := fun ρ => dY_ne hn le_rfl
  have e := (ladK_rows (s := s) ψ n).2.1 ⟨le_rfl, by simp⟩
  rw [h, dY_end, zero_mul, sub_zero, Pi.zero_apply] at e
  have m : mC s ψ n = 0 := (mul_eq_zero.1 e.symm).resolve_left (mul_ne_zero hx (uB_ne (Or.inl rfl)))
  have a := mC_eq (s := s) ψ n
  rw [m, uB_end, zero_mul, add_zero] at a
  have a' := (mul_eq_zero.1 a.symm).resolve_left (uA_ne hn le_rfl (Or.inr hn))
  have f := (ladK_rows (s := s) ψ n).1 ⟨le_rfl, by simp⟩
  rw [h, m, mul_zero, zero_add, Pi.zero_apply] at f
  have r := (mul_eq_zero.1 f.symm).resolve_left (hy _)
  have g := (ladK_rows (s := s) ψ (n - 1)).2.2.2 ⟨Nat.sub_le n 1, fun _ => ⟨by simp, fun _ => by
    change n - 1 < n; omega⟩⟩
  rw [h, Nat.sub_add_cancel hn, a', mul_zero, sub_zero, Pi.zero_apply] at g
  have P := (mul_eq_zero.1 (neg_eq_zero.1 g.symm)).resolve_left (mul_ne_zero hx (uB_ne (Or.inr (by omega))))
  ext j; fin_cases j
  · simpa [WC] using P
  · simpa [WC] using r

/-! ### Lemma H.2 -/

/-- `|det 𝖳|/‖𝖳‖` is the smaller singular value of `𝖳`, and a unit singular vector `v` for it exists. -/
theorem exists_singular (ho : Odd n) (s : Signs) :
    smin (TT n s) = |(TT n s).det| / opNorm (TT n s) ∧
    ∃ v : Fin 2 → ℝ, vnorm v = 1 ∧
      ((TT n s)ᵀ * TT n s) *ᵥ v = (|(TT n s).det| / opNorm (TT n s)) ^ 2 • v := by
  have h0 : TT n s ≠ 0 := fun h => det_TT_ne ho s (by rw [h]; exact det_zero)
  have h1 := smin_two h0
  refine ⟨h1, ?_⟩
  obtain ⟨v, hv, hv'⟩ := exists_smin (TT n s)
  exact ⟨v, hv, by rw [← h1]; exact hv'⟩

/-- `√2 (y_n + (n+2)/(8√(n(n+1)))) ≤ √3 (y_n + √n/4)` for `n ≥ 1`. -/
lemma const_le (hn : 1 ≤ n) : √2 * (yh n n + ((n : ℝ) + 2) / (8 * √((n : ℝ) * (n + 1)))) ≤
    √3 * (yh n n + √n / 4) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have hy : yh 1 1 = √2 / 2 := by
      rw [yh, show ((1 : ℕ) : ℝ) + 1 - (1 : ℕ) = 1 by push_cast; ring]
      push_cast
      rw [show (1 : ℝ) * (1 + 2 + 1) * 1 * (1 + 1) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2p : 0 < √(2 : ℝ) := by positivity
    have l2 : (7 : ℝ) / 5 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have l3 : (17 : ℝ) / 10 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have e : √2 * (√2 / 2 + (((1 : ℕ) : ℝ) + 2) / (8 * √(((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1)))) = 11 / 8 := by
      push_cast
      rw [show (1 : ℝ) * (1 + 1) = 2 by norm_num]
      field_simp
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    rw [hy, e]
    push_cast
    rw [Real.sqrt_one]
    nlinarith
  · have h1 := resid_const_le h
    have h2 : √(2 : ℝ) ≤ √3 := Real.sqrt_le_sqrt (by norm_num)
    have := yh_nonneg (n := n) n
    gcongr

/-- **Lemma H.2 (quasimode)**, for every odd `n` and all signs. Let `v` be a unit singular vector of `𝖳` for the smaller
singular value `|det 𝖳|/‖𝖳‖`. The vector `ψ` built from `W_0 = v` has a zero first chain, all equations of `𝖪 ψ = 0`
hold except the two at `L₊(n)` and `R₊(n)`, and it gives the bound on `s_min(𝖪)`. -/
theorem lemma_H2 (ho : Odd n) (s : Signs) {v : Fin 2 → ℝ} (hv : vnorm v = 1)
    (hsv : ((TT n s)ᵀ * TT n s) *ᵥ v = (|(TT n s).det| / opNorm (TT n s)) ^ 2 • v) :
    WC s (quasimode n s v) 0 = v ∧ WC s (quasimode n s v) (n - 1) = TT n s *ᵥ v ∧
    (∀ i, (Even i → UC s (quasimode n s v) i = 0) ∧ (Odd i → WC s (quasimode n s v) i = 0)) ∧
    (∀ p : Site n, p.1 ≠ (true, n, false) → p.1 ≠ (true, n, true) → (ladK n s *ᵥ quasimode n s v) p = 0) ∧
    vnorm (ladK n s *ᵥ quasimode n s v) ≤ √2 * (yh n n + ((n : ℝ) + 2) / (8 * √((n : ℝ) * (n + 1)))) *
      (|(TT n s).det| / opNorm (TT n s)) * vnorm (quasimode n s v) ∧
    smin (ladK n s) ≤ √3 * (yh n n + 1 / 4 * √n) * (|(TT n s).det| / opNorm (TT n s)) := by
  have hn := ho.pos
  set σ := |(TT n s).det| / opNorm (TT n s) with hσ
  have hσ0 : 0 ≤ σ := div_nonneg (abs_nonneg _) (opNorm_nonneg _)
  set κ := ((n : ℝ) + 2) / (8 * √((n : ℝ) * (n + 1))) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hy0 := yh_nonneg (n := n) n
  set ψ := quasimode n s v with hψ
  have hW : vnorm (TT n s *ᵥ v) = σ := by rw [vnorm_of_sing hσ0 hsv, hv, mul_one]
  have h2 := quasi_norm (n := n) (s := s) v hn
  rw [hv, ← hψ] at h2
  have hres : vnorm (ladK n s *ᵥ ψ) ≤ √2 * (yh n n + κ) * σ * vnorm ψ := by
    have h1 := quasi_resid (s := s) v ho
    have k0 := abs_le_vnorm (TT n s *ᵥ v) 0
    have k1 := abs_le_vnorm (TT n s *ᵥ v) 1
    rw [hW] at k0 k1
    calc vnorm (ladK n s *ᵥ ψ) ≤ yh n n * σ + κ * σ := h1.trans (by gcongr)
      _ = (yh n n + κ) * σ * 1 := by ring
      _ ≤ (yh n n + κ) * σ * (√2 * vnorm ψ) := by gcongr
      _ = _ := by ring
  refine ⟨quasi_W0 v hn, quasi_Wn v ho, fun i => ⟨fun h => ?_, fun h => ?_⟩, fun p h1 h2 => quasi_eqs v ho h1 h2 p.2,
    hres, ?_⟩
  · ext j; fin_cases j
    · simpa [UC] using quasi_m0 (s := s) v h
    · simpa [UC] using quasi_b0 (n := n) (s := s) v h
  · ext j; fin_cases j
    · simpa [WC] using quasi_P0 (s := s) v h
    · simpa [WC] using quasi_r0 (n := n) (s := s) v h
  · have hψ0 : 0 < vnorm ψ := by
      by_contra hc
      have : vnorm ψ = 0 := le_antisymm (not_lt.1 hc) (vnorm_nonneg _)
      rw [this, mul_zero] at h2
      linarith
    have h3 : smin (ladK n s) ≤ √2 * (yh n n + κ) * σ :=
      le_of_mul_le_mul_right ((smin_le _ ψ).trans hres) hψ0
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hσ0)
    rw [show 1 / 4 * √(n : ℝ) = √n / 4 by ring]
    exact const_le hn

/-- The bound in the proof of Lemma H.2, `√2` in place of `√3`. The paper's step `β₋(n-1) x²/y_n ≤ ¼√n` fails for `n = 1`
(`resid_const_one`); there `v = (0, 1)` gives the bound. -/
theorem lemma_H2_sqrt_two (ho : Odd n) (s : Signs) :
    smin (ladK n s) ≤ √2 * (yh n n + 1 / 4 * √n) * (|(TT n s).det| / opNorm (TT n s)) := by
  have hn := ho.pos
  obtain ⟨hs, v, hv, hsv⟩ := exists_singular ho s
  have hσ0 : 0 ≤ |(TT n s).det| / opNorm (TT n s) := div_nonneg (abs_nonneg _) (opNorm_nonneg _)
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    have h1 := quasi_resid (n := 1) (s := s) ![0, 1] (by decide)
    simp only [TT_one, one_mulVec, cons_val_zero, cons_val_one, abs_zero, abs_one, mul_zero, add_zero, mul_one] at h1
    have h2 : 1 ≤ vnorm (quasimode 1 s ![0, 1]) := by
      have h3 := congrFun (quasi_W0 (n := 1) (s := s) ![0, 1] le_rfl) 1
      have h4 : rC (quasimode 1 s ![0, 1]) 0 = 1 := h3
      rw [rC, comp_of_valid ⟨Nat.zero_le 1, by simp⟩] at h4
      have h5 := abs_le_vnorm (quasimode 1 s ![0, 1]) ⟨(true, 0, true), Nat.zero_le 1, by simp⟩
      rw [h4, abs_one] at h5
      exact h5
    have h3 : smin (ladK 1 s) ≤ yh 1 1 := by
      have := smin_le (ladK 1 s) (quasimode 1 s ![0, 1])
      nlinarith [smin_nonneg (ladK 1 s)]
    have h4 : |(TT 1 s).det| / opNorm (TT 1 s) = 1 := by
      have h := vnorm_of_sing hσ0 hsv
      rw [hv, mul_one] at h
      rw [← h, TT_one, one_mulVec, hv]
    rw [h4, mul_one]
    have h5 : 1 ≤ √(2 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
    have h6 := yh_nonneg (n := 1) 1
    have h7 : 0 ≤ 1 / 4 * √((1 : ℕ) : ℝ) := by positivity
    nlinarith
  · have h2 := quasi_norm (n := n) (s := s) v hn
    rw [hv] at h2
    have hψ0 : 0 < vnorm (quasimode n s v) := by
      by_contra hc
      have : vnorm (quasimode n s v) = 0 := le_antisymm (not_lt.1 hc) (vnorm_nonneg _)
      rw [this, mul_zero] at h2
      linarith
    refine (le_of_mul_le_mul_right ((smin_le _ _).trans (lemma_H2 ho s hv hsv).2.2.2.2.1) hψ0).trans ?_
    have := resid_const_le h
    rw [show 1 / 4 * √(n : ℝ) = √n / 4 by ring]
    gcongr

/-! ### Lemma H.3 -/

/-- **Lemma H.3 (determinant).** The first clause holds for every `i ≤ n - 2`, of any parity, and every `n`; the second
for odd `n ≥ 3`, where `𝖳 = 𝖳_rest N(0)`. -/
theorem lemma_H3 (s : Signs) :
    (∀ i, i + 2 ≤ n → |(NN n s i).det| ^ 2 = ((n : ℝ) + 3 + i) / (n + 5 + i)) ∧
    (3 ≤ n → Odd n → TT n s = Trest n s * NN n s 0 ∧
      |(Trest n s).det| = √(((n : ℝ) + 5) / (2 * n + 2)) ∧ √(((n : ℝ) + 5) / (2 * n + 2)) ≤ 1) :=
  ⟨fun _ hi => det_NN_sq hi, fun hn ho => ⟨TT_eq hn ho s, det_Trest hn ho s⟩⟩

/-- For `n = 1` the empty product `𝖳_rest` has determinant `1`, but `√((n+5)/(2n+2)) = √(3/2) > 1`. -/
theorem lemma_H3_one (s : Signs) :
    |(Trest 1 s).det| = 1 ∧ 1 < √((((1 : ℕ) : ℝ) + 5) / (2 * ((1 : ℕ) : ℝ) + 2)) := by
  constructor
  · rw [show Trest 1 s = 1 from rfl, det_one, abs_one]
  · rw [Real.lt_sqrt zero_le_one]; norm_num

/-! ### Lemma H.4 -/

/-- **Lemma H.4 (cone).** `y_j ≥ 3x` for every `n ≥ 5`; the cone is invariant under `N(i)` for `2 ≤ i ≤ n - 3`, of any
parity; the bound on `𝖳_rest` for odd `n ≥ 5`. -/
theorem lemma_H4 (hn : 5 ≤ n) (s : Signs) :
    (∀ j, 3 ≤ j → j ≤ n - 1 → 3 * xh n ≤ yh n j) ∧
    (∀ i, 2 ≤ i → i ≤ n - 3 → ∀ P r : ℝ, |P| ≤ 2 * |r| →
      |(NN n s i *ᵥ ![P, r]) 0| ≤ 2 * |(NN n s i *ᵥ ![P, r]) 1|) ∧
    (Odd n → Real.exp (-4) * ∏ j ∈ Icc 3 (n - 1), yh n j / xh n ≤ opNorm (Trest n s)) :=
  ⟨fun _ h3 hj => three_x_le h3 hj, fun i h2 hi P r h => cone_invariant h2 (by omega) (by simpa using h),
    fun ho => Trest_norm_ge hn ho s⟩

end VolumeGap.AppH

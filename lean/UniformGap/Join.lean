/-
"A Uniform Volume Gap at Equal Weights", Section 4.2, Lemma 4.1 (joining the two colours).
-/
import UniformGap.Multiplier
import UniformGap.FreeRow
import UniformGap.Scales
import UniformGap.JoinDual
import UniformGap.JoinWeight

namespace UniformGap

open VolumeGap Finset

/-! ### The steps of the proof -/

namespace JoinAux

variable {c : Spins}

/-- The minimiser: a vector on the sources with the equations of `𝒯` and the cost `64 C λ²`. -/
theorem exists_minimiser (hc : c.Pairing) {C : ℝ} (hC : 1 ≤ C) (hBP : 0 < c.BP)
    (hlow : c.LowerTest C) {lam : ℝ} {v e : ℤ × ℤ → ℝ} (he1 : ∑ p ∈ c.tgt, e p ^ 2 = 1)
    (hve : ∀ q ∈ c.tgt, √(c.Dsq q) * c.Z (fun p => √(c.Dsq p) * v p) q = lam * e q) :
    ∃ ψ : ℤ × ℤ → ℝ, (∀ p ∉ c.src, ψ p = 0) ∧
      (∀ i ∈ c.low, c.Z ψ i = c.Z (fun p => √(c.Dsq p) * v p) i) ∧
      ∑ j ∈ c.src, omg c j * ψ j ^ 2 ≤ 64 * C * lam ^ 2 := by
  classical
  obtain ⟨α, β, b, Bm, hs, hBm, h⟩ := hlow
  have hS := hc.S_pos
  have hlt : c.low ⊆ c.tgt := by unfold Spins.low; exact filter_subset _ _
  set r : ℤ × ℤ → ℝ := c.Z (fun p => √(c.Dsq p) * v p) with hr
  obtain ⟨ψ, h1, h2⟩ := weighted_min (ι := c.low) (κ := c.src)
    (fun i j => linkKernel c.linkX c.linkY i j) (ω := fun j => omg c j)
    (fun j => omg_pos hS hBP (src_sub j.2)) (fun i => r i) (c := 64 * C * lam ^ 2) (by positivity) (by
      intro φ
      set F : ℤ × ℤ → ℝ := fun p => if hp : p ∈ c.low then φ ⟨p, hp⟩ else 0 with hF
      have hF0 : ∀ p ∉ c.low, F p = 0 := fun p hp => dite_eq_right hp
      have hFφ : ∀ i : c.low, F i = φ i := fun i => by simp [hF]
      have e1 : ∑ i : c.low, φ i * r i = ∑ i ∈ c.low, F i * r i := by
        rw [← sum_coe_sort c.low]; exact sum_congr rfl fun i _ => by rw [hFφ]
      have e2 : ∑ j : c.src, (∑ i : c.low, linkKernel c.linkX c.linkY i j * φ i) ^ 2 / omg c j =
          ∑ j ∈ c.src, c.Z F j ^ 2 / omg c j := by
        rw [← sum_coe_sort c.src]
        refine sum_congr rfl fun j _ => ?_
        rw [Z_eq_sum hF0, ← sum_coe_sort c.low]
        congr 2
        exact sum_congr rfl fun i _ => by rw [hFφ, linkKernel_symm]
      rw [e1, e2]
      have hd := dual_bound hc hC hBP hs hBm h hF0
      have hcs := sum_mul_sq_le_sq_mul_sq c.low (fun i => F i / √(c.Dsq i)) (fun i => lam * e i)
      have p1 : ∀ i ∈ c.low, 0 < c.Dsq i := fun i hi => Dsq_pos hS (tgt_sub (hlt hi))
      have c1 : ∑ i ∈ c.low, F i / √(c.Dsq i) * (lam * e i) = ∑ i ∈ c.low, F i * r i :=
        sum_congr rfl fun i hi => by
          have := (Real.sqrt_pos.2 (p1 i hi)).ne'
          rw [← hve i (hlt hi)]; field_simp
      have c2 : ∑ i ∈ c.low, (F i / √(c.Dsq i)) ^ 2 = ∑ i ∈ c.low, F i ^ 2 / c.Dsq i :=
        sum_congr rfl fun i hi => by rw [div_pow, Real.sq_sqrt (p1 i hi).le]
      have c3 : ∑ i ∈ c.low, (lam * e i) ^ 2 ≤ lam ^ 2 := by
        simp_rw [mul_pow]
        rw [← mul_sum]
        have : ∑ i ∈ c.low, e i ^ 2 ≤ 1 := by
          rw [← he1]; exact sum_le_sum_of_subset_of_nonneg hlt fun _ _ _ => sq_nonneg _
        nlinarith [sq_nonneg lam]
      rw [c1, c2] at hcs
      refine hcs.trans ((mul_le_mul hd c3 (sum_nonneg fun _ _ => sq_nonneg _) ?_).trans
        (le_of_eq (by ring)))
      exact (sum_nonneg fun i hi => div_nonneg (sq_nonneg _) (p1 i hi).le).trans hd)
  set Ψ : ℤ × ℤ → ℝ := fun p => if hp : p ∈ c.src then ψ ⟨p, hp⟩ else 0 with hΨ
  have hΨ0 : ∀ p ∉ c.src, Ψ p = 0 := fun p hp => dite_eq_right hp
  have hΨψ : ∀ j : c.src, Ψ j = ψ j := fun j => by simp [hΨ]
  refine ⟨Ψ, hΨ0, fun i hi => ?_, ?_⟩
  · rw [← h1 ⟨i, hi⟩, Z_eq_sum hΨ0, ← sum_coe_sort c.src]
    exact sum_congr rfl fun j _ => by rw [hΨψ]
  · refine le_trans (le_of_eq ?_) h2
    rw [← sum_coe_sort c.src]
    exact sum_congr rfl fun j _ => by rw [hΨψ]

/-- The norm of a vector that differs from the unit singular vector by a zero mode is at least one. -/
theorem one_le_norm {lam : ℝ} (hlam : 0 < lam) {v e ζ : ℤ × ℤ → ℝ} (hv : ∀ p ∉ c.src, v p = 0)
    (he : ∀ p ∉ c.tgt, e p = 0) (hζ : ∀ p ∉ c.src, ζ p = 0) (hv1 : ∑ p ∈ c.src, v p ^ 2 = 1)
    (hev : ∀ p ∈ c.src, √(c.Dsq p) * c.Z (fun q => √(c.Dsq q) * e q) p = lam * v p)
    (hker : ∀ q ∈ c.tgt, c.Z (fun p => √(c.Dsq p) * (ζ p - v p)) q = 0) :
    1 ≤ ∑ p ∈ c.src, ζ p ^ 2 := by
  have h1 := Z_symm (c := c) (A := c.tgt) (B := c.src) (f := fun q => √(c.Dsq q) * e q)
    (g := fun p => √(c.Dsq p) * (ζ p - v p)) (fun p hp => by simp only [he p hp, mul_zero])
    (fun p hp => by simp only [hζ p hp, hv p hp, sub_zero, mul_zero])
  rw [sum_eq_zero fun q hq => by rw [hker q hq, mul_zero]] at h1
  have h2 : ∑ p ∈ c.src, c.Z (fun q => √(c.Dsq q) * e q) p * (√(c.Dsq p) * (ζ p - v p)) =
      lam * (∑ p ∈ c.src, v p * ζ p - 1) := by
    rw [← hv1, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun p hp => by linear_combination (ζ p - v p) * hev p hp
  have h3 : ∑ p ∈ c.src, v p * ζ p = 1 := by
    have := (mul_eq_zero.1 (h2.symm.trans h1.symm)).resolve_left hlam.ne'
    linarith
  have := sum_mul_sq_le_sq_mul_sq c.src v ζ
  rw [h3, hv1] at this
  linarith

/-- The last step of the proof: `1 ≤ 64 C λ² + 50 g λ`. -/
theorem final_step {C BK BP lam Θ : ℝ} (hC : 1 ≤ C) (hBK : 14 ≤ BK) (hBP : 0 < BP) (hlam : 0 < lam)
    (hΘ : 1 ≤ Θ)
    (h : 1 / 2 * BP * (Θ ^ 2 - 64 * C * lam ^ 2) ≤ (24 * BK * lam + 4 * Real.pi * lam ^ 2) * Θ) :
    1 / (50 * (BK / BP) + 8 * √C) ≤ lam := by
  have hg : 0 < BK / BP := by positivity
  have hsC : 1 ≤ √C := Real.one_le_sqrt.2 hC
  rw [div_le_iff₀ (by positivity)]
  by_cases hbig : 1 ≤ 8 * √C * lam
  · nlinarith [mul_pos hlam hg]
  push Not at hbig
  have hl1 : lam ≤ 1 := by nlinarith
  have hπ := Real.pi_lt_four
  have hπ2 : Real.pi < 3.15 := Real.pi_lt_d2
  have h64 : 64 * C * lam ^ 2 ≤ 8 * √C * lam := by
    have : 64 * C * lam ^ 2 = (8 * √C * lam) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [this]; nlinarith [mul_pos (by positivity : (0 : ℝ) < 8 * √C) hlam]
  have h4 : 24 * BK * lam + 4 * Real.pi * lam ^ 2 ≤ 25 * BK * lam := by
    have : Real.pi * lam ^ 2 ≤ 3.15 * lam := by
      have := mul_le_mul hπ2.le (show lam ^ 2 ≤ lam by nlinarith) (sq_nonneg _) (by norm_num)
      exact this
    nlinarith
  have h5 : 1 / 2 * BP * (Θ ^ 2 - 64 * C * lam ^ 2) ≤ 25 * BK * lam * Θ :=
    h.trans (mul_le_mul_of_nonneg_right h4 (by linarith))
  have h6 : Θ ^ 2 - 64 * C * lam ^ 2 ≤ 50 * (BK / BP) * lam * Θ := by
    have e : 50 * (BK / BP) * lam * Θ = 25 * BK * lam * Θ / (1 / 2 * BP) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]; linarith
  have h7 : Θ ^ 2 * 1 ≤ Θ ^ 2 * (64 * C * lam ^ 2 + 50 * (BK / BP) * lam) := by
    have a1 : 64 * C * lam ^ 2 ≤ Θ ^ 2 * (64 * C * lam ^ 2) :=
      le_mul_of_one_le_left (by positivity) (by nlinarith)
    have a2 : 50 * (BK / BP) * lam * Θ ≤ Θ ^ 2 * (50 * (BK / BP) * lam) := by
      have : 0 ≤ 50 * (BK / BP) * lam := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (show Θ ≤ Θ ^ 2 by nlinarith) this]
    linarith
  have h8 := le_of_mul_le_mul_left h7 (by positivity)
  linarith

end JoinAux

open JoinAux

/-! ### FROZEN statements -/

/-- **Lemma 4.1.** The source side is given by the coefficients of Section 5 with the bound `B₊`; the
lower side is the test (20) with the constant `C`. Then every positive singular value of `𝒜`, that
is every nonzero eigenvalue modulus of `4T`, is at least `1 / (50 g + 8 √C)` with `g = BK/B₊`. -/
theorem join {c : Spins} (hc : c.Pairing) {C : ℝ} (hC : 1 ≤ C) (hs : c.SrcSigns c.alphaP c.betaP)
    {τ : ℝ} (hτ : |τ| ≤ 2)
    (hcoef : ∀ q ∈ c.tgt, |c.alphaP (eu q) - τ * c.fU (eu q)| + |c.betaP (ed q)| ≤ 6 * c.K)
    (hBP : 0 < c.BP) (hup : ∀ p ∈ c.src, c.P ≤ ez p → c.BP ≤ c.rho p * c.WP p)
    (hlow : c.LowerTest C) :
    GapAtLeast (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅) (1 / (50 * (c.B * c.K / c.BP) + 8 * √C)) := by
  classical
  have hS := hc.S_pos
  have h2 : Even (c.a₂ + c.a₃) := by
    have := hc.mod₂; exact Nat.even_iff.2 (by omega)
  have hDpos : ∀ p ∈ c.src, 0 < c.Dsq p := fun p hp => JoinAux.Dsq_pos hS (src_sub hp)
  obtain ⟨hB4, hm1, hn1, ha5, -, hJ, -⟩ := pairing_basic hc
  have hb1 : 1 ≤ c.b := by
    unfold Spins.b
    linarith [(Nat.cast_nonneg c.a₄ : (0 : ℝ) ≤ c.a₄),
      (Nat.cast_nonneg c.a₅ : (0 : ℝ) ≤ c.a₅)]
  have hr1 := (root_spec (a := c.a) (m := c.m) ?_).1
  have hr2 := (root_spec (a := c.b) (m := c.n) ?_).1
  rotate_left
  · exact mul_nonneg (by nlinarith) (by nlinarith)
  · exact mul_nonneg (by nlinarith) (by nlinarith)
  have hBK : 14 ≤ c.B * c.K := by
    have : 7 / 2 ≤ c.K := by unfold Spins.K Spins.H Spins.P Spins.Q; linarith
    nlinarith
  intro μ hμ hμ0
  obtain ⟨v, e, hv, he, hv1, he1, hve, hev⟩ := exists_singular_pair hμ0 hμ
  set lam := |μ| with hlamdef
  have hlam : 0 < lam := abs_pos.2 hμ0
  obtain ⟨ψ₀, hψ₀, hψ₁, hψ₂⟩ := exists_minimiser hc hC hBP hlow he1 hve
  obtain ⟨ψ, hψ, hψZ, hψe⟩ := extend_below_cut hc hψ₀
    (w := fun p => √(c.Dsq p) * v p) (fun p hp => by simp only [hv p hp, mul_zero]) hψ₁
  set ζ : ℤ × ℤ → ℝ := fun p => ψ p / √(c.Dsq p) with hζdef
  have hζ : ∀ p ∉ c.src, ζ p = 0 := fun p hp => by simp only [hζdef, hψ p hp, zero_div]
  have hDζ : ∀ p, √(c.Dsq p) * ζ p = ψ p := fun p => by
    by_cases hp : p ∈ c.src
    · have := (Real.sqrt_pos.2 (hDpos p hp)).ne'
      simp only [hζdef]; field_simp
    · rw [hζ p hp, hψ p hp, mul_zero]
  have hker : ∀ q ∈ c.tgt, c.Z (fun p => √(c.Dsq p) * (ζ p - v p)) q = 0 := fun q hq => by
    have e : (fun p => √(c.Dsq p) * (ζ p - v p)) = fun p => ψ p - √(c.Dsq p) * v p :=
      funext fun p => by rw [mul_sub, hDζ]
    rw [e, Z_sub, hψZ q hq, sub_self]
  have hΘ := one_le_norm hlam hv he hζ hv1 hev hker
  have hup1 := comm_src c hS h2 hs hcoef (by linarith : 0 ≤ 2 * c.B) (fun φ hφ => Z_norm_le hc hφ)
    hlam hv he hζ hv1 he1 hve hev hker
  set T := ∑ p ∈ c.src, ζ p ^ 2 with hT
  -- the lower bound of the weight
  have hlow1 : 1 / 2 * c.BP * (T - 64 * C * lam ^ 2) ≤
      ∑ p ∈ c.src, c.W c.alphaP c.betaP p * (c.Dsq p * ζ p ^ 2) := by
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hψ₂ T) (by positivity)) ?_
    rw [hT, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun p hp => ?_
    change _ ≤ c.WP p * _
    have hD := hDpos p hp
    have hω := omg_pos hS hBP (src_sub hp)
    by_cases hz : c.P ≤ ez p
    · have h3 := hup p hp hz
      have h4 := (diag_bounds c hS (src_sub hp)).1
      have hρ := JoinAux.rho_pos (src_sub hp)
      have hW : 0 < c.WP p := (mul_pos_iff_of_pos_left hρ).1 (hBP.trans_le h3)
      have h5 : 1 / 2 * c.BP ≤ c.WP p * c.Dsq p := by nlinarith [mul_le_mul_of_nonneg_right h4 hW.le]
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg (ζ p))
      have h7 : 0 ≤ 1 / 2 * c.BP * (omg c p * ψ₀ p ^ 2) := by positivity
      linarith
    · have h3 : ψ₀ p = ψ p := (hψe p (by push Not at hz; linarith)).symm
      have h4 : ψ p ^ 2 = c.Dsq p * ζ p ^ 2 := by rw [← hDζ p, mul_pow, Real.sq_sqrt hD.le]
      rw [h3, h4]
      have h5 : 1 / 2 * c.BP * (ζ p ^ 2 - omg c p * (c.Dsq p * ζ p ^ 2)) =
          -max 0 (-c.WP p) * (c.Dsq p * ζ p ^ 2) := by
        unfold omg; field_simp; ring
      rw [h5]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith [le_max_right 0 (-c.WP p)]
  have hΘ1 : 1 ≤ √T := Real.one_le_sqrt.2 hΘ
  refine final_step hC hBK hBP hlam hΘ1 ?_
  rw [Real.sq_sqrt (by linarith)]
  refine (hlow1.trans hup1).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have := mul_le_mul_of_nonneg_right hτ (mul_nonneg Real.pi_pos.le (sq_nonneg lam))
  linarith

end UniformGap

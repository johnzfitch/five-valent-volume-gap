/-
"Square-root growth for four outer spins of bounded diameter", Section 7: the total variation of the mixed
differences on a band, and the rounding of the corners to a mesh.
-/
import SquareRootGrowth.DiamCell

namespace SquareRootGrowth.Diam

open Finset UniformGap

lemma sum_zz (j n : ℕ) : ∑ x ∈ range n, zz (j + x) ≤ 2 / ((j : ℝ) + 1) := by
  suffices h : ∑ x ∈ range n, zz (j + x) ≤ 2 / ((j : ℝ) + 1) - 2 / ((j : ℝ) + n + 1) by
    have : 0 ≤ 2 / ((j : ℝ) + n + 1) := by positivity
    linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hy : (1 : ℝ) ≤ (j : ℝ) + n + 1 := by have : (0 : ℝ) ≤ (j : ℝ) + n := by positivity
                                              linarith
    have h1 : zz (j + n) ≤ 2 / ((j : ℝ) + n + 1) - 2 / ((j : ℝ) + (n + 1 : ℕ) + 1) := by
      unfold zz; push_cast
      generalize hg : (j : ℝ) + n + 1 = y at *
      rw [show 1 + ((j : ℝ) + n) = y by linarith, show (j : ℝ) + (n + 1) + 1 = y + 1 by linarith,
        div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- `x ^ (1/8)` in the form used here. -/
lemma root_step {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (h : y ^ 8 = x ^ 8 + 1) (hy : 0 < y) : y / y ^ 8 ≤ 8 * (y - x) := by
  have h1 : y ^ 8 - x ^ 8 ≤ (y - x) * (8 * y ^ 7) := by
    have e : y ^ 8 - x ^ 8 = (y - x) * (y ^ 7 + y ^ 6 * x + y ^ 5 * x ^ 2 + y ^ 4 * x ^ 3 + y ^ 3 * x ^ 4 + y ^ 2 * x ^ 5 +
      y * x ^ 6 + x ^ 7) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have p : ∀ a b : ℕ, a + b = 7 → y ^ a * x ^ b ≤ y ^ 7 := fun a b hab => by
      rw [← hab, pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy b) (by positivity)
    have p6 := p 6 1 rfl; have p5 := p 5 2 rfl; have p4 := p 4 3 rfl; have p3 := p 3 4 rfl
    have p2 := p 2 5 rfl; have p1 := p 1 6 rfl; have p0 := p 0 7 rfl
    simp only [pow_one, pow_zero, one_mul] at p6 p1 p0
    linarith
  rw [div_le_iff₀ (by positivity)]
  have h2 : y * (y ^ 8 - x ^ 8) ≤ y * ((y - x) * (8 * y ^ 7)) := mul_le_mul_of_nonneg_left h1 hy.le
  have h3 : y ^ 8 - x ^ 8 = 1 := by linarith
  rw [h3] at h2
  calc y = y * 1 := by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-- The size `((j + 1) / K) ^ (1/8)` of the entries in the row `j + 1`. -/
noncomputable def rr (κ : ℝ) (j : ℕ) : ℝ := ((j : ℝ) / κ) ^ (1 / 8 : ℝ)

lemma rr_nonneg {κ : ℝ} (hκ : 0 < κ) (j : ℕ) : 0 ≤ rr κ j := by unfold rr; positivity

lemma rr_mono {κ : ℝ} (hκ : 0 < κ) {i j : ℕ} (h : i ≤ j) : rr κ i ≤ rr κ j := by
  have : (i : ℝ) ≤ j := by exact_mod_cast h
  unfold rr; exact Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)

lemma rr_pow {κ : ℝ} (hκ : 0 < κ) (j : ℕ) : rr κ j ^ 8 = j / κ := by
  unfold rr; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

lemma rr_le {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) {I : ℕ} (h : (I : ℝ) ≤ (R + 1) * κ) : rr κ I ≤ R + 1 := by
  have h1 : (I : ℝ) / κ ≤ R + 1 := by rw [div_le_iff₀ hκ]; exact h
  calc rr κ I ≤ (R + 1) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ ≤ (R + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = R + 1 := Real.rpow_one _

lemma sum_rr {κ : ℝ} (hκ : 0 < κ) (I : ℕ) : ∑ j ∈ range I, rr κ (j + 1) / ((j : ℝ) + 1) ≤ 8 * rr κ I := by
  induction I with
  | zero => simp [rr]
  | succ I ih =>
    rw [sum_range_succ]
    obtain ⟨θ, hθ, hθ8⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ^ 8 = κ := ⟨κ ^ (1 / 8 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; norm_num⟩
    have hy : 0 < rr κ (I + 1) := by unfold rr; positivity
    have e1 : (θ * rr κ (I + 1)) ^ 8 = (I : ℝ) + 1 := by rw [mul_pow, hθ8, rr_pow hκ]; push_cast; field_simp
    have e0 : (θ * rr κ I) ^ 8 = I := by rw [mul_pow, hθ8, rr_pow hκ]; field_simp
    have h := root_step (x := θ * rr κ I) (y := θ * rr κ (I + 1)) (mul_nonneg hθ.le (rr_nonneg hκ _))
      (mul_le_mul_of_nonneg_left (rr_mono hκ (by omega)) hθ.le) (by rw [e0, e1]) (by positivity)
    rw [e1] at h
    have h2 : θ * (rr κ (I + 1) / ((I : ℝ) + 1)) ≤ θ * (8 * (rr κ (I + 1) - rr κ I)) := by
      calc _ = θ * rr κ (I + 1) / ((I : ℝ) + 1) := by ring
        _ ≤ _ := h
        _ = _ := by ring
    have h3 := le_of_mul_le_mul_left h2 hθ
    linarith

/-- The constant of the total variation. -/
noncomputable def vc (D : ℕ) (Γ R : ℝ) : ℝ :=
  1280 * ((D : ℝ) + 1) ^ 2 * (R + 1) + 4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) * (R + 1) ^ 2

lemma LL_le (c : Spins) : (LL c.S : ℝ) ≤ kap c := by
  have : 2 * LL c.S ≤ c.S + 1 := by unfold LL; omega
  have : 2 * (LL c.S : ℝ) ≤ c.S + 1 := by exact_mod_cast this
  unfold kap; linarith

lemma inv_S {c : Spins} (hS : 1 ≤ c.S) : 1 / (c.S : ℝ) ≤ 1 / kap c := by
  have : (1 : ℝ) ≤ c.S := by exact_mod_cast hS
  exact one_div_le_one_div_of_le (kap_pos c) (by unfold kap; linarith)

/-- **The total variation** of the mixed differences on the band. -/
theorem var_le {c : Spins} {D : ℕ} {Γ R H : ℝ} {I : ℕ} (h : Far D Γ R c I) {w : ℕ → ℕ → ℝ} (hw : OnNds c w)
    (hH : BandB c w (R + 1) H) (hH0 : 0 ≤ H) :
    ∑ j ∈ range I, ∑ m ∈ range (LL c.S), |mix w j m| ≤ 8 * (R + 1) * et c w + vc D Γ R * H := by
  have hκ := kap_pos c
  have hR := h.R0
  have hI := h.I_le
  have hb0 : 0 < c.b := by have := h.cap; have : (0 : ℝ) ≤ D := Nat.cast_nonneg D; nlinarith
  have hS := h.win.fit.pos
  have hΓ : 0 < Γ := pos_of_mul_pos_left ((by positivity : 0 < kap c ^ 2).trans_le h.win.lo) hb0.le
  set κ := kap c with hκd
  set Q : ℝ := 4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hcell : ∀ j ∈ range I, ∀ m ∈ range (LL c.S), |mix w j m| ≤
      2 / c.b * (if (j, m) ∈ cls c then |czZ c w j m| else 0) + H * rr κ (j + 1) *
        (40 * ((D : ℝ) + 1) ^ 2 * (zz (j + m) + zz (j + (LL c.S - 1 - m))) + Q / κ ^ 2) := by
    intro j hj m hm
    refine mix_cell h hw (mem_range.1 hj) (mem_range.1 hm) fun i l hi => ?_
    have h1 : (i : ℝ) ≤ (R + 1) * κ := le_trans (by exact_mod_cast hi.trans (mem_range.1 hj)) hI
    exact (hH i l h1).trans (mul_le_mul_of_nonneg_left (rr_mono hκ hi) hH0)
  refine (sum_le_sum fun j hj => sum_le_sum (hcell j hj)).trans ?_
  simp_rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · -- the force
    simp_rw [← mul_sum]
    rw [← sum_product (s := range I) (t := range (LL c.S)) (f := fun p => if p ∈ cls c then |czZ c w p.1 p.2| else 0)]
    set X := range I ×ˢ range (LL c.S) with hX
    set F := ∑ p ∈ X, if p ∈ cls c then |czZ c w p.1 p.2| else 0 with hF
    have hF0 : 0 ≤ F := sum_nonneg fun p _ => by split_ifs <;> positivity
    have h1 : F ^ 2 ≤ (∑ p ∈ X, 1 / Do c.S p.1 p.2) * forceD c w := by
      have h2 := sum_mul_sq_le_sq_mul_sq X (fun p => 1 / √(Do c.S p.1 p.2))
        (fun p => if p ∈ cls c then √(Do c.S p.1 p.2) * |czZ c w p.1 p.2| else 0)
      have e1 : ∑ p ∈ X, 1 / √(Do c.S p.1 p.2) * (if p ∈ cls c then √(Do c.S p.1 p.2) * |czZ c w p.1 p.2| else 0) = F := by
        refine sum_congr rfl fun p _ => ?_
        have : 0 < √(Do c.S p.1 p.2) := Real.sqrt_pos.2 (Do_pos _ _ _)
        split_ifs
        · field_simp
        · simp
      have e2 : ∑ p ∈ X, (1 / √(Do c.S p.1 p.2)) ^ 2 = ∑ p ∈ X, 1 / Do c.S p.1 p.2 :=
        sum_congr rfl fun p _ => by rw [div_pow, Real.sq_sqrt (Do_pos _ _ _).le, one_pow]
      have e3 : ∑ p ∈ X, (if p ∈ cls c then √(Do c.S p.1 p.2) * |czZ c w p.1 p.2| else 0) ^ 2 ≤ forceD c w := by
        calc _ = ∑ p ∈ X, if p ∈ cls c then Do c.S p.1 p.2 * czZ c w p.1 p.2 ^ 2 else 0 := by
              refine sum_congr rfl fun p _ => ?_
              split_ifs
              · rw [mul_pow, Real.sq_sqrt (Do_pos _ _ _).le, sq_abs]
              · simp
          _ = ∑ p ∈ X with p ∈ cls c, Do c.S p.1 p.2 * czZ c w p.1 p.2 ^ 2 := (sum_filter _ _).symm
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.1 hp).2) fun p _ _ =>
              mul_nonneg (Do_pos _ _ _).le (sq_nonneg _)
      rw [e1, e2] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left e3 (sum_nonneg fun p _ => (one_div_pos.2 (Do_pos _ _ _)).le))
    have h3 : ∑ p ∈ X, 1 / Do c.S p.1 p.2 ≤ 16 * (R + 1) := by
      rw [hX, sum_product]
      refine (sum_le_sum fun j _ => sum_le_sum fun m hm => inv_Do hS (mem_range.1 hm)).trans ?_
      refine (sum_maj (range I) (range (LL c.S)) subset_rfl).trans ?_
      rw [card_range, card_range]
      have g1 : √(I : ℝ) ≤ (R + 1) * √κ := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hκ.le]
        nlinarith [mul_nonneg hR hκ.le, mul_nonneg (mul_nonneg hR hR) hκ.le]
      have g2 : √(LL c.S : ℝ) ≤ √κ := Real.sqrt_le_sqrt (LL_le c)
      have g3 := inv_S hS
      calc 16 / (c.S : ℝ) * (√(I : ℝ) * √(LL c.S : ℝ)) = 16 * (1 / (c.S : ℝ)) * (√(I : ℝ) * √(LL c.S : ℝ)) := by ring
        _ ≤ 16 * (1 / κ) * ((R + 1) * √κ * √κ) := by gcongr
        _ = 16 * (R + 1) * (√κ * √κ / κ) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hκ.le, div_self hκ.ne', mul_one]
    have h4 : F ≤ 4 * (R + 1) * √(forceD c w) := by
      have hf : 0 ≤ forceD c w := sum_nonneg fun p _ => mul_nonneg (Do_pos _ _ _).le (sq_nonneg _)
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt hf]
      refine h1.trans (mul_le_mul_of_nonneg_right (h3.trans ?_) hf)
      nlinarith
    unfold et
    calc 2 / c.b * F ≤ 2 / c.b * (4 * (R + 1) * √(forceD c w)) := by gcongr
      _ = _ := by ring
  · have hL := LL_le c
    have h1 : ∀ j ∈ range I, ∑ m ∈ range (LL c.S), H * rr κ (j + 1) *
        (40 * ((D : ℝ) + 1) ^ 2 * (zz (j + m) + zz (j + (LL c.S - 1 - m))) + Q / κ ^ 2) ≤
        H * (160 * ((D : ℝ) + 1) ^ 2 * (rr κ (j + 1) / ((j : ℝ) + 1)) + (R + 1) * Q / κ) := by
      intro j hj
      have hρ := rr_nonneg hκ (j + 1)
      have hρ1 : rr κ (j + 1) ≤ R + 1 := rr_le hκ hR (le_trans (by exact_mod_cast mem_range.1 hj) hI)
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      have z1 := sum_zz j (LL c.S)
      have z2 : ∑ m ∈ range (LL c.S), zz (j + (LL c.S - 1 - m)) ≤ 2 / ((j : ℝ) + 1) := by
        rw [sum_range_reflect (fun m => zz (j + m))]; exact z1
      have e : (LL c.S : ℝ) * (Q / κ ^ 2) ≤ Q / κ := by
        calc (LL c.S : ℝ) * (Q / κ ^ 2) ≤ κ * (Q / κ ^ 2) := by gcongr
          _ = _ := by field_simp
      calc H * rr κ (j + 1) * (40 * ((D : ℝ) + 1) ^ 2 * (∑ m ∈ range (LL c.S), zz (j + m) +
              ∑ m ∈ range (LL c.S), zz (j + (LL c.S - 1 - m))) + (LL c.S : ℝ) * (Q / κ ^ 2))
          ≤ H * rr κ (j + 1) * (40 * ((D : ℝ) + 1) ^ 2 * (2 / ((j : ℝ) + 1) + 2 / ((j : ℝ) + 1)) + Q / κ) := by gcongr
        _ = H * (160 * ((D : ℝ) + 1) ^ 2 * (rr κ (j + 1) / ((j : ℝ) + 1)) + rr κ (j + 1) * (Q / κ)) := by ring
        _ ≤ H * (160 * ((D : ℝ) + 1) ^ 2 * (rr κ (j + 1) / ((j : ℝ) + 1)) + (R + 1) * (Q / κ)) := by gcongr
        _ = _ := by ring
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have h2 := sum_rr hκ I
    have h3 := rr_le hκ hR hI
    have h4 : (I : ℝ) * ((R + 1) * Q / κ) ≤ Q * (R + 1) ^ 2 := by
      calc (I : ℝ) * ((R + 1) * Q / κ) ≤ (R + 1) * κ * ((R + 1) * Q / κ) := by gcongr
        _ = _ := by field_simp
    have h5 : 160 * ((D : ℝ) + 1) ^ 2 * ∑ j ∈ range I, rr κ (j + 1) / ((j : ℝ) + 1) ≤
        160 * ((D : ℝ) + 1) ^ 2 * (8 * (R + 1)) := by gcongr; linarith
    calc _ ≤ H * (160 * ((D : ℝ) + 1) ^ 2 * (8 * (R + 1)) + Q * (R + 1) ^ 2) := by gcongr
      _ = _ := by rw [hQ]; unfold vc; ring

end SquareRootGrowth.Diam

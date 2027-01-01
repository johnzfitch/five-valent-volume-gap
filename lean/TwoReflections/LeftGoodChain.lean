/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: the families of solutions for all patterns, by the steps of `LeftGood.lean`.
-/
import TwoReflections.LeftGood

namespace TwoReflections.Left

open Complex

variable {S : ℕ} {m dn i k u v : ℤ} {G : ℂ → Fun} {P : ℝ}

lemma moment_div {g h : Fun} {s c : ℂ} (H : ∀ i, g i k = c * h i k) : moment s g k = c * moment s h k := by
  rw [moment, moment, ← smul_eq_mul, smul_finsum]
  exact finsum_congr fun i => by rw [H, smul_eq_mul]; ring

/-- One shift. -/
theorem fm_shift (hS : 0 < S) (hm : m + 1 ≤ 0) (hpar : (dn - S) % 2 = 0) (h : Fam S m dn G) (hF : FM S m dn P G) :
    ∃ G', Fam S (m + 1) (dn + 2) G' ∧ FM S (m + 1) (dn + 2) P G' := by
  obtain ⟨G', h', d1, d2⟩ := fam_shift hS hm hpar h
  refine ⟨G', h', fun u' v k' R' => ?_⟩
  obtain ⟨u, v₀, k, R⟩ := row_exists (S := S) (m := m) hpar
  obtain rfl : u' = u + 2 := by have := R.hu; have := R'.hu; omega
  obtain rfl : v₀ = v := by have := R.hv; have := R'.hv; omega
  obtain ⟨b, c₀, hc₀, H⟩ := hF u v₀ k R
  obtain ⟨c, hc, F⟩ := first_step hS hpar hm R R'
  obtain ⟨c₁, hc₁, Q⟩ := stepQ_low hS u
  have L : ∀ x, IsLeft S m dn S x (G x) := fun x => ⟨h.supp x, h.eqM x, h.eqC x⟩
  have hs1 : ∀ {s : ℂ}, (s = 1 ∨ s = -1) → s * s = 1 := by rintro s (rfl | rfl) <;> norm_num
  have cross : (2 * m + dn + 2 = S ∨ 2 * m + dn + 2 = -(S : ℤ)) ↔ (u + 1 = S ∨ u = -1) := by have := R.hu; omega
  by_cases hx : u + 1 = S ∨ u = -1
  · refine ⟨fun p => c * b p / (p * I), ‖c‖ * c₁ * c₀, by positivity, fun p hp hpP s hs => ?_⟩
    have hx0 : (p : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hp.ne') I_ne_zero
    have hy := yv_im (S := S) hs hp
    obtain ⟨e, l⟩ := H p hp hpP s hs
    have M : p * I * moment s (G' (p * I)) k' = c * stepQ S u (yv S s p) * moment s (G (p * I)) k := by
      rw [← moment_div (g := shiftF S m dn G (p * I)) fun i => d1 (cross.2 hx) (p * I) i k']
      exact F (p * I) (G (p * I)) s (hs1 hs) (L _)
    constructor
    · refine mul_left_cancel₀ (mul_ne_zero hx0 (pairGamma_ne hy (S / 2) u)) ?_
      have g := stepQ_gamma (S := S) u hy
      set a1 := pairGamma (S / 2) u (yv S s p)
      set a2 := pairGamma (S / 2) v₀ (yv S s p)
      set a3 := pairGamma (S / 2) ((u + 2 : ℤ) : ℝ) (yv S s p)
      set a4 := pairGamma (S / 2) (-|(u : ℝ)|) (yv S s p)
      set a5 := pairGamma (S / 2) (-|((u + 2 : ℤ) : ℝ)|) (yv S s p)
      set a6 := pairGamma (S / 2) (-|(v₀ : ℝ)|) (yv S s p)
      have hb : c * b p / (p * I) * (p * I) = c * b p := div_mul_cancel₀ _ hx0
      linear_combination a1 * a3 * a2 * M + c * stepQ S u (yv S s p) * a3 * e + c * s ^ ((S + S % 2) / 2) * b p * a6 * g - s ^ ((S + S % 2) / 2) * a1 * a5 * a6 * hb
    · have n := congrArg norm M
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hp] at n
      have q := (Q p s hp hs).1 hx
      have := mul_le_mul q l hc₀.le (norm_nonneg _)
      refine le_of_mul_le_mul_left ?_ hp
      rw [n]
      nlinarith [norm_nonneg c, mul_le_mul_of_nonneg_left this (norm_nonneg c)]
  · refine ⟨fun p => c * b p, ‖c‖ * c₁ * c₀, by positivity, fun p hp hpP s hs => ?_⟩
    have hy := yv_im (S := S) hs hp
    obtain ⟨e, l⟩ := H p hp hpP s hs
    have M : moment s (G' (p * I)) k' = c * stepQ S u (yv S s p) * moment s (G (p * I)) k := by
      have : moment s (shiftF S m dn G (p * I)) k' = moment s (G' (p * I)) k' := finsum_congr fun i => by rw [d2 (fun h => hx (cross.1 h)) (p * I) i k']
      rw [← this]
      exact F (p * I) (G (p * I)) s (hs1 hs) (L _)
    constructor
    · refine mul_left_cancel₀ (pairGamma_ne hy (S / 2) u) ?_
      have g := stepQ_gamma (S := S) u hy
      set a1 := pairGamma (S / 2) u (yv S s p)
      set a2 := pairGamma (S / 2) v₀ (yv S s p)
      set a3 := pairGamma (S / 2) ((u + 2 : ℤ) : ℝ) (yv S s p)
      set a4 := pairGamma (S / 2) (-|(u : ℝ)|) (yv S s p)
      set a5 := pairGamma (S / 2) (-|((u + 2 : ℤ) : ℝ)|) (yv S s p)
      set a6 := pairGamma (S / 2) (-|(v₀ : ℝ)|) (yv S s p)
      linear_combination a1 * a3 * a2 * M + c * stepQ S u (yv S s p) * a3 * e + c * s ^ ((S + S % 2) / 2) * b p * a6 * g
    · rw [M, norm_mul, norm_mul]
      have q := (Q p s hp hs).2 hx
      have := mul_le_mul q l hc₀.le (norm_nonneg _)
      nlinarith [norm_nonneg c, mul_le_mul_of_nonneg_left this (norm_nonneg c)]

/-- The change of the sign of `n`. -/
theorem fm_flip (hm : m ≤ 0) (hF : FM S m dn P G) : FM S m (-dn) P fun x => Left.flipN S dn (G x) := fun u v k R => by
  have R' : Row S m dn v u k := ⟨by have := R.hv; omega, by have := R.hu; omega, by have := R.hk; omega⟩
  obtain ⟨b, c₀, hc₀, H⟩ := hF v u k R'
  have f0 := flipN_ne (S := S) (dn := dn) (k := k) (R'.grid hm).1
  have M : ∀ s x, moment s (Left.flipN S dn (G x)) k = flip (dn / 2) (off S + k) * moment s (G x) k := fun s x => moment_div fun i => rfl
  refine ⟨fun p => flip (dn / 2) (off S + k) * b p, ‖flip (dn / 2) (off S + k)‖ * c₀, mul_pos (norm_pos_iff.2 f0) hc₀, fun p hp hpP s hs => ?_⟩
  obtain ⟨e, l⟩ := H p hp hpP s hs
  refine ⟨?_, ?_⟩
  · simp only [M]
    linear_combination flip (dn / 2) (off S + k) * e
  · simp only [M]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left l (norm_nonneg _)

/-- The patterns where the solution begins at one site. -/
theorem fm_base {a : ℤ} (hS : 0 < S) (hpar : (dn - S) % 2 = 0) (ha : |dn| + S + 2 ≤ 2 * a) : FM S (-a) dn P (baseFun S a dn) := fun u v k R => by
  have hu : u ≤ 0 := by have := R.hu; grind
  have hv : v ≤ 0 := by have := R.hv; grind
  have hk : k = a - (S + S % 2) / 2 := by have := R.hk; have := R.hu; have := R.hv; grind
  have F := base_fam hS hpar ha
  have one : ∀ x, baseFun S a dn x a k = 1 := fun x => by
    have e : (a + k - (2 * a - (S + S % 2) / 2 - 1) : ℤ).toNat = 1 := by omega
    rw [baseFun, e, gen, ite_eq_left rfl]
  have M : ∀ (s : ℂ) x, moment s (baseFun S a dn x) k = s ^ (a + k) * (2 * a + 1) := fun s x => by
    rw [moment, finsum_eq_single _ a fun i hi => ?_, one, mul_one]
    rw [F.supp x i k fun h => hi ?_, mul_zero]
    unfold OnGrid at h
    grind
  have cu : (u : ℝ) ≤ 0 := by exact_mod_cast hu
  have cv : (v : ℝ) ≤ 0 := by exact_mod_cast hv
  have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast (by grind : 0 ≤ a)
  refine ⟨fun _ => 2 * a + 1, 1, one_pos, fun p _ _ s hs => ⟨?_, ?_⟩⟩
  · have e : s ^ (a + k) = s ^ ((S + S % 2) / 2) := by
      have e1 : a + k = 2 * k + (((S + S % 2) / 2 : ℕ) : ℤ) := by push_cast; omega
      have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have s2 : s ^ (2 : ℤ) = 1 := by rcases hs with rfl | rfl <;> norm_num
      rw [e1, zpow_add₀ s0, zpow_mul, s2, one_zpow, one_mul, zpow_natCast]
    rw [M, e, abs_of_nonpos cu, abs_of_nonpos cv, neg_neg, neg_neg]
  · rw [M, norm_mul, norm_zpow]
    have : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
    rw [this, one_zpow, one_mul]
    have : (2 * a + 1 : ℂ) = ((2 * a + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith

/-- **For every pattern a family of solutions with known first moments.** -/
theorem exists_good (hS : 0 < S) (P : ℝ) {a : ℤ} (ha : 0 ≤ a) (hpar : (dn - S) % 2 = 0) : ∃ G, Fam S (-a) dn G ∧ FM S (-a) dn P G := by
  have main : ∀ (D : ℤ), 2 ≤ D → ∀ (N : ℕ) (a dn : ℤ), 0 ≤ a → |dn| ≤ D → (dn - S) % 2 = 0 → D + S + 2 ≤ 2 * (a + N) → ∃ G, Fam S (-a) dn G ∧ FM S (-a) dn P G := by
    intro D hD N
    induction N with
    | zero => exact fun a dn _ h1 h2 h3 => ⟨_, base_fam hS h2 (by push_cast at h3; omega), fm_base hS h2 (by push_cast at h3; omega)⟩
    | succ N ih =>
      have pos : ∀ (a dn : ℤ), 0 ≤ a → 0 ≤ dn → |dn| ≤ D → (dn - S) % 2 = 0 → D + S + 2 ≤ 2 * (a + (N + 1 : ℕ)) → ∃ G, Fam S (-a) dn G ∧ FM S (-a) dn P G := by
        intro a dn h0 h1 h2 h3 h4
        obtain ⟨G, g1, g2⟩ := ih (a + 1) (dn - 2) (by omega) (by grind) (by omega) (by push_cast at h4; omega)
        obtain ⟨G', g3, g4⟩ := fm_shift hS (by omega) (by omega) g1 g2
        rw [show -(a + 1) + 1 = -a by ring, sub_add_cancel] at g3 g4
        exact ⟨G', g3, g4⟩
      intro a dn h0 h2 h3 h4
      rcases le_total 0 dn with h1 | h1
      · exact pos a dn h0 h1 h2 h3 h4
      · obtain ⟨G, g1, g2⟩ := pos a (-dn) h0 (by omega) (by rwa [abs_neg]) (by omega) h4
        have q1 := g1.flipN
        have q2 := fm_flip (by omega) g2
        rw [neg_neg] at q1 q2
        exact ⟨_, q1, q2⟩
  exact main (|dn| + 2) (by have := abs_nonneg dn; omega) (|dn| + S + 4).toNat a dn ha (by omega) hpar (by have := abs_nonneg dn; omega)

end TwoReflections.Left

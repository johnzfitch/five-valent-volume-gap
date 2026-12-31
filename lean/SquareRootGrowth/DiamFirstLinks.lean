/-
"Square-root growth for four outer spins of bounded diameter", Section 4: on the first rows the operator divided by `b`
is the model operator up to entries of the size `K⁻²`, the first outputs are retained, and the localized moments of
`DiamFaces.lean` are the ones of `DiamFirstMoment.lean`.
-/
import SquareRootGrowth.DiamFirstMoment
import SquareRootGrowth.DiamCell

namespace SquareRootGrowth.Diam.First

open Finset UniformGap

lemma n_eq {q : ℕ} {c : Spins} (hq : 2 * (q : ℤ) = |(c.a₄ : ℤ) - c.a₅|) : c.n = q := by
  have : 2 * (q : ℝ) = |(c.a₄ : ℝ) - c.a₅| := by exact_mod_cast hq
  unfold Spins.n; linarith

/-- The array vanishes below the first row. -/
lemma w_zero {q : ℕ} {c : Spins} (hc : Fit c) (hq : 2 * (q : ℤ) = |(c.a₄ : ℤ) - c.a₅|) {w : ℕ → ℕ → ℝ} (hw : OnNds c w)
    (i l : ℕ) (h : i = 0 ∨ l = 0 ∨ i + l ≤ q) : w i l = 0 := by
  refine hw i l fun hm => ?_
  obtain ⟨g1, g2, -, -, -, -, g7, g8, -⟩ := (mem_nds hc).1 hm
  rcases abs_cases ((c.a₄ : ℤ) - c.a₅) with h' | h' <;> omega

lemma b_large {D : ℕ} {Γ : ℝ} {c : Spins} (h : InWin D Γ c) : 0 < Γ ∧ 1 ≤ c.b ∧ 1 / c.b ≤ Γ / kap c ^ 2 := by
  have hb : 1 ≤ c.b := by unfold Spins.b; have : (0 : ℝ) ≤ ((c.a₄ : ℝ) + c.a₅) / 2 := by positivity
                          linarith
  have hκ := kap_pos c
  have hκ2 : 0 < kap c ^ 2 := by positivity
  have hΓ : 0 < Γ := pos_of_mul_pos_left (hκ2.trans_le h.lo) (by linarith)
  exact ⟨hΓ, hb, by rw [div_le_div_iff₀ (by linarith) hκ2]; linarith [h.lo]⟩

/-- The threshold for `K`. -/
noncomputable def K1 (D : ℕ) (Γ : ℝ) : ℝ := 4 + 4 * D + 8 * Γ + 8 * Γ * D

lemma b_ge {D : ℕ} {Γ : ℝ} {c : Spins} (h : InWin D Γ c) (hK : K1 D Γ ≤ kap c) :
    4 ≤ kap c ∧ 4 * (D : ℝ) ≤ kap c ∧ 8 * kap c ≤ c.b ∧ 8 * (D : ℝ) ≤ c.b := by
  obtain ⟨hΓ, hb, hb'⟩ := b_large h
  have hκ := kap_pos c
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hGD : 0 ≤ Γ * D := by positivity
  unfold K1 at hK
  have k1 : 8 * Γ ≤ kap c := by nlinarith
  have k2 : 4 * (D : ℝ) ≤ kap c := by nlinarith
  have k3 : 8 * kap c ≤ c.b := by
    have h1 := h.lo
    have h2 : 8 * Γ * kap c ≤ kap c * kap c := by gcongr
    refine le_of_mul_le_mul_left (a := Γ) ?_ hΓ
    nlinarith
  exact ⟨by nlinarith, k2, k3, by linarith⟩

lemma xk_dev {q D : ℕ} {Γ : ℝ} {c : Spins} (h : InWin D Γ c) (hq : c.n = q) (hK : K1 D Γ ≤ kap c) {k : ℕ}
    (hqk : q ≤ k) (hk : (k : ℝ) ≤ kap c) : |xk c k / c.b - Ak q k| ≤ Γ ^ 2 / kap c ^ 2 := by
  obtain ⟨hΓ, hb, hb'⟩ := b_large h
  obtain ⟨k0, k1, k2, k3⟩ := b_ge h hK
  have hκ := kap_pos c
  have hb0 : 0 < c.b := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set y : ℝ := (k : ℝ) ^ 2 / c.b ^ 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hyb : y ≤ Γ ^ 2 / kap c ^ 2 := by
    calc y = (k : ℝ) ^ 2 * (1 / c.b) ^ 2 := by rw [hy]; ring
      _ ≤ kap c ^ 2 * (Γ / kap c ^ 2) ^ 2 := by gcongr
      _ = _ := by field_simp
  have hy1 : y ≤ 1 := by rw [hy, div_le_one (by positivity)]; exact pow_le_pow_left₀ hk0 (by linarith) 2
  have hqk' : (q : ℝ) ≤ k := by exact_mod_cast hqk
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  set r : ℝ := ((k : ℝ) ^ 2 - (q : ℝ) ^ 2) / (4 * (k : ℝ) ^ 2 - 1) with hr
  have hr1 : 0 ≤ r ∧ r ≤ 1 := by
    rcases Nat.eq_zero_or_pos k with h0 | hk1
    · have : q = 0 := by omega
      rw [hr, h0, this]; simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      rw [hr]; exact ⟨div_nonneg (by nlinarith) (by nlinarith), by rw [div_le_one (by nlinarith)]; nlinarith⟩
  have hA : Ak q k = √r := rfl
  have hx : xk c k / c.b = √(1 - y) * √r := by
    unfold xk
    rw [← Real.sqrt_mul (by linarith), hq]
    nth_rw 2 [← Real.sqrt_sq hb0.le]
    rw [← Real.sqrt_div' _ (by positivity)]
    congr 1; unfold linkSq; rw [hy, hr]; field_simp
  have hs1 : √(1 - y) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hs2 : 1 - y ≤ √(1 - y) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hr2 : √r ≤ 1 := Real.sqrt_le_one.2 hr1.2
  have hr3 := Real.sqrt_nonneg r
  rw [hx, hA, abs_le]
  constructor <;> nlinarith

lemma yl_dev {D : ℕ} {Γ : ℝ} {c : Spins} (h : InWin D Γ c) (hK : K1 D Γ ≤ kap c) {t : ℝ}
    (h1 : kap c / 2 ≤ t) (h2 : t ≤ 2 * kap c) :
    |yl c t / c.b - 1 / 2| ≤ (8 * Γ ^ 2 + 8 * ((D : ℝ) ^ 2 + 1) + Γ * D) / kap c ^ 2 := by
  obtain ⟨hΓ, hb, hb'⟩ := b_large h
  obtain ⟨k0, k1, k2, k3⟩ := b_ge h hK
  have hκ := kap_pos c
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hb0 : 0 < c.b := by linarith
  have hab := abs_le.1 h.ab
  have ha1 : c.b / 2 ≤ c.a := by linarith
  have ha2 : c.a ≤ 2 * c.b := by linarith
  have ha0 : 0 < c.a := by linarith
  have ht0 : 0 < t := by linarith
  have hm0 : 0 ≤ c.m := by unfold Spins.m; positivity
  have hd : |yl c t - c.a / 2| ≤ _ := lk_dev (E := (D : ℝ) ^ 2) hm0 (pow_le_pow_left₀ hm0 h.m_le 2)
    (h.m_le.trans (by linarith)) (by linarith) (by linarith : t ≤ c.a)
  have e : yl c t / c.b - 1 / 2 = (yl c t - c.a / 2) * (1 / c.b) + (c.a - c.b) / 2 * (1 / c.b) := by field_simp; ring
  have hi : 0 < 1 / c.b := by positivity
  have t1 : t ^ 2 / c.a * (1 / c.b) ≤ 8 * Γ ^ 2 / kap c ^ 2 := by
    have q1 : 1 / c.a ≤ 2 * (1 / c.b) := by rw [mul_one_div, div_le_div_iff₀ ha0 hb0]; linarith
    calc t ^ 2 / c.a * (1 / c.b) = t ^ 2 * (1 / c.a) * (1 / c.b) := by ring
      _ ≤ (2 * kap c) ^ 2 * (2 * (Γ / kap c ^ 2)) * (Γ / kap c ^ 2) := by
          have := q1.trans (mul_le_mul_of_nonneg_left hb' (by norm_num : (0 : ℝ) ≤ 2))
          gcongr
      _ = _ := by field_simp; ring
  have t2 : ((D : ℝ) ^ 2 + 1) * c.a / t ^ 2 * (1 / c.b) ≤ 8 * ((D : ℝ) ^ 2 + 1) / kap c ^ 2 := by
    have q1 : c.a * (1 / c.b) ≤ 2 := by rw [mul_one_div, div_le_iff₀ hb0]; linarith
    have q2 : 1 / t ^ 2 ≤ 4 / kap c ^ 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc _ = ((D : ℝ) ^ 2 + 1) * (c.a * (1 / c.b)) * (1 / t ^ 2) := by ring
      _ ≤ ((D : ℝ) ^ 2 + 1) * 2 * (4 / kap c ^ 2) := by gcongr
      _ = _ := by ring
  have t3 : |(c.a - c.b) / 2 * (1 / c.b)| ≤ Γ * D / kap c ^ 2 := by
    rw [abs_mul, abs_of_pos hi, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |c.a - c.b| / 2 * (1 / c.b) ≤ D * (Γ / kap c ^ 2) := by
          have := h.ab
          gcongr; linarith [abs_nonneg (c.a - c.b)]
      _ = _ := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hi]
  have t4 := mul_le_mul_of_nonneg_right hd hi.le
  rw [add_mul] at t4
  rw [add_div, add_div]; linarith

/-- The constant of the perturbation. -/
noncomputable def K2 (D : ℕ) (Γ : ℝ) : ℝ := 2 * Γ ^ 2 + 2 * (8 * Γ ^ 2 + 8 * ((D : ℝ) ^ 2 + 1) + Γ * D)

/-- **The perturbation**: the operator divided by `b` minus the model. -/
lemma pert {q D : ℕ} {Γ : ℝ} {c : Spins} (h : InWin D Γ c) (hq : c.n = q) (hK : K1 D Γ ≤ kap c) {w : ℕ → ℕ → ℝ} {W : ℝ}
    {i l : ℕ} (h1 : q ≤ i + l) (h2 : (i : ℝ) + l + 1 ≤ kap c / 4) (hW : ∀ i' l', i' + l' ≤ i + l + 2 → |w i' l'| ≤ W) :
    |Md q w i l - czZ c w i l / c.b| ≤ K2 D Γ / kap c ^ 2 * W := by
  obtain ⟨hΓ, hb, hb'⟩ := b_large h
  obtain ⟨k0, k1, k2, k3⟩ := b_ge h hK
  have hb0 : 0 < c.b := by linarith
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hS : (c.S : ℝ) / 2 = kap c - 1 / 2 := by unfold kap; ring
  have x1 := xk_dev h hq hK (k := i + l + 1) (by omega) (by push_cast; linarith)
  have x2 := xk_dev h hq hK (k := i + l) h1 (by push_cast; linarith)
  have y1 := yl_dev h hK (t := ll c.S i l) (by unfold ll; linarith) (by unfold ll; linarith)
  have y2 := yl_dev h hK (t := ll c.S i l + 1) (by unfold ll; linarith) (by unfold ll; linarith)
  push_cast at x1 x2
  set X := Γ ^ 2 / kap c ^ 2 with hX
  set Y := (8 * Γ ^ 2 + 8 * ((D : ℝ) ^ 2 + 1) + Γ * D) / kap c ^ 2 with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans y1
  have e : Md q w i l - czZ c w i l / c.b = -(xk c ((i : ℝ) + l + 1) / c.b - Ak q ((i : ℝ) + l + 1)) * w (i + 1) (l + 1)
      - (xk c ((i : ℝ) + l) / c.b - Ak q ((i : ℝ) + l)) * w i l + (yl c (ll c.S i l) / c.b - 1 / 2) * w i (l + 1)
      + (yl c (ll c.S i l + 1) / c.b - 1 / 2) * w (i + 1) l := by unfold Md czZ; field_simp; ring
  have m1 := abs_mul (xk c ((i : ℝ) + l + 1) / c.b - Ak q ((i : ℝ) + l + 1)) (w (i + 1) (l + 1))
  have m2 := abs_mul (xk c ((i : ℝ) + l) / c.b - Ak q ((i : ℝ) + l)) (w i l)
  have m3 := abs_mul (yl c (ll c.S i l) / c.b - 1 / 2) (w i (l + 1))
  have m4 := abs_mul (yl c (ll c.S i l + 1) / c.b - 1 / 2) (w (i + 1) l)
  have n1 := mul_le_mul x1 (hW (i + 1) (l + 1) (by omega)) (abs_nonneg _) hX0
  have n2 := mul_le_mul x2 (hW i l (by omega)) (abs_nonneg _) hX0
  have n3 := mul_le_mul y1 (hW i (l + 1) (by omega)) (abs_nonneg _) hY0
  have n4 := mul_le_mul y2 (hW (i + 1) l (by omega)) (abs_nonneg _) hY0
  rw [← m1] at n1; rw [← m2] at n2; rw [← m3] at n3; rw [← m4] at n4
  have hf : K2 D Γ / kap c ^ 2 * W = X * W + X * W + Y * W + Y * W := by rw [hX, hY]; unfold K2; ring
  have n1' := abs_le.1 n1; have n2' := abs_le.1 n2; have n3' := abs_le.1 n3; have n4' := abs_le.1 n4
  rw [e, hf, abs_le]
  constructor <;> linarith

/-- The first outputs are retained. -/
lemma cls_first {q D : ℕ} {Γ : ℝ} {c : Spins} (h : InWin D Γ c) (hq : 2 * (q : ℤ) = |(c.a₄ : ℤ) - c.a₅|) (hK : K1 D Γ ≤ kap c)
    {i l : ℕ} (h1 : q ≤ i + l) (h2 : (i : ℝ) + l + 1 ≤ kap c / 4) : (i, l) ∈ cls c := by
  obtain ⟨hΓ, hb, hb'⟩ := b_large h
  obtain ⟨k0, k1, k2, k3⟩ := b_ge h hK
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hS : (c.S : ℝ) = 2 * kap c - 1 := by unfold kap; ring
  have hab := abs_le.1 h.ab
  have hm := h.m_le
  have r2 : |(c.a₂ : ℝ) - c.a₃| ≤ c.S + 2 * i - 2 * l := by unfold Spins.m at hm; linarith
  have r2' := abs_le.1 r2
  have r3 : (2 : ℝ) * i + 2 * l ≤ c.a₄ + c.a₅ := by
    have : (i : ℝ) + l + 1 ≤ c.b := by linarith
    unfold Spins.b at this; linarith
  have r4 : (c.S : ℝ) + 2 * i - 2 * l ≤ c.a₂ + c.a₃ := by
    have : (c.S : ℝ) / 2 + i - l + 1 ≤ c.a := by linarith
    unfold Spins.a at this; linarith
  have r5 : 2 * (l : ℝ) ≤ c.S := by linarith
  refine (mem_cls h.fit).2 ⟨by exact_mod_cast r5, by exact_mod_cast r2'.2, ?_, by exact_mod_cast r4, ?_, ?_, by exact_mod_cast r3⟩
  · exact_mod_cast (show (c.a₃ : ℝ) - c.a₂ ≤ c.S + 2 * i - 2 * l by linarith)
  · rcases abs_cases ((c.a₄ : ℤ) - c.a₅) with h' | h' <;> omega
  · rcases abs_cases ((c.a₄ : ℤ) - c.a₅) with h' | h' <;> omega

/-- The localized moments. -/
lemma mom_eq {c : Spins} {δ : ℝ} (hT : 0 < δ * kap c) {w : ℕ → ℕ → ℝ} (hw : OnNds c w) (j : ℕ) :
    mom c δ w j = mT (δ * kap c) ⌊δ * kap c⌋₊ w j := by
  classical
  unfold mom mT
  set T := δ * kap c with hTd
  congr 1
  set f : ℕ × ℕ → ℝ := fun p => bump (((p.1 : ℝ) + p.2 - 1) / T) * (((p.1 : ℝ) - p.2) / T) ^ j * w p.1 p.2 with hf
  have hrow : ∀ n : ℕ, ∑ i ∈ range (n + 1), bump (((n : ℝ) - 1) / T) * ((2 * (i : ℝ) - n) / T) ^ j * w i (n - i) =
      ∑ p ∈ antidiagonal n, f p := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by have := mem_range.1 hi; omega
    simp only [hf]
    rw [Nat.cast_sub hi', show (i : ℝ) + ((n : ℝ) - i) - 1 = n - 1 by ring, show (i : ℝ) - ((n : ℝ) - i) = 2 * i - n by ring]
  rw [sum_congr rfl fun n _ => hrow n]
  set P := (nds c).filter fun p => p.1 + p.2 < ⌊T⌋₊ + 2 with hP
  have h1 : ∑ p ∈ nds c, f p = ∑ p ∈ P, f p := by
    rw [hP, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · have h2 : T ≤ (p.1 : ℝ) + p.2 - 1 := by
        have h3 := Nat.lt_floor_add_one T
        have h4 : (⌊T⌋₊ : ℝ) + 2 ≤ (p.1 : ℝ) + p.2 := by exact_mod_cast (by omega : ⌊T⌋₊ + 2 ≤ p.1 + p.2)
        linarith
      have h5 : bump (((p.1 : ℝ) + p.2 - 1) / T) = 0 := by
        have : 1 ≤ ((p.1 : ℝ) + p.2 - 1) / T := by rw [le_div_iff₀ hT]; linarith
        exact max_eq_left (by linarith [le_abs_self (4 * (((p.1 : ℝ) + p.2 - 1) / T) - 3)])
      simp only [hf, h5, zero_mul]
  rw [h1, ← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := range (⌊T⌋₊ + 2)) fun p hp =>
    mem_range.2 (mem_filter.1 hp).2]
  refine sum_congr rfl fun n hn => sum_subset (fun p hp => ?_) fun p hp hp' => ?_
  · exact HasAntidiagonal.mem_antidiagonal.2 (mem_filter.1 hp).2
  · have h2 := HasAntidiagonal.mem_antidiagonal.1 hp
    have h3 : p ∉ nds c := fun h => hp' (mem_filter.2 ⟨mem_filter.2 ⟨h, by rw [h2]; exact mem_range.1 hn⟩, h2⟩)
    simp only [hf, hw p.1 p.2 h3, mul_zero]

end SquareRootGrowth.Diam.First

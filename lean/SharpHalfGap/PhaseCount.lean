/-
"The Sharp Five-Valent Gap at Common Spin One Half", Theorem 1.2: counting the crossings of the phase,
and the two real-variable estimates behind the expansion of a fixed level.
-/
import SharpHalfGap.PhaseLift

namespace SharpHalfGap

open Finset Filter Topology

section Crossings

variable {Ψ : ℝ → ℝ} {W : ℝ} {E : Finset ℝ}

/-- The crossings up to `w`. -/
lemma crossing_count (hc : ContinuousOn Ψ (Set.Icc 0 W)) (hm : StrictMonoOn Ψ (Set.Icc 0 W))
    (h0 : Ψ 0 = 0) (hE : ∀ w ∈ Set.Icc 0 W, w ∈ E ↔ 0 < w ∧ Real.cos (Ψ w) = 0)
    (hE0 : ∀ w ∈ E, 0 < w) {w : ℝ} (hw : 0 ≤ w) (hwW : w ≤ W) :
    (E.filter (· ≤ w)).card = ⌊Ψ w / Real.pi + 1 / 2⌋₊ := by
  have hpi := Real.pi_pos
  have hwI : w ∈ Set.Icc 0 W := ⟨hw, hwW⟩
  have hsub : ∀ x ∈ E.filter (· ≤ w), x ∈ Set.Icc 0 W := fun x hx => by
    rw [mem_filter] at hx; exact ⟨(hE0 x hx.1).le, hx.2.trans hwW⟩
  have himg : (E.filter (· ≤ w)).image Ψ =
      (range ⌊Ψ w / Real.pi + 1 / 2⌋₊).image fun k : ℕ => ((k : ℝ) + 1 / 2) * Real.pi := by
    ext y
    rw [mem_image, mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxI := hsub x hx
      rw [mem_filter] at hx
      obtain ⟨hx0, hcos⟩ := (hE x hxI).1 hx.1
      obtain ⟨m, hm1⟩ := Real.cos_eq_zero_iff.1 hcos
      have hpos : 0 < Ψ x := h0 ▸ hm ⟨le_rfl, hw.trans hwW⟩ hxI hx0
      have hle : Ψ x ≤ Ψ w := hm.monotoneOn hxI hwI hx.2
      have hm0 : 0 ≤ m := by
        by_contra hneg
        have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        rw [hm1] at hpos
        nlinarith
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
      push_cast at hm1
      refine ⟨k, mem_range.2 (Nat.lt_of_succ_le (Nat.le_floor ?_)), by rw [hm1]; ring⟩
      rw [← sub_le_iff_le_add, le_div_iff₀ hpi]
      push_cast; linarith
    · rintro ⟨k, hk, rfl⟩
      have h1 := (Nat.le_floor_iff' (Nat.succ_ne_zero k)).1 (Nat.succ_le_of_lt (mem_range.1 hk))
      rw [← sub_le_iff_le_add, le_div_iff₀ hpi] at h1
      push_cast at h1
      have h2 : ((k : ℝ) + 1 / 2) * Real.pi ∈ Set.Icc (Ψ 0) (Ψ w) :=
        ⟨by rw [h0]; positivity, by linarith⟩
      obtain ⟨x, hx, hx2⟩ := intermediate_value_Icc hw (hc.mono (Set.Icc_subset_Icc_right hwW)) h2
      have hxI : x ∈ Set.Icc 0 W := ⟨hx.1, hx.2.trans hwW⟩
      refine ⟨x, mem_filter.2 ⟨(hE x hxI).2 ⟨?_, ?_⟩, hx.2⟩, hx2⟩
      · rcases hx.1.eq_or_lt with h3 | h3
        · rw [← h3, h0] at hx2
          have : 0 < ((k : ℝ) + 1 / 2) * Real.pi := by positivity
          linarith
        · exact h3
      · rw [hx2]; exact Real.cos_eq_zero_iff.2 ⟨k, by push_cast; ring⟩
  have h1 := congrArg card himg
  rw [card_image_of_injOn fun x hx y hy hxy => hm.injOn (hsub x hx) (hsub y hy) hxy,
    card_image_of_injective _ fun a b hab => by
      have := mul_right_cancel₀ hpi.ne' hab
      exact_mod_cast add_right_cancel this, card_range] at h1
  exact h1

/-- A crossing with `k - 1` crossings before it is at `Ψ = (k - 1/2) π`. -/
lemma crossing_index (hc : ContinuousOn Ψ (Set.Icc 0 W)) (hm : StrictMonoOn Ψ (Set.Icc 0 W))
    (h0 : Ψ 0 = 0) (hE : ∀ w ∈ Set.Icc 0 W, w ∈ E ↔ 0 < w ∧ Real.cos (Ψ w) = 0)
    (hE0 : ∀ w ∈ E, 0 < w) {x : ℝ} (hx : x ∈ E) (hxW : x ≤ W) {k : ℕ}
    (h1 : (E.filter (· < x)).card < k) (h2 : k ≤ (E.filter (· ≤ x)).card) :
    Ψ x = ((k : ℝ) - 1 / 2) * Real.pi := by
  have hpi := Real.pi_pos
  have hx0 := hE0 x hx
  have hxI : x ∈ Set.Icc 0 W := ⟨hx0.le, hxW⟩
  have e : E.filter (· ≤ x) = insert x (E.filter (· < x)) := by
    ext y
    simp only [mem_filter, mem_insert, le_iff_lt_or_eq]
    constructor
    · rintro ⟨a, b | b⟩
      · exact Or.inr ⟨a, b⟩
      · exact Or.inl b
    · rintro (rfl | ⟨a, b⟩)
      · exact ⟨hx, Or.inr rfl⟩
      · exact ⟨a, Or.inl b⟩
  have h3 : (E.filter (· ≤ x)).card = (E.filter (· < x)).card + 1 := by
    rw [e, card_insert_of_notMem (by simp)]
  have hk : k = ⌊Ψ x / Real.pi + 1 / 2⌋₊ := by
    rw [← crossing_count hc hm h0 hE hE0 hx0.le hxW]; omega
  obtain ⟨m, hm1⟩ := Real.cos_eq_zero_iff.1 ((hE x hxI).1 hx).2
  have hpos : 0 < Ψ x := h0 ▸ hm ⟨le_rfl, hx0.le.trans hxW⟩ hxI hx0
  have hm0 : 0 ≤ m := by
    by_contra hneg
    have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
    rw [hm1] at hpos
    nlinarith
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  push_cast at hm1
  have e2 : Ψ x / Real.pi + 1 / 2 = ((j + 1 : ℕ) : ℝ) := by rw [hm1]; push_cast; field_simp; ring
  rw [e2, Nat.floor_natCast] at hk
  rw [hm1, hk]; push_cast; ring

end Crossings

/-! ### The real estimates -/

/-- `Δ_d` near zero. -/
lemma dltD_taylor {d : ℕ} (hd : d = 1 ∨ d = 2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r →
    |dltD d r - (12 - d) * (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3) * r ^ 3 / 3| ≤ K * r ^ 5 := by
  set z3 := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3
  set z5 := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5
  have hz5 : 0 ≤ z5 := tsum_nonneg fun n => by positivity
  refine ⟨((4 + d) + 64) * z5, by positivity, fun r hr => ?_⟩
  have h1 := sS_taylor hr
  have h2 := sS_taylor (r := 2 * r) (by linarith)
  have e : dltD d r - (12 - d) * z3 * r ^ 3 / 3 =
      (4 + d) * (sS r + z3 * r ^ 3 / 3) - 2 * (sS (2 * r) + z3 * (2 * r) ^ 3 / 3) := by
    rw [dltD]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 + d), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h3 : (4 + (d : ℝ)) * |sS r + z3 * r ^ 3 / 3| ≤ (4 + d) * (z5 * r ^ 5) := by gcongr
  have e2 : z5 * (2 * r) ^ 5 = 32 * (z5 * r ^ 5) := by ring
  rw [e2] at h2
  linarith

/-- `ε ℓ⁵` is bounded. -/
lemma eps_ell (d M : ℕ) (hd : d = 1 ∨ d = 2) (hM : 4 ≤ M) (hl : 0 < ellD d M) :
    epsM M * ellD d M ^ 5 ≤ 2 ^ 5 * 12 ^ 6 := by
  obtain ⟨-, -, -, -, L1, -⟩ := sqrt_sizes hM
  have hp : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log ((M : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hL] at L1
  have h1 : ellD d M ≤ 2 * L := by
    have g1 := Real.eulerMascheroniConstant_lt_two_thirds
    have g2 : Real.log M ≤ L := by rw [hL]; exact Real.log_le_log hM0 (by linarith)
    have g3 : 0 ≤ (2 - (d : ℝ)) * Real.log 2 :=
      mul_nonneg (by rcases hd with rfl | rfl <;> norm_num) (Real.log_nonneg (by norm_num))
    unfold ellD; linarith
  obtain ⟨y, hy⟩ : ∃ y, y = ((M : ℝ) + 1) ^ (1 / 12 : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; exact Real.rpow_pos_of_pos hp _
  have hy6 : y ^ 6 = √((M : ℝ) + 1) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hp.le, Real.sqrt_eq_rpow]; norm_num
  have h2 : L ≤ 12 * y := by
    have h3 := Real.log_le_sub_one_of_pos hy0
    rw [hy, Real.log_rpow hp, ← hL, ← hy] at h3
    linarith
  have h4 : epsM M * ellD d M ^ 5 ≤ L / y ^ 6 * (2 * L) ^ 5 := by
    rw [epsM, ← hL, ← hy6]; gcongr
  refine h4.trans ?_
  have h5 : L ^ 6 ≤ (12 * y) ^ 6 := by gcongr
  calc _ = 2 ^ 5 * (L ^ 6 / y ^ 6) := by ring
    _ ≤ 2 ^ 5 * ((12 * y) ^ 6 / y ^ 6) := by gcongr
    _ = _ := by field_simp

/-- The expansion of the root of `x ℓ + B x³ + O(x⁵) = α`. -/
lemma expand_root {α B K2 K1 K3 : ℝ} (hα : 0 < α) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hK3 : 0 ≤ K3) :
    ∃ K l₀ : ℝ, 1 ≤ l₀ ∧ ∀ l x e D : ℝ, l₀ ≤ l → 0 < x → x ≤ 1 → 0 ≤ e → e * l ^ 5 ≤ K3 →
      |D - B * x ^ 3| ≤ K2 * x ^ 5 → |x * l + D - α| ≤ K1 * e →
      |α / x - l - B * α ^ 2 / l ^ 2| ≤ K / l ^ 4 := by
  obtain ⟨X, hX⟩ : ∃ X, X = α + K1 * K3 + |B| + K2 := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hX]; positivity
  obtain ⟨Y, hY⟩ : ∃ Y, Y = K1 * K3 + (|B| + K2) * X ^ 3 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  refine ⟨|B| * (Y * (X + α)) + (K1 * K3 + K2 * X ^ 5) * (2 / α), max 1 (2 * Y / α), le_max_left _ _,
    fun l x e D hl hx hx1 he he5 hD h => ?_⟩
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hl
  have hl2 : 2 * Y / α ≤ l := (le_max_right _ _).trans hl
  have hl0 : 0 < l := by linarith
  have pw : ∀ k : ℕ, 1 ≤ l ^ k := fun k => one_le_pow₀ hl1
  have he1 : e ≤ K3 / l ^ 5 := by rw [le_div_iff₀ (by positivity)]; exact he5
  have he0 : e ≤ K3 := he1.trans (div_le_self hK3 (pw 5))
  have hB : |D| ≤ (|B| + K2) * x ^ 3 := by
    have h1 := abs_add_le (D - B * x ^ 3) (B * x ^ 3)
    rw [sub_add_cancel, abs_mul, abs_of_pos (by positivity : 0 < x ^ 3)] at h1
    have h2 : x ^ 5 ≤ x ^ 3 := pow_le_pow_of_le_one hx.le hx1 (by norm_num)
    have h3 : K2 * x ^ 5 ≤ K2 * x ^ 3 := by gcongr
    linarith
  -- `x = O(1/ℓ)`
  have hxX : x * l ≤ X := by
    have h1 : x ^ 3 ≤ 1 := pow_le_one₀ hx.le hx1
    have h2 : |D| ≤ |B| + K2 := hB.trans (mul_le_of_le_one_right (by positivity) h1)
    have h3 := (abs_le.1 h).2
    have h4 := (abs_le.1 h2).1
    have h5 : K1 * e ≤ K1 * K3 := by gcongr
    rw [hX]; linarith
  have hx2 : x ≤ X / l := by rwa [le_div_iff₀ hl0]
  have hxl : |x * l - α| ≤ Y / l ^ 3 := by
    have h1 := abs_sub (x * l + D - α) D
    rw [show x * l + D - α - D = x * l - α by ring] at h1
    have h2 : x ^ 3 ≤ (X / l) ^ 3 := by gcongr
    have h3 : K1 * e ≤ K1 * K3 / l ^ 3 := by
      calc _ ≤ K1 * (K3 / l ^ 5) := by gcongr
        _ ≤ K1 * (K3 / l ^ 3) := by gcongr <;> norm_num
        _ = _ := by ring
    have h4 : |D| ≤ (|B| + K2) * (X / l) ^ 3 := hB.trans (by gcongr)
    have e1 : Y / l ^ 3 = K1 * K3 / l ^ 3 + (|B| + K2) * (X / l) ^ 3 := by rw [hY, div_pow]; ring
    rw [e1]; linarith
  -- the lower bound
  have hlow : α / 2 ≤ x * l := by
    have h1 := (abs_le.1 hxl).1
    have h2 : Y / l ^ 3 ≤ α / 2 := by
      have h3 : 2 * Y ≤ l * α := by rwa [div_le_iff₀ hα] at hl2
      have h4 : l ≤ l ^ 3 := le_self_pow₀ hl1 (by norm_num)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hinv : 1 / x ≤ 2 / α * l := by
    rw [div_le_iff₀ hx]
    have : 2 / α * l * x = 2 / α * (x * l) := by ring
    rw [this]
    calc (1 : ℝ) = 2 / α * (α / 2) := by field_simp
      _ ≤ _ := by gcongr
  have e1 : α / x - l - B * α ^ 2 / l ^ 2 = B * ((x * l - α) * (x * l + α)) / l ^ 2 +
      ((D - B * x ^ 3) - (x * l + D - α)) * (1 / x) := by
    field_simp; ring
  rw [e1, add_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < l ^ 2),
      abs_of_pos (by positivity : 0 < x * l + α)]
    calc _ ≤ |B| * (Y / l ^ 3 * (X + α)) / l ^ 2 := by gcongr
      _ = |B| * (Y * (X + α)) / l ^ 5 := by field_simp
      _ ≤ _ := by
          have : 0 ≤ |B| * (Y * (X + α)) := by positivity
          gcongr
          norm_num
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / x)]
    have h1 := abs_sub (D - B * x ^ 3) (x * l + D - α)
    have h2 : K1 * e ≤ K1 * K3 / l ^ 5 := by
      calc _ ≤ K1 * (K3 / l ^ 5) := by gcongr
        _ = _ := by ring
    have h3 : K2 * x ^ 5 ≤ K2 * X ^ 5 / l ^ 5 := by
      calc _ ≤ K2 * (X / l) ^ 5 := by gcongr
        _ = _ := by rw [div_pow]; ring
    calc _ ≤ ((K1 * K3 + K2 * X ^ 5) / l ^ 5) * (2 / α * l) := by
          refine mul_le_mul ?_ hinv (by positivity) (by positivity)
          rw [add_div]; linarith
      _ = _ := by field_simp

end SharpHalfGap

/-
"What the Three Pairings Measure" (`digammas.tex`), the theorem on the first levels: near the bottom of a sector the levels are simple (`window`), and the energy of a single standing wave (`ray`).
-/
import PairingMeasurements.SpecBoxLow

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ C₀ Ct L : ℝ}

/-- The coefficient of `L⁻²` in the level `s`. -/
noncomputable def xs (q : ℝ) (s : ℕ) : ℝ := cq q * (Real.pi * (s + 1)) ^ 2

/-- Half of the least distance of two levels, with room. -/
noncomputable def eta (q : ℝ) : ℝ := cq q * Real.pi ^ 2 / 4

lemma eta_pos {q : ℝ} (hq : 0 < q) : 0 < eta q := by unfold eta; have := cq_pos hq; positivity

lemma xs_step {q : ℝ} (hq : 0 < q) (s : ℕ) : xs q s + 3 * (4 * eta q) ≤ xs q (s + 1) ∧ 4 * eta q ≤ xs q s := by
  have h := cq_pos hq
  have hs : (0 : ℝ) ≤ s := s.cast_nonneg
  have h2 : 0 < cq q * Real.pi ^ 2 := by positivity
  unfold xs eta
  push_cast
  constructor
  · nlinarith [mul_nonneg h2.le hs]
  · nlinarith [mul_nonneg h2.le hs, mul_nonneg h2.le (mul_nonneg hs hs)]

/-- **The levels near the bottom are simple**: at most one level lies in the window around the value of the number `s`. -/
theorem window (al be Δ C₀ Ct : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hC₀ : 0 ≤ C₀) (hCt : 0 ≤ Ct) (s : ℕ) : ∃ n₀ : ℕ, ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₀ ≤ D.n →
    ∀ (w : OrthonormalBasis (Fin D.n) ℂ (EuclideanSpace ℂ (Fin D.n))) (e : Fin D.n → ℝ), Dia (opT D P L) w e →
      (univ.filter fun j => |e j - (mm ((al - be + 1) / 2) 0 + xs ((al - be + 1) / 2) s / L ^ 2)| ≤ eta ((al - be + 1) / 2) / L ^ 2).card ≤ 1 := by
  have hq : 0 < (al - be + 1) / 2 := by have := (abs_le.1 hbe).2; linarith
  obtain ⟨q, dq⟩ : ∃ q, q = (al - be + 1) / 2 := ⟨_, rfl⟩
  have hη := eta_pos hq
  obtain ⟨h1, h2⟩ := xs_step hq s
  obtain ⟨n₁, hlow⟩ := box_lower al be Δ C₀ Ct hbe hΔ hC₀ hCt (s + 1) (X := xs ((al - be + 1) / 2) s + eta ((al - be + 1) / 2)) (by linarith) (lt_of_lt_of_le (by linarith) h1)
  rw [← dq] at hq hη h1 h2 hlow ⊢
  -- the levels below the window
  have hbel : ∃ n₂ : ℕ, ∀ D D' P P' L, Sec al be Δ C₀ Ct D D' P P' L → n₂ ≤ D.n → ∀ (w : OrthonormalBasis (Fin D.n) ℂ (EuclideanSpace ℂ (Fin D.n))) (e : Fin D.n → ℝ), Dia (opT D P L) w e →
      s ≤ (univ.filter fun j => e j ≤ mm q 0 + (xs q s - 2 * eta q) / L ^ 2).card := by
    rcases s with _ | s
    · exact ⟨0, fun D D' P P' L h hn w e hd => Nat.zero_le _⟩
    obtain ⟨C, n₁, hC, hup⟩ := box_upper al be Δ C₀ Ct hbe hΔ hC₀ s
    obtain ⟨n₃, hn₃⟩ := large_L al be Δ C₀ Ct hC₀ (1 + (C / eta q) ^ 2)
    obtain ⟨h3, -⟩ := xs_step hq s
    rw [← dq] at hup
    refine ⟨max n₁ n₃, fun D D' P P' L h hn w e hd => ?_⟩
    obtain ⟨hL1, U, hU, hUf⟩ := hup D D' P P' L h ((le_max_left _ _).trans hn)
    obtain ⟨hL, -⟩ := hn₃ D D' P P' L h ((le_max_right _ _).trans hn)
    obtain ⟨r0, r1, r2, r4, r6⟩ := rho_facts hL1
    have hL0 : 0 < L := by linarith
    refine (hU.symm.le.trans (hd.dim_le hUf)).trans (card_le_card fun j hj => mem_filter.2 ⟨mem_univ j, (mem_filter.1 hj).2.trans ?_⟩)
    have k1 : C * (√L)⁻¹ ≤ eta q := by
      have k2 : C / eta q ≤ √L := Real.le_sqrt_of_sq_le (by linarith)
      rw [div_le_iff₀ hη] at k2
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.2 hL0)]; linarith
    have k3 : C * (√L)⁻¹ ^ 5 ≤ eta q / L ^ 2 := by
      calc C * (√L)⁻¹ ^ 5 = C * (√L)⁻¹ * (√L)⁻¹ ^ 4 := by ring
        _ ≤ eta q * (√L)⁻¹ ^ 4 := mul_le_mul_of_nonneg_right k1 (by positivity)
        _ = _ := by rw [r4]; ring
    have k4 : xs q s / L ^ 2 + eta q / L ^ 2 ≤ (xs q (s + 1) - 2 * eta q) / L ^ 2 := by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have k5 : cq q * (Real.pi * ((s : ℝ) + 1)) ^ 2 * (√L)⁻¹ ^ 4 = xs q s / L ^ 2 := by rw [r4]; unfold xs; ring
    rw [k5]
    linarith
  obtain ⟨n₂, hbel⟩ := hbel
  obtain ⟨n₃, hn₃⟩ := large_L al be Δ C₀ Ct hC₀ 1
  refine ⟨max n₁ (max n₂ n₃), fun D D' P P' L h hn w e hd => ?_⟩
  have a1 := hlow D D' P P' L h ((le_max_left _ _).trans hn) w e hd
  have a2 := hbel D D' P P' L h (((le_max_left _ _).trans (le_max_right _ _)).trans hn) w e hd
  obtain ⟨hL, -⟩ := hn₃ D D' P P' L h (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hL2 : 0 < L ^ 2 := by positivity
  have hηL : 0 < eta q / L ^ 2 := by positivity
  have hdis : Disjoint (univ.filter fun j => e j ≤ mm q 0 + (xs q s - 2 * eta q) / L ^ 2) (univ.filter fun j => |e j - (mm q 0 + xs q s / L ^ 2)| ≤ eta q / L ^ 2) := by
    rw [disjoint_filter]
    intro j _ b1 b2
    have b3 := (abs_le.1 b2).1
    rw [sub_div, mul_div_assoc] at b1
    linarith
  have hsub : (univ.filter fun j => e j ≤ mm q 0 + (xs q s - 2 * eta q) / L ^ 2) ∪ (univ.filter fun j => |e j - (mm q 0 + xs q s / L ^ 2)| ≤ eta q / L ^ 2) ⊆
      univ.filter fun j => e j ≤ mm q 0 + (xs q s + eta q) / L ^ 2 := by
    intro j hj
    refine mem_filter.2 ⟨mem_univ j, ?_⟩
    rw [add_div]
    rcases mem_union.1 hj with b | b
    · have b1 := (mem_filter.1 b).2
      rw [sub_div, mul_div_assoc] at b1
      linarith
    · have b1 := (abs_le.1 (mem_filter.1 b).2).2
      linarith
  have a3 := (card_le_card hsub).trans a1
  rw [card_union_of_disjoint hdis] at a3
  omega

/-- The real inequality behind `ray`. -/
lemma ray_real {c C Y X C₁ C₃ c₁ η : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hY : 0 ≤ Y) (hX : 0 ≤ X) (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hc₁ : 0 < c₁) (hη : 0 < η) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L, L₀ ≤ L → ∀ N z g : ℝ,
    c₁ * L ≤ N → N ≤ C₁ * L → 0 ≤ z → g ≤ X / L ^ 2 * N + C * (Y / L) * z + C / L ^ 3 * √N → c * z ^ 2 ≤ g + C₃ / L ^ 3 * N → g ≤ (X + η) / L ^ 2 * N := by
  obtain ⟨A, hA⟩ : ∃ A, A = X * C₁ + C * (1 + C₁) + C₃ * C₁ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2 / c * (A + C ^ 2 * Y ^ 2 / (2 * c)) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  obtain ⟨B, hB⟩ : ∃ B, B = C * Y * √K + C * (1 + C₁) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨1 + (B / (η * c₁)) ^ 2, by linarith [sq_nonneg (B / (η * c₁))], fun L hL N z g h1 h2 hz h3 h4 => ?_⟩
  have hL1 : 1 ≤ L := by linarith [sq_nonneg (B / (η * c₁))]
  have hL0 : 0 < L := by linarith
  have hN : 0 ≤ N := le_trans (by positivity) h1
  have hsN : √N ≤ 1 + N := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = 1 / L := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hL0]; exact hL1
  have hrL : r * L = 1 := by rw [hr]; field_simp
  have e2 : ∀ x, x / L ^ 2 = x * r ^ 2 := fun x => by rw [hr]; field_simp
  have e3 : ∀ x, x / L ^ 3 = x * r ^ 3 := fun x => by rw [hr]; field_simp
  have e1 : Y / L = Y * r := by rw [hr]; field_simp
  rw [e2, e3, e1] at h3
  rw [e3] at h4
  rw [e2]
  obtain ⟨m, hm⟩ : ∃ m, m = N * r := ⟨_, rfl⟩
  have m1 : c₁ ≤ m := by rw [hm]; calc c₁ = c₁ * L * r := by rw [mul_assoc, mul_comm L, hrL, mul_one]
                                _ ≤ _ := mul_le_mul_of_nonneg_right h1 hr0.le
  have m2 : m ≤ C₁ := by rw [hm]; calc N * r ≤ C₁ * L * r := mul_le_mul_of_nonneg_right h2 hr0.le
                                _ = C₁ := by rw [mul_assoc, mul_comm L, hrL, mul_one]
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr3 : r ^ 3 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
  have t1 : C * r ^ 3 * √N ≤ C * (1 + C₁) * r ^ 2 := by
    have : r ^ 3 * √N ≤ (1 + C₁) * r ^ 2 := by
      calc r ^ 3 * √N ≤ r ^ 3 * (1 + N) := mul_le_mul_of_nonneg_left hsN (by positivity)
        _ = r ^ 3 + r ^ 2 * m := by rw [hm]; ring
        _ ≤ r ^ 2 + r ^ 2 * C₁ := add_le_add hr3 (mul_le_mul_of_nonneg_left m2 (by positivity))
        _ = _ := by ring
    calc _ = C * (r ^ 3 * √N) := by ring
      _ ≤ C * ((1 + C₁) * r ^ 2) := mul_le_mul_of_nonneg_left this hC
      _ = _ := by ring
  have t2 : C₃ * r ^ 3 * N ≤ C₃ * C₁ * r ^ 2 := by
    calc _ = C₃ * r ^ 2 * m := by rw [hm]; ring
      _ ≤ C₃ * r ^ 2 * C₁ := mul_le_mul_of_nonneg_left m2 (by positivity)
      _ = _ := by ring
  have t3 : X * r ^ 2 * N ≤ X * C₁ * r := by
    calc _ = X * r * m := by rw [hm]; ring
      _ ≤ X * r * C₁ := mul_le_mul_of_nonneg_left m2 (by positivity)
      _ = _ := by ring
  have t4 : C * (Y * r) * z ≤ c / 2 * z ^ 2 + C ^ 2 * Y ^ 2 / (2 * c) * r ^ 2 := by
    have : 0 ≤ (c * z - C * Y * r) ^ 2 / (2 * c) := by positivity
    have e : (c * z - C * Y * r) ^ 2 / (2 * c) = c / 2 * z ^ 2 + C ^ 2 * Y ^ 2 / (2 * c) * r ^ 2 - C * (Y * r) * z := by field_simp; ring
    linarith
  have t5 : z ^ 2 ≤ K * r := by
    have u1 : 0 ≤ C * (1 + C₁) := by positivity
    have u2 : 0 ≤ C₃ * C₁ := by positivity
    have u3 : 0 ≤ C ^ 2 * Y ^ 2 / (2 * c) := by positivity
    have v1 := mul_le_mul_of_nonneg_left hr2 u1
    have v2 := mul_le_mul_of_nonneg_left hr2 u2
    have v3 := mul_le_mul_of_nonneg_left hr2 u3
    have h5 : c / 2 * z ^ 2 ≤ (A + C ^ 2 * Y ^ 2 / (2 * c)) * r := by rw [hA]; linear_combination h4 + h3 + t1 + t2 + t3 + t4 + v1 + v2 + v3
    calc z ^ 2 = 2 / c * (c / 2 * z ^ 2) := by field_simp
      _ ≤ 2 / c * ((A + C ^ 2 * Y ^ 2 / (2 * c)) * r) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by rw [hK]; ring
  have t6 : z ≤ √K * √r := by rw [← Real.sqrt_mul hK0]; exact Real.le_sqrt_of_sq_le t5
  have hsr : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have hsr0 : 0 < √r := Real.sqrt_pos.2 hr0
  have hsr1 : √r ≤ 1 := Real.sqrt_le_one.2 hr1
  have t7 : B * √r ≤ η * c₁ := by
    have k : B / (η * c₁) ≤ √L := Real.le_sqrt_of_sq_le (by linarith)
    have k2 : √L * √r = 1 := by rw [← Real.sqrt_mul hL0.le, mul_comm, hrL, Real.sqrt_one]
    rw [div_le_iff₀ (by positivity)] at k
    calc B * √r ≤ √L * (η * c₁) * √r := mul_le_mul_of_nonneg_right k hsr0.le
      _ = η * c₁ * (√L * √r) := by ring
      _ = _ := by rw [k2, mul_one]
  have t8 : C * (Y * r) * z + C * (1 + C₁) * r ^ 2 ≤ η * r ^ 2 * N := by
    have w1 : C * (Y * r) * z ≤ C * Y * √K * √r * r := by
      calc _ = C * Y * r * z := by ring
        _ ≤ C * Y * r * (√K * √r) := mul_le_mul_of_nonneg_left t6 (by positivity)
        _ = _ := by ring
    have w2 : C * (1 + C₁) * r ^ 2 ≤ C * (1 + C₁) * √r * r := by
      have : r ≤ √r := by
        calc r = √r * √r := (Real.mul_self_sqrt hr0.le).symm
          _ ≤ √r * 1 := mul_le_mul_of_nonneg_left hsr1 hsr0.le
          _ = √r := mul_one _
      calc _ = C * (1 + C₁) * r * r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hr0.le
    have w3 : η * c₁ * r ≤ η * r ^ 2 * N := by
      calc η * c₁ * r ≤ η * m * r := by gcongr
        _ = _ := by rw [hm]; ring
    have w4 := mul_le_mul_of_nonneg_right t7 hr0.le
    rw [hB] at w4
    linear_combination w1 + w2 + w3 + w4
  linear_combination h3 + t1 + t8

end PairingMeasurements.Spec

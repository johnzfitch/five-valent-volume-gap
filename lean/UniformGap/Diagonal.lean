/-
"A Uniform Volume Gap at Equal Weights", Section 2.2 and Lemma 2.1 (matrix part): the grid matrix is `D Z D`, and the size of the
diagonal `D`, equations (3), (4), (5).
-/
import UniformGap.DiagonalSites

namespace UniformGap

open VolumeGap Finset

variable (c : Spins)

/-! ### Helpers -/

lemma pairLinkSq_eq_linkSq (a b : ℕ) (l : ℝ) :
    pairLinkSq a b l = linkSq (((a : ℝ) + b) / 2 + 1) (|(a : ℝ) - b| / 2) l := by
  unfold pairLinkSq linkSq
  rw [div_pow |(a : ℝ) - b|, sq_abs, ← div_pow]

/-- A link of the first axis between two sites is `√D² x √D²`. -/
lemma gridX_eq_DZD {c : Spins} {p q : ℤ × ℤ} (hp : p ∈ c.sites) (hq : q ∈ c.sites)
    (h1 : p.1 = q.1 + 2) (h2 : p.2 = q.2) :
    gridX c.S c.a₂ c.a₃ p = √(c.Dsq p) * c.linkX p * √(c.Dsq q) := by
  obtain ⟨r, s, t, e1, e2, e3⟩ := site_coords hq
  obtain ⟨r', s', t', f1, f2, f3⟩ := site_coords hp
  obtain rfl : r' = r + 1 := by omega
  obtain rfl : s' = s + 1 := by omega
  obtain ⟨t, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  obtain rfl : t' = t := by omega
  have g1 : (p.1 : ℝ) + p.2 = c.S + 2 * (r + 1 : ℕ) := by exact_mod_cast f2
  have g2 : (p.1 : ℝ) - p.2 = (s + 1 : ℕ) - t' := by exact_mod_cast f3
  have g3 : (c.S : ℝ) = (s + 1 : ℕ) + t' := by exact_mod_cast f1.symm
  have key : gridF (c.S / 2) (((p.1 : ℝ) - p.2) / 2 - 1 / 2) *
      gridG (c.S / 2) (((p.1 : ℝ) + p.2) / 2) = c.Dsq p * c.Dsq q := by
    rw [Dsq_of_coords f1 f2 f3, Dsq_of_coords e1 e2 e3, dd_mul_x, g1, g2, g3]
    unfold gridF gridG; push_cast; ring
  unfold gridX
  rw [key, Real.sqrt_mul (Dsq_pos hp).le, pairLinkSq_eq_linkSq]
  unfold Spins.linkX Spins.a Spins.m el
  ring

/-- A link of the second axis between two sites is `√D² y √D²`. -/
lemma gridD_eq_DZD {c : Spins} {p q : ℤ × ℤ} (hp : p ∈ c.sites) (hq : q ∈ c.sites)
    (h1 : p.1 = q.1) (h2 : p.2 = q.2 + 2) :
    gridD c.S c.a₄ c.a₅ p = √(c.Dsq p) * c.linkY p * √(c.Dsq q) := by
  obtain ⟨r, s, t, e1, e2, e3⟩ := site_coords hq
  obtain ⟨r', s', t', f1, f2, f3⟩ := site_coords hp
  obtain rfl : r' = r + 1 := by omega
  obtain rfl : t' = t + 1 := by omega
  obtain ⟨s, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  obtain rfl : s' = s := by omega
  have g1 : (p.1 : ℝ) + p.2 = c.S + 2 * (r + 1 : ℕ) := by exact_mod_cast f2
  have g2 : (p.1 : ℝ) - p.2 = s' - (t + 1 : ℕ) := by exact_mod_cast f3
  have g3 : (c.S : ℝ) = s' + (t + 1 : ℕ) := by exact_mod_cast f1.symm
  have key : gridF (c.S / 2) (((p.1 : ℝ) - p.2) / 2 + 1 / 2) *
      gridG (c.S / 2) (((p.1 : ℝ) + p.2) / 2) = c.Dsq p * c.Dsq q := by
    rw [Dsq_of_coords f1 f2 f3, Dsq_of_coords e1 e2 e3, dd_swap, dd_swap r, dd_mul_x, g1, g2, g3]
    unfold gridF gridG; push_cast; ring
  unfold gridD
  rw [key, Real.sqrt_mul (Dsq_pos hp).le, pairLinkSq_eq_linkSq]
  unfold Spins.linkY Spins.b Spins.n ek
  ring

/-- `D⁴ ≥ (u - J + 1/2)(u + J + 3/2)(J + d + 1/2)(J - d + 1/2)`. -/
lemma dd_sq_ge (r s t : ℕ) :
    ((r : ℝ) + 1 / 2) * (r + s + t + 3 / 2) * ((s + 1 / 2) * (t + 1 / 2)) ≤ dd r s t ^ 2 := by
  have h1 := le_gam_sq (t := (r : ℝ) / 2) (by positivity)
  have h2 := le_gam_sq (t := ((r + s + t + 1 : ℕ) : ℝ) / 2) (by positivity)
  have h3 := le_gam_sq (t := (s : ℝ) / 2) (by positivity)
  have h4 := le_gam_sq (t := (t : ℝ) / 2) (by positivity)
  calc _ = 16 * (((r : ℝ) / 2 + 1 / 4) * (((r + s + t + 1 : ℕ) : ℝ) / 2 + 1 / 4) *
        (((s : ℝ) / 2 + 1 / 4) * ((t : ℝ) / 2 + 1 / 4))) := by push_cast; ring
    _ ≤ 16 * (gam (r / 2) ^ 2 * gam ((r + s + t + 1 : ℕ) / 2) ^ 2 *
        (gam (s / 2) ^ 2 * gam (t / 2) ^ 2)) := by gcongr
    _ = _ := by unfold dd; ring

lemma dd_sq_le (r s t : ℕ) :
    dd r s t ^ 2 ≤ ((r : ℝ) + 1) * (r + s + t + 2) * (s + 1) * (t + 1) := by
  have h1 := gam_sq_le (t := (r : ℝ) / 2) (by positivity)
  have h2 := gam_sq_le (t := ((r + s + t + 1 : ℕ) : ℝ) / 2) (by positivity)
  have h3 := gam_sq_le (t := (s : ℝ) / 2) (by positivity)
  have h4 := gam_sq_le (t := (t : ℝ) / 2) (by positivity)
  calc _ = 16 * (gam (r / 2) ^ 2 * gam ((r + s + t + 1 : ℕ) / 2) ^ 2 *
        (gam (s / 2) ^ 2 * gam (t / 2) ^ 2)) := by unfold dd; ring
    _ ≤ 16 * (((r : ℝ) / 2 + 1 / 2) * (((r + s + t + 1 : ℕ) : ℝ) / 2 + 1 / 2) *
        (((s : ℝ) / 2 + 1 / 2) * ((t : ℝ) / 2 + 1 / 2))) := by gcongr
    _ = _ := by push_cast; ring

/-- Two of the ratios `γ(t)²/(t + 1/2)`, one of them at a positive argument. -/
lemma ratio_pair {s t : ℕ} (h : 1 ≤ s + t) :
    3 / (2 * Real.pi) * (((s : ℝ) / 2 + 1 / 2) * (t / 2 + 1 / 2)) ≤
      gam (s / 2) ^ 2 * gam (t / 2) ^ 2 := by
  have hp := Real.pi_pos
  have key : ∀ s t : ℕ, 1 ≤ s → 3 / (2 * Real.pi) * (((s : ℝ) / 2 + 1 / 2) * (t / 2 + 1 / 2)) ≤
      gam (s / 2) ^ 2 * gam (t / 2) ^ 2 := fun s t hs => by
    have h1 := ratio_one hs
    have h2 := ratio_zero t
    have h3 : 2 / Real.pi * ((t : ℝ) / 2 + 1 / 2) ≤ gam (t / 2) ^ 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hp]; linarith
    calc _ = (3 / 4 * ((s : ℝ) / 2 + 1 / 2)) * (2 / Real.pi * ((t : ℝ) / 2 + 1 / 2)) := by
          field_simp; ring
      _ ≤ _ := by gcongr
  rcases Nat.eq_zero_or_pos s with h0 | h0
  · have := key t s (by omega)
    rw [mul_comm ((t : ℝ) / 2 + 1 / 2), mul_comm (gam ((t : ℝ) / 2) ^ 2)] at this
    exact this
  · exact key s t h0

lemma dd_sq_ge_rho {r s t : ℕ} (h : 1 ≤ s + t) :
    ((r : ℝ) + 1) * (r + s + t + 2) * (s + 1) * (t + 1) / 4 ≤ dd r s t ^ 2 := by
  have hp := Real.pi_pos
  have hp' := Real.pi_lt_d2
  have h' : (1 : ℝ) ≤ s + t := by exact_mod_cast h
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 := ratio_zero r
  have h1' : 2 / Real.pi * ((r : ℝ) / 2 + 1 / 2) ≤ gam (r / 2) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]; linarith
  have h2 := ratio_two (t := ((r + s + t + 1 : ℕ) : ℝ) / 2) (by push_cast; linarith)
  have h3 := ratio_pair h
  have hc : 1 / 4 ≤ 2 / Real.pi * (5 / 6) * (3 / (2 * Real.pi)) := by
    rw [show 2 / Real.pi * (5 / 6) * (3 / (2 * Real.pi)) = 5 / 2 / (Real.pi * Real.pi) by
      field_simp; norm_num, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  calc _ = 1 / 4 * (16 * (((r : ℝ) / 2 + 1 / 2) * (((r + s + t + 1 : ℕ) : ℝ) / 2 + 1 / 2) *
        (((s : ℝ) / 2 + 1 / 2) * ((t : ℝ) / 2 + 1 / 2)))) := by push_cast; ring
    _ ≤ (2 / Real.pi * (5 / 6) * (3 / (2 * Real.pi))) * _ := by gcongr
    _ = 16 * ((2 / Real.pi * ((r : ℝ) / 2 + 1 / 2)) *
        (5 / 6 * (((r + s + t + 1 : ℕ) : ℝ) / 2 + 1 / 2)) *
        (3 / (2 * Real.pi) * (((s : ℝ) / 2 + 1 / 2) * (t / 2 + 1 / 2)))) := by ring
    _ ≤ 16 * (gam (r / 2) ^ 2 * gam ((r + s + t + 1 : ℕ) / 2) ^ 2 *
        (gam (s / 2) ^ 2 * gam (t / 2) ^ 2)) := by gcongr
    _ = _ := by unfold dd; ring

/-- The four kinds of steps, up to `d → -d`. At most three arguments of `γ` increase. -/
lemma dd_step (r s t : ℕ) :
    dd (r + 1) (s + 1) t ≤ 4 * dd r s (t + 1) ∧ dd r s (t + 1) ≤ 4 * dd (r + 1) (s + 1) t := by
  have hp := Real.pi_gt_three
  have hp' := Real.pi_lt_d2
  have hr := gam_half_nat_pos r
  have hs := gam_half_nat_pos s
  have ht := gam_half_nat_pos t
  have hu := gam_half_nat_pos (r + s + t + 2)
  have hr' := gam_half_nat_pos (r + 1)
  have hs' := gam_half_nat_pos (s + 1)
  have ht' := gam_half_nat_pos (t + 1)
  have hu' := gam_half_nat_pos (r + s + t + 2 + 1)
  have r1 := gam_nat_le r
  have r2 := gam_nat_succ_le r
  have s1 := gam_nat_le s
  have s2 := gam_nat_succ_le s
  have t1 := gam_nat_le t
  have t2 := gam_nat_succ_le t
  have u1 := gam_nat_le (r + s + t + 2)
  have u2 := gam_nat_succ_le (r + s + t + 2)
  have h3 : (Real.pi / 2) ^ 3 ≤ 4 :=
    (pow_le_pow_left₀ (by positivity) (show Real.pi / 2 ≤ 1.575 by linarith) 3).trans
      (by norm_num)
  unfold dd
  rw [show r + 1 + (s + 1) + t + 1 = r + s + t + 2 + 1 by ring,
    show r + s + (t + 1) + 1 = r + s + t + 2 by ring]
  constructor
  · calc _ ≤ 4 * (Real.pi / 2 * gam ((r : ℝ) / 2) *
          (Real.pi / 2 * gam ((r + s + t + 2 : ℕ) / 2)) *
          (Real.pi / 2 * gam ((s : ℝ) / 2) * gam ((t + 1 : ℕ) / 2))) := by gcongr
      _ = (Real.pi / 2) ^ 3 * (4 * (gam ((r : ℝ) / 2) * gam ((r + s + t + 2 : ℕ) / 2) *
          (gam ((s : ℝ) / 2) * gam ((t + 1 : ℕ) / 2)))) := by ring
      _ ≤ _ := by gcongr
  · calc _ ≤ 4 * (gam ((r + 1 : ℕ) / 2) * gam ((r + s + t + 2 + 1 : ℕ) / 2) *
          (gam ((s + 1 : ℕ) / 2) * (Real.pi / 2 * gam ((t : ℝ) / 2)))) := by gcongr
      _ = Real.pi / 2 * (4 * (gam ((r + 1 : ℕ) / 2) * gam ((r + s + t + 2 + 1 : ℕ) / 2) *
          (gam ((s + 1 : ℕ) / 2) * gam ((t : ℝ) / 2)))) := by ring
      _ ≤ _ := by gcongr; linarith

/-- The algebra of (5). -/
lemma prod_lower {A C E X m : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C) (hE : 1 ≤ E) (hX : X ≤ A + C + E)
    (h1 : 2 * m ≤ A + C) (h2 : 2 * m ≤ A + E) (h3 : 2 * m ≤ C + E) (hm : 0 ≤ m) :
    X / 4 * m ≤ A * C * E := by
  have key : ∀ A C E : ℝ, 1 ≤ A → 1 ≤ C → 1 ≤ E → X ≤ A + C + E → 2 * m ≤ C + E →
      C ≤ A → E ≤ A → X / 4 * m ≤ A * C * E := by
    intro A C E hA hC hE hX h3 h4 h5
    have e1 : C + E - 1 ≤ C * E := by nlinarith [mul_nonneg (sub_nonneg.2 hC) (sub_nonneg.2 hE)]
    have e2 : 3 / 4 * m ≤ C * E := by
      rcases le_total m (4 / 5) with h | h <;> nlinarith
    calc X / 4 * m ≤ 3 * A / 4 * m := by gcongr; linarith
      _ = A * (3 / 4 * m) := by ring
      _ ≤ A * (C * E) := by gcongr
      _ = _ := by ring
  rcases le_total C A with h | h
  · rcases le_total E A with h' | h'
    · exact key A C E hA hC hE hX h3 h h'
    · linarith [key E A C hE hA hC (by linarith) h1 h' (h.trans h')]
  · rcases le_total E C with h' | h'
    · linarith [key C A E hC hA hE (by linarith) h2 h h']
    · linarith [key E A C hE hA hC (by linarith) h1 (h.trans h') h']

/-! ### FROZEN statements -/

/-- `γ(t) γ(t + 1/2) = t + 1/2`. -/
theorem gam_mul_gam {t : ℝ} (ht : 0 ≤ t) : gam t * gam (t + 1 / 2) = t + 1 / 2 :=
  gam_mul_gam_half ht

/-- **Lemma 2.1, matrix part.** The matrix of `i A_{α,β}` on the grid is `D Z D`, with the links of the
first axis multiplied by `|α|` and those of the second by `|β|`. For `α = β = 1` it is `4T`. -/
theorem gridMatrix_eq_DZD (α β : ℝ) (p q : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) :
    gridMatrix α β c.S c.a₂ c.a₃ c.a₄ c.a₅ p q =
      √(c.Dsq p) * linkKernel (fun r => |α| * c.linkX r) (fun r => |β| * c.linkY r) p q *
        √(c.Dsq q) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  unfold gridMatrix gridEntry linkKernel
  dsimp only
  split_ifs with h1 h2 h3 h4
  · rw [gridX_eq_DZD hq hp h1.1 h1.2]; ring
  · rw [gridX_eq_DZD hp hq h2.1 h2.2]; ring
  · rw [gridD_eq_DZD hq hp h3.1 h3.2]; ring
  · rw [gridD_eq_DZD hp hq h4.1 h4.2]; ring
  · ring

/-- **Equation (4)**, for a retained site. -/
theorem diag_bounds (hS : 1 ≤ c.S) {p : ℤ × ℤ} (hp : p ∈ c.sites) :
    c.rho p / 2 ≤ c.Dsq p ∧ c.Dsq p ≤ c.rho p ∧ c.J ≤ c.Dsq p ∧ (eu p + 1) / 2 ≤ c.Dsq p ∧
      eu p - c.J ≤ c.fU (eu p) ∧ c.fU (eu p) ≤ eu p + 2 := by
  obtain ⟨r, s, t, h1, h2, h3⟩ := site_coords hp
  have hst : 1 ≤ s + t := by omega
  have hst' : (1 : ℝ) ≤ s + t := by exact_mod_cast hst
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [rho_of_coords h1 h2 h3, Dsq_of_coords h1 h2 h3, eu_of_coords h2, ← eu_of_coords h2,
    fU_of_coords h1 h2, eu_of_coords h2, J_of_coords h1]
  have hd := dd_pos r s t
  have hlow := dd_sq_ge r s t
  have hx : ((s : ℝ) + t) / 2 + 1 / 4 ≤ (s + 1 / 2) * (t + 1 / 2) := by nlinarith
  have hlow' : ((r : ℝ) + 1 / 2) * (r + s + t + 3 / 2) * (((s : ℝ) + t) / 2 + 1 / 4) ≤
      dd r s t ^ 2 := le_trans (by gcongr) hlow
  have g1 := gam_half_nat_pos r
  have g2 := gam_half_nat_pos (r + s + t + 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ two_pos]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := dd_sq_ge_rho (r := r) hst
    nlinarith
  · exact Real.le_sqrt_of_sq_le (dd_sq_le r s t)
  · refine le_of_sq_le_sq ?_ hd.le
    refine le_trans ?_ hlow'
    calc _ ≤ ((0 : ℝ) + 1 / 2) * (0 + s + t + 3 / 2) * (((s : ℝ) + t) / 2 + 1 / 4) := by
          nlinarith
      _ ≤ _ := by gcongr
  · refine le_of_sq_le_sq ?_ hd.le
    refine le_trans ?_ hlow'
    have e : (((s : ℝ) + t) / 2 + r + 1 / 2) / 4 ≤
        ((r : ℝ) + 1 / 2) * (((s : ℝ) + t) / 2 + 1 / 4) := by nlinarith [mul_nonneg hr hs, mul_nonneg hr ht]
    calc _ ≤ ((((s : ℝ) + t) / 2 + r + 1 / 2) / 4) * (r + s + t + 3 / 2) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right e (by positivity)
      _ = _ := by ring
  · refine le_of_sq_le_sq ?_ (by positivity)
    have e1 := le_gam_sq (t := (r : ℝ) / 2) (by positivity)
    have e2 := le_gam_sq (t := ((r + s + t + 1 : ℕ) : ℝ) / 2) (by positivity)
    have e3 := mul_le_mul e1 e2 (by positivity) (by positivity)
    push_cast at *
    nlinarith
  · refine le_of_sq_le_sq ?_ (by positivity)
    have e1 := gam_sq_le (t := (r : ℝ) / 2) (by positivity)
    have e2 := gam_sq_le (t := ((r + s + t + 1 : ℕ) : ℝ) / 2) (by positivity)
    have e3 := mul_le_mul e1 e2 (by positivity) (by positivity)
    push_cast at *
    nlinarith

/-- **Equation (4)**, adjacent sites: `D_i / D_j ≤ 2`. -/
theorem diag_adjacent (hS : 1 ≤ c.S) {p q : ℤ × ℤ} (hp : p ∈ c.sites) (hq : q ∈ c.sites)
    (hpq : (q.1 = p.1 + 2 ∨ q.1 = p.1 - 2) ∧ q.2 = p.2 ∨
      q.1 = p.1 ∧ (q.2 = p.2 + 2 ∨ q.2 = p.2 - 2)) : c.Dsq p ≤ 4 * c.Dsq q := by
  obtain ⟨r, s, t, h1, h2, h3⟩ := site_coords hp
  obtain ⟨r', s', t', f1, f2, f3⟩ := site_coords hq
  rw [Dsq_of_coords h1 h2 h3, Dsq_of_coords f1 f2 f3]
  rcases hpq with ⟨h | h, h'⟩ | ⟨h', h | h⟩
  · obtain rfl : r' = r + 1 := by omega
    obtain rfl : s' = s + 1 := by omega
    obtain rfl : t = t' + 1 := by omega
    exact (dd_step r s t').2
  · obtain rfl : r = r' + 1 := by omega
    obtain rfl : s = s' + 1 := by omega
    obtain rfl : t' = t + 1 := by omega
    exact (dd_step r' s' t).1
  · obtain rfl : r' = r + 1 := by omega
    obtain rfl : t' = t + 1 := by omega
    obtain rfl : s = s' + 1 := by omega
    rw [dd_swap, dd_swap (r + 1)]
    exact (dd_step r t s').2
  · obtain rfl : r = r' + 1 := by omega
    obtain rfl : t = t' + 1 := by omega
    obtain rfl : s' = s + 1 := by omega
    rw [dd_swap, dd_swap r']
    exact (dd_step r' t' s).1

/-- **Equation (5).** -/
theorem rho_lower (hS : 1 ≤ c.S) {p : ℤ × ℤ} (hp : p ∈ c.sites) :
    1 / 2 * (ex p + c.h) * √(min (ex p) (min (ew p) c.h)) ≤ c.rho p := by
  obtain ⟨r, s, t, h1, h2, h3⟩ := site_coords hp
  have e1 := eu_of_coords h2
  have e2 := ed_of_coords h3
  have e3 := J_of_coords h1
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [rho_of_coords h1 h2 h3]
  have x1 : ex p = (r + s) / 2 + 1 := by unfold ex; unfold eu at e1; unfold ed at e2; linarith
  have x2 : ew p = (r + t) / 2 + 1 / 2 := by unfold ew; unfold eu at e1; unfold ed at e2; linarith
  have x3 : c.h = (s + t) / 2 + 1 / 2 := by unfold Spins.h; linarith
  have m1 := min_le_left (ex p) (min (ew p) c.h)
  have m2 := (min_le_right (ex p) (min (ew p) c.h)).trans (min_le_left _ _)
  have m3 := (min_le_right (ex p) (min (ew p) c.h)).trans (min_le_right _ _)
  have m0 : 0 ≤ min (ex p) (min (ew p) c.h) :=
    le_min (by rw [x1]; positivity) (le_min (by rw [x2]; positivity) (by rw [x3]; positivity))
  have hX : 0 ≤ ex p + c.h := by rw [x1, x3]; positivity
  generalize min (ex p) (min (ew p) c.h) = m at *
  have key := prod_lower (A := (r : ℝ) + 1) (C := s + 1) (E := t + 1) (X := ex p + c.h) (m := m)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) m0
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt m0]
  calc _ = (ex p + c.h) * ((ex p + c.h) / 4 * m) := by ring
    _ ≤ (r + s + t + 2) * (((r : ℝ) + 1) * (s + 1) * (t + 1)) :=
      mul_le_mul (by linarith) key (by positivity) (by positivity)
    _ = _ := by ring

end UniformGap

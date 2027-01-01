/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: a state times a function of the point of the grid that vanishes above a fixed row: the limits, at the scale
`2 log M`, of the square of its norm and of its parts in the sectors `H = 2` and `H = -2` (`norm_lim`, `part_lim`).
-/
import PairingMeasurements.ProfRow
import PairingMeasurements.ProfMass

namespace PairingMeasurements.Prof

open Matrix VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave Filter Topology Finset PairingMeasurements.StateSite

variable {i : ℕ}

/-- The projected amplitude in one row. -/
noncomputable def amp (κ : ℤ × ℤ → ℝ) (l : ℕ) : ℝ := bd l * (κ (pt l (l - 1)) * lo l) + bu l * (κ (pt l (l + 1)) * hi l)

lemma rt_sq {b : ℕ} : rt b ^ 2 = 2 * Real.log ((b : ℝ) + 1) := Real.sq_sqrt (by have := Real.log_nonneg (show (1 : ℝ) ≤ b + 1 by linarith [b.cast_nonneg (α := ℝ)]); positivity)

lemma rt_nonneg (b : ℕ) : 0 ≤ rt b := Real.sqrt_nonneg _

lemma unit_scale {z c : ℂ} (hz : ‖z‖ = 1) {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ) * (z * c)‖ ^ 2 = r ^ 2 * ‖c‖ ^ 2 := by
  rw [norm_mul, norm_mul, hz, one_mul, Complex.norm_real, Real.norm_of_nonneg hr, mul_pow]

lemma unit_pair {z c d : ℂ} (hz : ‖z‖ = 1) (r : ℝ) : star ((r : ℂ) * (z * c)) * ((r : ℂ) * (z * d)) = ((r ^ 2 : ℝ) : ℂ) * (star c * d) := by
  have h : star z * z = 1 := by rw [Complex.star_def, Complex.conj_mul', hz]; simp
  have hr : star (r : ℂ) = r := by rw [Complex.star_def, Complex.conj_ofReal]
  rw [star_mul', star_mul', hr]
  push_cast
  linear_combination ((r : ℂ) ^ 2 * star c * d) * h

lemma fld_cut (κ : ℤ × ℤ → ℝ) (x : St i) (p : Gs (spins 2 0 x.1)) : cut κ x p = (κ p.1 : ℂ) * fld x p.1 := by rw [fld_on]; rfl

lemma cutY_off (κ : ℤ × ℤ → ℝ) (x : St i) {s : ℤ × ℤ} (h : s ∉ Gs (spins 2 0 x.1)) : cutY κ x s = 0 := by unfold cutY; exact ite_eq_right h

lemma cutY_top {κ : ℤ × ℤ → ℝ} {T : ℕ} (hκ : ∀ s : ℤ × ℤ, 2 * (T : ℤ) ≤ s.1 → κ s = 0) (x : St i) {s : ℤ × ℤ} (h : 2 * (T : ℤ) ≤ s.1) : cutY κ x s = 0 := by
  unfold cutY
  split_ifs
  · rw [hκ s h, hκ (s.1, s.2 + 2) h, hκ (s.1, s.2 - 2) h]; simp
  · rfl

variable {ζ : St i → ℂ} (hz : ∀ x, ‖ζ x‖ = 1) (hζ : ∀ l : ℕ,
    Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt l (l + 1)))) (Fl i) (𝓝 ((1 / √((l : ℝ) + 1) : ℝ) : ℂ)) ∧
    Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt (l + 1) l))) (Fl i) (𝓝 ((1 / √((l : ℝ) + 1) : ℝ) : ℂ)) ∧
    Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt (l + 1) (l + 1)))) (Fl i) (𝓝 0))

include hz hζ in
theorem norm_lim' {κ : ℤ × ℤ → ℝ} {T : ℕ} (hκ : ∀ s : ℤ × ℤ, 2 * (T : ℤ) ≤ s.1 → κ s = 0) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * ‖iso x.1 (cut κ x)‖ ^ 2) (Fl i) (𝓝 (∑ l ∈ range T, ((κ (pt l (l - 1)) * lo l) ^ 2 + (κ (pt l (l + 1)) * hi l) ^ 2))) := by
  have h : ∀ x : St i, rt x.1 ^ 2 * ‖iso x.1 (cut κ x)‖ ^ 2 = ∑ l ∈ range T, (‖(κ (pt l (l - 1)) : ℂ) * ((rt x.1 : ℂ) * (ζ x * fld x (pt l (l - 1))))‖ ^ 2 +
      ‖(κ (pt l l) : ℂ) * ((rt x.1 : ℂ) * (ζ x * fld x (pt l l)))‖ ^ 2 + ‖(κ (pt l (l + 1)) : ℂ) * ((rt x.1 : ℂ) * (ζ x * fld x (pt l (l + 1))))‖ ^ 2) := fun x => by
    have e := row_sum (b := x.1) (T := T) (fun s => ‖(κ s : ℂ) * ((rt x.1 : ℂ) * (ζ x * fld x s))‖ ^ 2) (fun s hs => by rw [fld_off hs]; simp) (fun s hs => by rw [hκ s hs]; simp)
    rw [← e, LinearIsometry.norm_map, EuclideanSpace.norm_sq_eq, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [norm_mul _ ((rt x.1 : ℂ) * _), mul_pow, unit_scale (hz x) (rt_nonneg _), fld_cut, norm_mul, mul_pow]
    ring
  simp_rw [h]
  refine tendsto_finsetSum _ fun l _ => ?_
  have a1 := (((row_dn hζ l).const_mul (κ (pt l (l - 1)) : ℂ)).norm.pow 2)
  have a2 := (((row_mid hζ l).const_mul (κ (pt l l) : ℂ)).norm.pow 2)
  have a3 := (((row_up hζ l).const_mul (κ (pt l (l + 1)) : ℂ)).norm.pow 2)
  have a4 := (a1.add a2).add a3
  rw [mul_zero, norm_zero, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, zero_pow two_ne_zero, add_zero] at a4
  exact a4

include hz hζ in
theorem square_lim' {κ : ℤ × ℤ → ℝ} {T : ℕ} (hκ : ∀ s : ℤ × ℤ, 2 * (T : ℤ) ≤ s.1 → κ s = 0) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * (‖toEuclideanLin (pairCas (spins 2 0 x.1) 0 4) (iso x.1 (cut κ x)) - (casR x.1 : ℂ) • iso x.1 (cut κ x)‖ / x.1) ^ 2) (Fl i)
      (𝓝 (∑ l ∈ range T, amp κ l ^ 2)) := by
  have h : ∀ x : St i, rt x.1 ^ 2 * (‖toEuclideanLin (pairCas (spins 2 0 x.1) 0 4) (iso x.1 (cut κ x)) - (casR x.1 : ℂ) • iso x.1 (cut κ x)‖ / x.1) ^ 2 =
      ∑ l ∈ range T, (‖(rt x.1 : ℂ) * (ζ x * (cutY κ x (pt l (l - 1)) / x.1))‖ ^ 2 + ‖(rt x.1 : ℂ) * (ζ x * (cutY κ x (pt l l) / x.1))‖ ^ 2 +
        ‖(rt x.1 : ℂ) * (ζ x * (cutY κ x (pt l (l + 1)) / x.1))‖ ^ 2) := fun x => by
    have e := row_sum (b := x.1) (T := T) (fun s => ‖(rt x.1 : ℂ) * (ζ x * (cutY κ x s / x.1))‖ ^ 2) (fun s hs => by rw [cutY_off κ x hs]; simp)
      (fun s hs => by rw [cutY_top hκ x hs]; simp)
    rw [← e, cut_cas, LinearIsometry.norm_map, div_pow, EuclideanSpace.norm_sq_eq, sum_div, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [unit_scale (hz x) (rt_nonneg _), norm_div, div_pow, Complex.norm_natCast]
  simp_rw [h]
  refine tendsto_finsetSum _ fun l _ => ?_
  have a4 := (((y_dn hζ κ l).norm.pow 2).add ((y_mid hζ κ l).norm.pow 2)).add ((y_up hζ κ l).norm.pow 2)
  rw [norm_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, zero_add, add_zero, neg_sq] at a4
  exact a4

include hz hζ in
theorem mean_lim' {κ : ℤ × ℤ → ℝ} {T : ℕ} (hκ : ∀ s : ℤ × ℤ, 2 * (T : ℤ) ≤ s.1 → κ s = 0) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * ((inner ℂ (iso x.1 (cut κ x)) (toEuclideanLin (pairCas (spins 2 0 x.1) 0 4) (iso x.1 (cut κ x)) - (casR x.1 : ℂ) • iso x.1 (cut κ x)) : ℂ).re / x.1)) (Fl i)
      (𝓝 0) := by
  have h : ∀ x : St i, ((rt x.1 ^ 2 * ((inner ℂ (iso x.1 (cut κ x)) (toEuclideanLin (pairCas (spins 2 0 x.1) 0 4) (iso x.1 (cut κ x)) - (casR x.1 : ℂ) • iso x.1 (cut κ x)) : ℂ).re / x.1)) : ℝ) =
      (∑ l ∈ range T, (star ((κ (pt l (l - 1)) : ℂ) * ((rt x.1 : ℂ) * (ζ x * fld x (pt l (l - 1))))) * ((rt x.1 : ℂ) * (ζ x * (cutY κ x (pt l (l - 1)) / x.1))) +
        star ((κ (pt l l) : ℂ) * ((rt x.1 : ℂ) * (ζ x * fld x (pt l l)))) * ((rt x.1 : ℂ) * (ζ x * (cutY κ x (pt l l) / x.1))) +
        star ((κ (pt l (l + 1)) : ℂ) * ((rt x.1 : ℂ) * (ζ x * fld x (pt l (l + 1))))) * ((rt x.1 : ℂ) * (ζ x * (cutY κ x (pt l (l + 1)) / x.1)))) : ℂ).re := fun x => by
    have e := row_sum (b := x.1) (T := T) (fun s => star ((κ s : ℂ) * ((rt x.1 : ℂ) * (ζ x * fld x s))) * ((rt x.1 : ℂ) * (ζ x * (cutY κ x s / x.1)))) (fun s hs => by
      rw [cutY_off κ x hs]; simp) (fun s hs => by rw [cutY_top hκ x hs]; simp)
    rw [← e, cut_cas, LinearIsometry.inner_map_map, PiLp.inner_apply]
    have e2 : ∀ p : Gs (spins 2 0 x.1), star ((κ p.1 : ℂ) * ((rt x.1 : ℂ) * (ζ x * fld x p.1))) * ((rt x.1 : ℂ) * (ζ x * (cutY κ x p.1 / x.1))) =
        ((rt x.1 ^ 2 / x.1 : ℝ) : ℂ) * inner ℂ (cut κ x p) (cutY κ x p.1) := fun p => by
      have hk : star (κ p.1 : ℂ) = κ p.1 := by rw [Complex.star_def, Complex.conj_ofReal]
      rw [star_mul', mul_assoc, unit_pair (hz x), fld_cut, RCLike.inner_apply, map_mul]
      change star (κ p.1 : ℂ) * _ = _ * (_ * (star (κ p.1 : ℂ) * star (fld x p.1)))
      push_cast; ring
    rw [sum_congr rfl fun p _ => e2 p, ← mul_sum, Complex.re_ofReal_mul]
    change _ = _ * (∑ p : Gs (spins 2 0 x.1), inner ℂ (cut κ x p) (cutY κ x p.1)).re
    ring
  simp_rw [h]
  rw [show (0 : ℝ) = ((∑ l ∈ range T, (0 : ℂ)) : ℂ).re by simp]
  refine (Complex.continuous_re.tendsto _).comp (tendsto_finsetSum _ fun l _ => ?_)
  have b1 := (((row_dn hζ l).const_mul (κ (pt l (l - 1)) : ℂ)).star).mul (y_dn hζ κ l)
  have b2 := (((row_mid hζ l).const_mul (κ (pt l l) : ℂ)).star).mul (y_mid hζ κ l)
  have b3 := (((row_up hζ l).const_mul (κ (pt l (l + 1)) : ℂ)).star).mul (y_up hζ κ l)
  have b4 := (b1.add b2).add b3
  rw [mul_zero, mul_zero, star_zero, zero_mul, mul_zero, add_zero, add_zero] at b4
  exact b4

theorem norm_lim {κ : ℤ × ℤ → ℝ} {T : ℕ} (hκ : ∀ s : ℤ × ℤ, 2 * (T : ℤ) ≤ s.1 → κ s = 0) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * ‖iso x.1 (cut κ x)‖ ^ 2) (Fl i) (𝓝 (∑ l ∈ range T, ((κ (pt l (l - 1)) * lo l) ^ 2 + (κ (pt l (l + 1)) * hi l) ^ 2))) := by
  obtain ⟨ζ, h1, h2⟩ := site_limit i
  exact norm_lim' h1 h2 hκ

/-- **The parts in the sectors.** -/
theorem part_lim {κ : ℤ × ℤ → ℝ} {T : ℕ} (hκ : ∀ s : ℤ × ℤ, 2 * (T : ℤ) ≤ s.1 → κ s = 0) {H : ℤ} (hH : H = 2 ∨ H = -2) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (sector (spins 2 0 x.1) H) (iso x.1 (cut κ x))‖ ^ 2) (Fl i) (𝓝 (1 / 2 * ∑ l ∈ range T, amp κ l ^ 2)) := by
  obtain ⟨ζ, h1, h2⟩ := site_limit i
  have a := mean_lim' h1 h2 hκ
  have b := square_lim' h1 h2 hκ
  have c0 : Tendsto (fun x : St i => 1 + 2 / (x.1 : ℝ)) (Fl i) (𝓝 1) := by simpa using (lim_base (i := i) (inv_top 2)).const_add 1
  have c1 : Tendsto (fun x : St i => (rt x.1 ^ 2 * ((inner ℂ (iso x.1 (cut κ x)) (toEuclideanLin (pairCas (spins 2 0 x.1) 0 4) (iso x.1 (cut κ x)) - (casR x.1 : ℂ) • iso x.1 (cut κ x)) : ℂ).re / x.1) +
      rt x.1 ^ 2 * (‖toEuclideanLin (pairCas (spins 2 0 x.1) 0 4) (iso x.1 (cut κ x)) - (casR x.1 : ℂ) • iso x.1 (cut κ x)‖ / x.1) ^ 2) / ((1 + 2 / (x.1 : ℝ)) + (1 + 2 / (x.1 : ℝ)) ^ 2)) (Fl i)
      (𝓝 (1 / 2 * ∑ l ∈ range T, amp κ l ^ 2)) := by
    have := (a.add b).div (c0.add (c0.pow 2)) (by norm_num)
    have e : (0 + ∑ l ∈ range T, amp κ l ^ 2) / (1 + 1 ^ 2) = 1 / 2 * ∑ l ∈ range T, amp κ l ^ 2 := by ring
    rw [e] at this
    exact this
  have hs : ∀ᶠ x : St i in Fl i, ∃ m₁ m₂ : ℝ, ‖act (sector (spins 2 0 x.1) 2) (iso x.1 (cut κ x))‖ ^ 2 = m₁ ∧ ‖act (sector (spins 2 0 x.1) (-2)) (iso x.1 (cut κ x))‖ ^ 2 = m₂ ∧ 0 < (x.1 : ℝ) ∧
      (inner ℂ (iso x.1 (cut κ x)) (toEuclideanLin (pairCas (spins 2 0 x.1) 0 4) (iso x.1 (cut κ x)) - (casR x.1 : ℂ) • iso x.1 (cut κ x)) : ℂ).re = (x.1 + 2) * m₁ - x.1 * m₂ ∧
      ‖toEuclideanLin (pairCas (spins 2 0 x.1) 0 4) (iso x.1 (cut κ x)) - (casR x.1 : ℂ) • iso x.1 (cut κ x)‖ ^ 2 = (x.1 + 2) ^ 2 * m₁ + x.1 ^ 2 * m₂ := by
    filter_upwards [ev_base (eventually_ge_atTop 2)] with x hx
    obtain ⟨m₁, m₀, m₂, k1, -, k3, -, k5, k6⟩ := sector_moments hx (iso x.1 (cut κ x))
    refine ⟨m₁, m₂, ?_, ?_, by exact_mod_cast lt_of_lt_of_le two_pos hx, k5, k6⟩
    · rw [sector_eq]; push_cast; exact k1
    · rw [sector_eq]; push_cast; rw [← sub_eq_add_neg]; exact k3
  have main : Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (sector (spins 2 0 x.1) 2) (iso x.1 (cut κ x))‖ ^ 2) (Fl i) (𝓝 (1 / 2 * ∑ l ∈ range T, amp κ l ^ 2)) := by
    refine c1.congr' ?_
    filter_upwards [hs] with x ⟨m₁, m₂, k1, k2, hx, k5, k6⟩
    rw [k1, k5, div_pow, k6]
    field_simp
    ring
  rcases hH with rfl | rfl
  · exact main
  · have := (main.mul c0).sub a
    rw [mul_one, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [hs] with x ⟨m₁, m₂, k1, k2, hx, k5, k6⟩
    rw [k1, k2, k5]
    field_simp
    ring

end PairingMeasurements.Prof

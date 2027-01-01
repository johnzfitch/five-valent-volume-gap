/-
"The Other Conserved Quantity" (`conserved.tex`), Corollary 6.1, the limits `U(l)²`, part 7: the common spin one. The solution at the frequency zero vanishes on the
diagonal, and in the gauge of the grid it is constant next to the diagonal.
-/
import ConservedQuantity.ShareSum

namespace ConservedQuantity.Share

open TwoReflections TwoReflections.Left Filter Topology Finset

lemma grid_two {i k : ℤ} : OnGrid 2 (-(0 : ℕ)) (0 : ℕ) i k ↔ 0 ≤ i ∧ 0 ≤ k ∧ |i - k| ≤ 1 ∧ 1 ≤ i + k := by
  unfold OnGrid
  simp only [Nat.cast_zero, neg_zero, abs_zero, abs_le]
  constructor <;> intro h <;> omega

variable {t : Fun}

/-- The three equations for `J = 1` at the frequency zero. -/
structure Zero (t : Fun) : Prop where
  out : ∀ l : ℕ, (l + 1 : ℂ) * (2 * l) / (2 * l + 3) * t l l = (l + 1) * (2 * l + 4) / (2 * l + 1) * t (l + 1) (l + 1)
  same : ∀ l : ℕ, t (l + 1) l = t l (l + 1)
  src : ∀ l : ℕ, (l + 1 : ℂ) * (2 * l + 1) * (t (l + 1) l + t l (l + 1)) = (l + 2) * (2 * l + 5) * (t (l + 2) (l + 1) + t (l + 1) (l + 2))

lemma eq_lower {p : ℝ} {g : Fun} (h : IsLeft 2 (-(0 : ℕ)) (0 : ℕ) 2 (p * Complex.I) g) (l : ℕ) :
    (l + 1 : ℂ) * (2 * l) / (2 * l + 3) * g l l - (l + 1) * (2 * l + 4) / (2 * l + 1) * g (l + 1) (l + 1) = 2 * (p * Complex.I) * g (l + 1) l := by
  have h1 := h.eqM (l + 1) l (grid_two.2 ⟨by omega, by omega, by rw [abs_le]; omega, by omega⟩)
  have z1 : g ((l : ℤ) + 1 + 1) l = 0 := h.support _ _ fun h => by have := (grid_two.1 h).2.2.1; rw [abs_le] at this; omega
  have z2 : g ((l : ℤ) + 1) (l - 1) = 0 := h.support _ _ fun h => by have := (grid_two.1 h).2.2.1; rw [abs_le] at this; omega
  have d1 : (2 * l + 3 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * l + 3 ≠ 0)
  have d2 : (2 * l + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * l + 1 ≠ 0)
  unfold opM at h1
  rw [z1, z2, add_sub_cancel_right] at h1
  simp only [mW, mN, off] at h1
  push_cast at h1
  rw [← h1]
  norm_num
  rw [show (2 * ((l : ℂ) + 1) + 1) = 2 * l + 3 by ring]
  field_simp
  ring

lemma eq_upper {p : ℝ} {g : Fun} (h : IsLeft 2 (-(0 : ℕ)) (0 : ℕ) 2 (p * Complex.I) g) (l : ℕ) :
    (l + 1 : ℂ) * (2 * l) / (2 * l + 3) * g l l - (l + 1) * (2 * l + 4) / (2 * l + 1) * g (l + 1) (l + 1) = 2 * (p * Complex.I) * g l (l + 1) := by
  have h1 := h.eqM l (l + 1) (grid_two.2 ⟨by omega, by omega, by rw [abs_le]; omega, by omega⟩)
  have z1 : g ((l : ℤ) - 1) (l + 1) = 0 := h.support _ _ fun h => by have := (grid_two.1 h).2.2.1; rw [abs_le] at this; omega
  have z2 : g (l : ℤ) (l + 1 + 1) = 0 := h.support _ _ fun h => by have := (grid_two.1 h).2.2.1; rw [abs_le] at this; omega
  have d1 : (2 * l + 3 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * l + 3 ≠ 0)
  have d2 : (2 * l + 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * l + 1 ≠ 0)
  unfold opM at h1
  rw [z1, z2, add_sub_cancel_right] at h1
  simp only [mE, mS, off] at h1
  push_cast at h1
  rw [← h1]
  norm_num
  rw [show (2 * ((l : ℂ) + 1) + 1) = 2 * l + 3 by ring]
  field_simp
  ring

lemma eq_source {p : ℝ} {g : Fun} (h : IsLeft 2 (-(0 : ℕ)) (0 : ℕ) 2 (p * Complex.I) g) (l : ℕ) :
    2 * ((l + 1 : ℂ) * (2 * l + 1) * (g (l + 1) l + g l (l + 1)) - (l + 2) * (2 * l + 5) * (g (l + 2) (l + 1) + g (l + 1) (l + 2))) =
      2 * (p * Complex.I) * ((2 * l + 3) * g (l + 1) (l + 1)) := by
  have h1 := h.eqM (l + 1) (l + 1) (grid_two.2 ⟨by omega, by omega, by simp, by omega⟩)
  have d1 : (2 * l + 3 : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * l + 3 ≠ 0)
  unfold opM at h1
  rw [add_sub_cancel_right, show (l : ℤ) + 1 + 1 = l + 2 by ring] at h1
  simp only [mW, mE, mS, mN, off] at h1
  push_cast at h1
  rw [mul_left_comm, ← h1]
  norm_num
  rw [show (2 * ((l : ℂ) + 1) + 1) = 2 * l + 3 by ring]
  field_simp
  ring

/-- The equations pass to the limit. -/
theorem zero_of_lim (ht : IsLim 2 2 t) : Zero t := by
  obtain ⟨h1, F, -, h2, -⟩ := ht
  have hex : ∀ p : ℝ, ∃ g, (∃ g, Near 2 2 F p g) → Near 2 2 F p g := fun p => by
    by_cases h : ∃ g, Near 2 2 F p g
    · obtain ⟨g, hg⟩ := h; exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using hex
  have hN : ∀ᶠ p in 𝓝[>] (0 : ℝ), Near 2 2 F p (g p) := h2.mono hg
  have hlim : ∀ i k, Tendsto (fun p => g p i k) (𝓝[>] 0) (𝓝 (t i k)) := fun i k => by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [h1 F i k δ hδ, hN] with p a b
    rw [dist_eq_norm]; exact a _ b
  have hp : Tendsto (fun p : ℝ => 2 * ((p : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun p : ℝ => 2 * ((p : ℂ) * Complex.I) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨fun l => ?_, fun l => ?_, fun l => ?_⟩
  · have a1 := ((hlim l l).const_mul ((l + 1 : ℂ) * (2 * l) / (2 * l + 3))).sub ((hlim (l + 1) (l + 1)).const_mul ((l + 1 : ℂ) * (2 * l + 4) / (2 * l + 1)))
    have a2 := hp.mul (hlim (l + 1) l)
    rw [zero_mul] at a2
    exact sub_eq_zero.1 (tendsto_nhds_unique_of_eventuallyEq a1 a2 (hN.mono fun p h => eq_lower h.1 l))
  · refine tendsto_nhds_unique_of_eventuallyEq (hlim (l + 1) l) (hlim l (l + 1)) ?_
    filter_upwards [hN, self_mem_nhdsWithin] with p h hp0
    have h3 := (eq_lower h.1 l).symm.trans (eq_upper h.1 l)
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero)) h3
    exact_mod_cast (ne_of_gt hp0)
  · have a1 := ((((hlim (l + 1) l).add (hlim l (l + 1))).const_mul ((l + 1 : ℂ) * (2 * l + 1))).sub
      (((hlim (l + 2) (l + 1)).add (hlim (l + 1) (l + 2))).const_mul ((l + 2 : ℂ) * (2 * l + 5)))).const_mul 2
    have a2 := hp.mul ((hlim (l + 1) (l + 1)).const_mul (2 * l + 3 : ℂ))
    rw [zero_mul] at a2
    have h3 := tendsto_nhds_unique_of_eventuallyEq a1 a2 (hN.mono fun p h => eq_source h.1 l)
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left two_ne_zero)

/-- The sources vanish. -/
lemma Zero.diag_zero (h : Zero t) (l : ℕ) : t (l + 1) (l + 1) = 0 := by
  have d : ∀ l : ℕ, ((l + 1 : ℂ) * (2 * l + 4) / (2 * l + 1)) ≠ 0 := fun l =>
    div_ne_zero (mul_ne_zero (by exact_mod_cast (by omega : l + 1 ≠ 0)) (by exact_mod_cast (by omega : 2 * l + 4 ≠ 0))) (by exact_mod_cast (by omega : 2 * l + 1 ≠ 0))
  induction l with
  | zero =>
    have h1 := h.out 0
    rw [Nat.cast_zero, mul_zero, mul_zero, zero_div, zero_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (by simp)
  | succ l ih =>
    have h1 := h.out (l + 1)
    push_cast at h1
    rw [ih, mul_zero] at h1
    have h2 := (mul_eq_zero.1 h1.symm).resolve_left (by have := d (l + 1); push_cast at this; exact this)
    push_cast
    exact h2

/-- Next to the diagonal the solution is `c / (l (2l - 1) (2l + 1))`. -/
lemma Zero.const (h : Zero t) (l : ℕ) : (l + 1 : ℂ) * (2 * l + 1) * (2 * l + 3) * t (l + 1) l = 3 * t 1 0 := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    have h1 := h.src l
    have h2 := h.same (l + 1)
    push_cast at h2 ⊢
    rw [show (l : ℤ) + 1 + 1 = l + 2 by ring] at h2 ⊢
    rw [← h.same l, ← h2] at h1
    rw [← ih]
    linear_combination -(2 * l + 3 : ℂ) / 2 * h1

lemma gsq_two (l : ℕ) : √(Mode.gsq 2 0 0 (l + 1) l) = √2 * ((l + 1) * (2 * l + 1) * (2 * l + 3)) ∧ √(Mode.gsq 2 0 0 l (l + 1)) = √2 * ((l + 1) * (2 * l + 1) * (2 * l + 3)) := by
  have e : Mode.gsq 2 0 0 (l + 1) l = 2 * (((l : ℝ) + 1) * (2 * l + 1) * (2 * l + 3)) ^ 2 := by
    unfold Mode.gsq Mode.asc; simp [prod_range_succ]; ring
  have e' : Mode.gsq 2 0 0 l (l + 1) = 2 * (((l : ℝ) + 1) * (2 * l + 1) * (2 * l + 3)) ^ 2 := by
    unfold Mode.gsq Mode.asc; simp [prod_range_succ]; ring
  constructor
  · rw [e, Real.sqrt_mul two_pos.le, Real.sqrt_sq (by positivity)]
  · rw [e', Real.sqrt_mul two_pos.le, Real.sqrt_sq (by positivity)]

/-- In the gauge of the grid the solution is constant next to the diagonal. -/
lemma lat_const (h : Zero t) (l : ℕ) : Mode.lat 2 0 0 t (l + 1) l = √2 * (3 * t 1 0) ∧ Mode.lat 2 0 0 t l (l + 1) = √2 * (3 * t 1 0) := by
  have h1 := h.const l
  obtain ⟨e1, e2⟩ := gsq_two l
  unfold Mode.lat Mode.tv
  have z : ((2 % 2 : ℕ) : ℝ) / 2 = 0 := by norm_num
  rw [z]
  push_cast
  rw [add_zero, add_zero, e1, e2, ← h.same l, ← h1]
  push_cast
  constructor <;> ring

lemma profile_two (n : ℕ) : profile 2 2 n = (2 : ℕ).choose n := by
  unfold profile
  norm_num [Polynomial.coeff_one_add_X_pow]

lemma kappa_two : Mode.kappa 2 2 = 4 := by
  unfold Mode.kappa
  simp only [profile_two, sum_range_succ, sum_range_zero]
  norm_num [Nat.choose]

/-- The constant is two. -/
lemma lat_two (ht : IsLim 2 2 t) : ((√2 : ℝ) : ℂ) * (3 * t 1 0) = 2 := by
  have h := zero_of_lim ht
  obtain ⟨-, F, -, -, h3⟩ := ht
  have key : ∀ l : ℕ, ‖((√2 : ℝ) : ℂ) * (3 * t 1 0) - 2‖ ≤ F * rowN 2 (l + 1) l ^ (-(3 / 4) : ℝ) := fun l => by
    have h4 := h3 (l + 1) l (grid_two.2 ⟨by omega, by omega, by rw [abs_le]; omega, by omega⟩)
    rw [(lat_const h l).1] at h4
    have e : w0 2 2 (Left.diag 2 ((l : ℤ) + 1) l) = 2 := by
      have : Left.diag 2 ((l : ℤ) + 1) l = 2 := by unfold Left.diag; omega
      rw [this]; unfold w0; rw [profile_two]; norm_num [Nat.choose]
    rwa [e] at h4
  have hrow : Tendsto (fun l : ℕ => F * rowN 2 (l + 1) l ^ (-(3 / 4) : ℝ)) atTop (𝓝 0) := by
    have h5 := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 3 / 4 by norm_num)).comp (tendsto_atTop_mono (fun l : ℕ => (?_ : (l : ℝ) ≤ rowN 2 (l + 1) l)) tendsto_natCast_atTop_atTop)).const_mul F
    · rw [mul_zero] at h5; exact h5
    · unfold rowN; push_cast; norm_num; linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' hrow key))

/-- **The limits for the common spin one.** -/
theorem shareLim_one (ht : IsLim 2 2 t) (l : ℕ) : shareLim 2 2 t l = if l = 0 then 1 else (2 * (l : ℝ) + 1) / (l * (l + 1)) := by
  classical
  have h := zero_of_lim ht
  have hc := lat_two ht
  have a1 : ∀ l : ℕ, lim 2 2 t l (l + 1) ^ 2 = 1 / (l + 1) := fun l => by
    have hd : Mode.dia 2 (2 * (l : ℤ), 2 * ((l : ℤ) + 1)) = 0 := by unfold Mode.dia; dsimp only; omega
    have hr : Mode.row (2 * (l : ℤ), 2 * ((l : ℤ) + 1)) = l + 1 := by unfold Mode.row; push_cast; ring
    unfold lim
    rw [(lat_const h l).2, hc, kappa_two, hd, hr, mul_pow, mul_pow, Mode.wt_zero 2 (by positivity), Real.sq_sqrt (by norm_num)]
    norm_num; ring
  have a2 : ∀ l : ℕ, lim 2 2 t (l + 1 : ℕ) l ^ 2 = 1 / (l + 1) := fun l => by
    have hd : Mode.dia 2 (2 * ((l + 1 : ℕ) : ℤ), 2 * (l : ℤ)) = 2 := by unfold Mode.dia; dsimp only; omega
    have hr : Mode.row (2 * ((l + 1 : ℕ) : ℤ), 2 * (l : ℤ)) = l + 1 := by unfold Mode.row; push_cast; ring
    have hw : Mode.wt 2 2 ((l : ℝ) + 1) ^ 2 = 1 / (l + 1) := by
      unfold Mode.wt
      rw [Nat.choose_self, Nat.cast_one, Real.sqrt_one, inv_one, mul_one, inv_pow, Real.sq_sqrt (by positivity), one_div]
    unfold lim
    push_cast at hd hr ⊢
    rw [(lat_const h l).1, hc, kappa_two, hd, hr, mul_pow, mul_pow, hw, Real.sq_sqrt (by norm_num)]
    norm_num; ring
  have a3 : ∀ l : ℕ, lim 2 2 t (l + 1 : ℕ) (l + 1 : ℕ) = 0 := fun l => by
    unfold lim Mode.lat
    push_cast
    rw [h.diag_zero l, mul_zero, norm_zero, mul_zero, mul_zero]
  have on : ∀ k, OnGrid 2 (-(0 : ℕ)) (0 : ℕ) l k → k = l - 1 ∨ k = l ∨ k = l + 1 := fun k hk => by
    have := (grid_two.1 hk).2.2.1; rw [abs_le] at this; omega
  unfold shareLim
  rcases l with - | l
  · rw [ite_eq_left rfl, sum_eq_single_of_mem 1 (by unfold cl; rw [mem_Icc]; omega) fun k _ hk => ite_eq_right fun hon => ?_, ite_eq_left (grid_two.2 (by simp))]
    · have := a1 0
      simpa using this
    · obtain ⟨b1, b2, b3, b4⟩ := grid_two.1 hon
      rw [abs_le] at b3; push_cast at b3 b4; omega
  · rw [ite_eq_right (Nat.succ_ne_zero l)]
    have hsub : ({(l : ℤ), (l : ℤ) + 1, (l : ℤ) + 2} : Finset ℤ) ⊆ cl 2 (l + 1) := fun k hk => by
      simp only [mem_insert, mem_singleton] at hk
      unfold cl; rw [mem_Icc]; push_cast; omega
    rw [← sum_subset hsub fun k _ hk => ite_eq_right fun hon => hk (by
      have := on k hon
      simp only [mem_insert, mem_singleton]; push_cast at this; omega)]
    rw [sum_insert (by simp), sum_insert (by simp), sum_singleton, ite_eq_left (grid_two.2 ⟨by omega, by omega, by rw [abs_le]; push_cast; omega, by push_cast; omega⟩),
      ite_eq_left (grid_two.2 ⟨by omega, by omega, by rw [abs_le]; push_cast; omega, by push_cast; omega⟩),
      ite_eq_left (grid_two.2 ⟨by omega, by omega, by rw [abs_le]; push_cast; omega, by push_cast; omega⟩), a2]
    have c1 := a1 (l + 1)
    have c2 := a3 l
    push_cast at c1 c2 ⊢
    rw [show (l : ℤ) + 1 + 1 = l + 2 by ring] at c1
    rw [c1, c2]
    field_simp
    ring

end ConservedQuantity.Share

/-
"The Other Conserved Quantity" (`conserved.tex`), Corollary 6.1, the limits `U(l)²`, part 5: the columns of the grid, and the limit of one coordinate of a unit vector.
-/
import ConservedQuantity.ShareState

namespace ConservedQuantity.Share

open VolumeGap HalfStrip TwoReflections TwoReflections.Left Filter Topology Finset

variable {S R : ℕ}

/-- The second labels that can occur in the column `l`. -/
def cl (S l : ℕ) : Finset ℤ := Icc ((l : ℤ) - S) (l + S)

/-- A sum over a column. -/
lemma column (hS2 : Even S) (b l : ℕ) (F : ℤ × ℤ → ℝ) : (∑ s : gridSite S b b b b, if s.1.1 = 2 * l then F s.1 else 0) =
    ∑ k ∈ cl S l, if (2 * (l : ℤ), 2 * k) ∈ gridSite S b b b b then F (2 * (l : ℤ), 2 * k) else 0 := by
  obtain ⟨r, hr⟩ := hS2
  rw [Finset.sum_coe_sort (gridSite S b b b b) (fun s => if s.1 = 2 * l then F s else 0), ← sum_filter, ← sum_filter]
  symm
  refine sum_bij (fun k _ => (2 * (l : ℤ), 2 * k)) (fun k hk => ?_) (fun k _ k' _ h => ?_) (fun s hs => ?_) (fun _ _ => rfl)
  · exact mem_filter.2 ⟨(mem_filter.1 hk).2, rfl⟩
  · have := congrArg Prod.snd h
    dsimp only at this; omega
  · obtain ⟨h1, h2⟩ := mem_filter.1 hs
    have h3 := mem_gridSite.1 h1
    have e : (2 * (l : ℤ), 2 * (s.2 / 2)) = s := Prod.ext h2.symm (by dsimp only; omega)
    exact ⟨s.2 / 2, mem_filter.2 ⟨mem_Icc.2 (by omega), by rw [e]; exact h1⟩, e⟩

lemma mem_onGrid (hS2 : Even S) {b l : ℕ} {k : ℤ} (h : (2 * (l : ℤ), 2 * k) ∈ gridSite S b b b b) : OnGrid S (-(0 : ℕ)) (0 : ℕ) l k := by
  obtain ⟨r, hr⟩ := hS2
  have h3 := mem_gridSite.1 h
  dsimp only at h3
  exact ⟨by simp, by simp only [Nat.cast_zero, abs_zero]; omega, abs_le.2 ⟨by omega, by omega⟩, by omega⟩

lemma onGrid_mem (hS2 : Even S) {b l : ℕ} {k : ℤ} (hb : l + S ≤ b) (h : OnGrid S (-(0 : ℕ)) (0 : ℕ) l k) : (2 * (l : ℤ), 2 * k) ∈ gridSite S b b b b := by
  obtain ⟨r, hr⟩ := hS2
  obtain ⟨-, h2, h3, h4⟩ := h
  simp only [Nat.cast_zero, abs_zero] at h2
  rw [abs_le] at h3
  rw [mem_gridSite]
  dsimp only
  omega

/-- The row of a site is at least half of `1 + l`. -/
lemma row_ge (hS : 0 < S) {b l : ℕ} {k : ℤ} (h : (2 * (l : ℤ), 2 * k) ∈ gridSite S b b b b) : (1 + (l : ℝ)) / 2 ≤ Mode.row (2 * (l : ℤ), 2 * k) := by
  obtain ⟨-, -, -, h2, -⟩ := Mode.site_facts hS h
  have h3 : (0 : ℝ) ≤ ((2 * k : ℤ) : ℝ) := by exact_mod_cast h2
  unfold Mode.row
  push_cast at h3 ⊢
  linarith

/-- The limit of `√(2 log M) ‖u s‖` at the site `s = (l, k)`. -/
noncomputable def lim (S R : ℕ) (t : Fun) (l : ℕ) (k : ℤ) : ℝ :=
  √(1 / Mode.kappa S R) * (Mode.wt S (Mode.dia S (2 * (l : ℤ), 2 * k)) (Mode.row (2 * (l : ℤ), 2 * k)) * ‖Mode.lat S 0 0 t l k‖)

/-- The limits, from a limit of the left solutions. -/
noncomputable def shareLim (S R : ℕ) (t : Fun) (l : ℕ) : ℝ := by
  classical exact ∑ k ∈ cl S l, if OnGrid S (-(0 : ℕ)) (0 : ℕ) l k then lim S R t l k ^ 2 else 0

/-- What the limit function satisfies. -/
def IsLim (S R : ℕ) (t : Fun) : Prop := (∀ F : ℝ, ∀ i k, ∀ ε > (0 : ℝ), ∀ᶠ p in 𝓝[>] 0, ∀ g, Near S R F p g → ‖g i k - t i k‖ < ε) ∧
  ∃ F : ℝ, 0 ≤ F ∧ (∀ᶠ p in 𝓝[>] 0, ∃ g, Near S R F p g) ∧
    ∀ i k, OnGrid S (-(0 : ℕ)) (0 : ℕ) i k → ‖Mode.lat S 0 0 t i k - w0 S R (diag S i k)‖ ≤ F * rowN S i k ^ (-(3 / 4) : ℝ)

/-- A unit vector at the level `i`. -/
def IsVec (S b i : ℕ) (u : gridSite S b b b b → ℂ) : Prop :=
  (∀ s, ∑ s', (gridMatrix 2 2 S b b b b s s' : ℂ) * u s' = (level (gridMatrix 2 2 S b b b b) i : ℂ) * u s) ∧ ∑ s, ‖u s‖ ^ 2 = 1

lemma log_tendsto : Tendsto (fun b : ℕ => Real.log ((b : ℝ) + 1)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- `log M M^(-1/4)` tends to zero. -/
lemma error_tendsto (A : ℝ) : Tendsto (fun b : ℕ => A * (Real.log ((b : ℝ) + 1) * ((b : ℝ) + 1) ^ (-(1 / 4) : ℝ))) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).tendsto_div_nhds_zero
  have h1 : Tendsto (fun b : ℕ => (b : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := (h.comp h1).const_mul A
  rw [mul_zero] at h2
  refine h2.congr fun b => ?_
  have : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
  rw [Function.comp_apply, Real.rpow_neg this, div_eq_mul_inv]

lemma ratio_tendsto {κ C : ℝ} (hκ : 0 < κ) {q : ℕ → ℝ} (h : ∀ᶠ b in atTop, |q b - 2 * κ * Real.log ((b : ℝ) + 1)| ≤ C) :
    Tendsto (fun b : ℕ => 2 * Real.log ((b : ℝ) + 1) / q b) atTop (𝓝 (1 / κ)) := by
  have h1 : Tendsto (fun b : ℕ => q b / (2 * Real.log ((b : ℝ) + 1))) atTop (𝓝 κ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_const_nhds.div_atTop (log_tendsto.const_mul_atTop two_pos) : Tendsto (fun b : ℕ => C / (2 * Real.log ((b : ℝ) + 1))) atTop (𝓝 0))
    filter_upwards [h, log_tendsto.eventually_gt_atTop 0] with b hb hL
    rw [show q b / (2 * Real.log ((b : ℝ) + 1)) - κ = (q b - 2 * κ * Real.log ((b : ℝ) + 1)) / (2 * Real.log ((b : ℝ) + 1)) by field_simp, norm_div, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity)]
    gcongr
  have h2 := h1.inv₀ hκ.ne'
  rw [← one_div] at h2
  exact h2.congr fun b => by rw [inv_div]

/-- One coordinate of a vector that is close to a multiple of a wave. -/
lemma coord_close {b : ℕ} {L ν C : ℝ} (hL : 0 ≤ L) (hν : 0 ≤ ν) {u : gridSite S b b b b → ℂ} {W : ℤ × ℤ → ℂ} {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (h : ∑ s, ‖u s - ζ * ((ν : ℝ) * W s)‖ ^ 2 ≤ C) (s : gridSite S b b b b) : |√(2 * L) * ‖u s‖ - √(2 * L) * ν * ‖W s‖| ≤ √(2 * L * C) := by
  have h1 : ‖u s - ζ * ((ν : ℝ) * W s)‖ ^ 2 ≤ C := (single_le_sum (f := fun s => ‖u s - ζ * ((ν : ℝ) * W s)‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ s)).trans h
  have h2 := abs_norm_sub_norm_le (u s) (ζ * ((ν : ℝ) * W s))
  rw [norm_mul, hζ, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hν] at h2
  rw [show √(2 * L) * ‖u s‖ - √(2 * L) * ν * ‖W s‖ = √(2 * L) * (‖u s‖ - ν * ‖W s‖) by ring, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (by positivity : 0 ≤ 2 * L) C]
  exact mul_le_mul_of_nonneg_left (h2.trans (Real.le_sqrt_of_sq_le h1)) (Real.sqrt_nonneg _)

/-- **The limit of one coordinate.** -/
theorem coord_limit (hS2 : Even S) {i : ℕ} {C : ℝ} {t : Fun} (ht : IsLim S R t)
    {p : ℕ → ℝ} {g : ℕ → Fun} {W : ℕ → ℤ × ℤ → ℂ} (h : ∀ᶠ b in atTop, WaveAt S R b i C (p b) (g b) (W b)) {l : ℕ} {k : ℤ} (hon : OnGrid S (-(0 : ℕ)) (0 : ℕ) l k)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ u, IsVec S b i u → ∀ hm : (2 * (l : ℤ), 2 * k) ∈ gridSite S b b b b, |√(2 * Real.log ((b : ℝ) + 1)) * ‖u ⟨_, hm⟩‖ - lim S R t l k| < ε := by
  have hκ := Mode.kappa_pos S R
  have hp : Tendsto p atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero' (h.mono fun b hb => hb.pos.le) (h.mono fun b hb => ?_) (tendsto_const_nhds.div_atTop log_tendsto : Tendsto (fun b : ℕ => C / Real.log ((b : ℝ) + 1)) atTop (𝓝 0)),
      h.mono fun b hb => hb.pos⟩
    rw [le_div_iff₀ (by linarith [hb.one])]
    exact hb.small
  have hg : Tendsto (fun b => g b l k) atTop (𝓝 (t l k)) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [hp.eventually (ht.1 C l k δ hδ), h] with b h1 h2
    rw [dist_eq_norm]; exact h1 _ h2.near
  have hrow : ∀ᶠ b : ℕ in atTop, Mode.row (2 * (l : ℤ), 2 * k) ≤ √((b : ℝ) + 1) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).eventually_ge_atTop _
  have hW : Tendsto (fun b => ‖W b (2 * (l : ℤ), 2 * k)‖) atTop (𝓝 (Mode.wt S (Mode.dia S (2 * (l : ℤ), 2 * k)) (Mode.row (2 * (l : ℤ), 2 * k)) * ‖Mode.lat S 0 0 t l k‖)) := by
    refine Tendsto.congr' ?_ ((hg.const_mul ((√(Mode.gsq S 0 0 l (Mode.tv S k)) : ℝ) : ℂ)).norm.const_mul _)
    filter_upwards [h, hrow, eventually_ge_atTop (l + S)] with b h1 h2 h3
    rw [h1.low _ (onGrid_mem hS2 h3 hon) h2]
    dsimp only
    rw [show 2 * (l : ℤ) / 2 = l by omega, show 2 * k / 2 = k by omega]
    rfl
  have hr := ((ratio_tendsto (q := fun b => ∑ s : gridSite S b b b b, ‖W b s‖ ^ 2) (by linarith) (h.mono fun b hb => hb.norm)).sqrt).mul hW
  have he := (error_tendsto (2 * C)).sqrt
  rw [Real.sqrt_zero] at he
  filter_upwards [(Metric.tendsto_nhds.1 hr) (ε / 2) (half_pos hε), he.eventually (gt_mem_nhds (half_pos hε)), h] with b h1 h2 h3 u hu hm
  obtain ⟨ζ, z1, z2⟩ := h3.close u hu.1 hu.2
  have h4 := coord_close (L := Real.log ((b : ℝ) + 1)) (by linarith [h3.one]) (inv_nonneg.2 (Real.sqrt_nonneg _)) z1 z2 ⟨_, hm⟩
  rw [show 2 * Real.log ((b : ℝ) + 1) * (C * ((b : ℝ) + 1) ^ (-(1 / 4) : ℝ)) = 2 * C * (Real.log ((b : ℝ) + 1) * ((b : ℝ) + 1) ^ (-(1 / 4) : ℝ)) by ring, ← div_eq_mul_inv,
    ← Real.sqrt_div (by linarith [h3.one])] at h4
  rw [Real.dist_eq] at h1
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (h4.trans_lt h2) h1).trans_eq (add_halves ε))

end ConservedQuantity.Share

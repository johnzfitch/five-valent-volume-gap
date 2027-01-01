/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: the limits of the values of a state, times `√(2 log M)` and one phase, at the points of the grid (`site_limit`).
They are `1 / √(l + 1)` at the points `(l, l + 1)` and `(l + 1, l)`, and zero on the diagonal.
-/
import PairingMeasurements.ProfGrid
import ConservedQuantity.ShareOne

namespace PairingMeasurements.Prof

open Matrix VolumeGap ConservedQuantity ConservedQuantity.Share ThreePairings ThreePairings.Wave TwoReflections Filter Topology Finset PairingMeasurements.StateSite

variable {i : ℕ}

/-- The point `(l, k)` of the grid. -/
def pt (l k : ℤ) : ℤ × ℤ := (2 * l, 2 * k)

lemma pt_mem {b : ℕ} {l k : ℤ} (h2 : |l - k| ≤ 1) (h3 : 1 ≤ l + k) (hb : l + 1 ≤ b) : pt l k ∈ Gs (spins 2 0 b) := by
  rw [abs_le] at h2
  have e0 : spins 2 0 b 0 = 2 := rfl
  have e1 : spins 2 0 b 1 = b := rfl
  have e2 : spins 2 0 b 2 = b := rfl
  have e3 : spins 2 0 b 3 = b := rfl
  have e4 : spins 2 0 b 4 = b := rfl
  unfold Gs pt
  rw [mem_gridSite, e0, e1, e2, e3, e4]
  dsimp only
  omega

/-- The waves of all outer spins at the level `i`. -/
theorem waves (i : ℕ) : ∃ (C : ℝ) (t : Left.Fun) (p : ℕ → ℝ) (g : ℕ → Left.Fun) (W : ℕ → ℤ × ℤ → ℂ), IsLim 2 2 t ∧ (∀ᶠ b in atTop, WaveOn 2 2 b i C (p b) (g b) (W b)) := by
  obtain ⟨e, H⟩ := Count.exists_gap (S := 2) (m := 0) (dn := 0) (lam := 0) two_pos rfl (by simp) (by simp)
  obtain ⟨C, hC, B₀, hW⟩ := exists_wave two_pos even_two H i
  have hR : (e i).1.1 = 2 := by obtain ⟨r1, r2, r3⟩ := (e i).2; omega
  rw [hR] at hW
  obtain ⟨t, ht⟩ : ∃ t, IsLim 2 2 t := left_limit even_two two_pos le_rfl even_two
  have hW' : ∀ b, ∃ p g W, B₀ ≤ b → WaveOn 2 2 b i C p g W := fun b => by
    by_cases hb : B₀ ≤ b
    · obtain ⟨p, g, W, h⟩ := hW b hb; exact ⟨p, g, W, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hb⟩
  choose p g W hpg using hW'
  exact ⟨C, t, p, g, W, ht, (eventually_ge_atTop B₀).mono hpg⟩

/-- `√(2 log M)`. -/
noncomputable def rt (b : ℕ) : ℝ := √(2 * Real.log ((b : ℝ) + 1))

theorem point_limit {C : ℝ} {t : Left.Fun} {p : ℕ → ℝ} {g : ℕ → Left.Fun} {W : ℕ → ℤ × ℤ → ℂ} (ht : IsLim 2 2 t) (h : ∀ᶠ b in atTop, WaveOn 2 2 b i C (p b) (g b) (W b)) (l k : ℤ) :
    Tendsto (fun b : ℕ => ((√(2 * Real.log ((b : ℝ) + 1)) * (√(∑ s : gridSite 2 b b b b, ‖W b s‖ ^ 2))⁻¹ * Mode.wt 2 (Mode.dia 2 (pt l k)) (Mode.row (pt l k)) : ℝ) : ℂ) * Mode.lat 2 0 0 (g b) l k) atTop
      (𝓝 (((1 / 2 * Mode.wt 2 (Mode.dia 2 (pt l k)) (Mode.row (pt l k)) : ℝ) : ℂ) * Mode.lat 2 0 0 t l k)) := by
  have hp : Tendsto p atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨squeeze_zero' (h.mono fun b hb => hb.pos.le) (h.mono fun b hb => ?_) (tendsto_const_nhds.div_atTop log_tendsto : Tendsto (fun b : ℕ => C / Real.log ((b : ℝ) + 1)) atTop (𝓝 0)),
      h.mono fun b hb => hb.pos⟩
    rw [le_div_iff₀ (by linarith [hb.one])]
    exact hb.small
  have hg : Tendsto (fun b => g b l k) atTop (𝓝 (t l k)) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    filter_upwards [hp.eventually (ht.1 C l k δ hδ), h] with b h1 h2
    rw [dist_eq_norm]; exact h1 _ h2.near
  have hr := ((ratio_tendsto (q := fun b => ∑ s : gridSite 2 b b b b, ‖W b s‖ ^ 2) (lt_of_lt_of_le one_pos (Mode.kappa_pos 2 2)) (h.mono fun b hb => hb.norm)).sqrt)
  rw [kappa_two, show √(1 / 4 : ℝ) = 1 / 2 by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at hr
  have h1 : Tendsto (fun b : ℕ => √(2 * Real.log ((b : ℝ) + 1)) * (√(∑ s : gridSite 2 b b b b, ‖W b s‖ ^ 2))⁻¹) atTop (𝓝 (1 / 2)) := by
    refine hr.congr' ?_
    filter_upwards [h] with b hb
    rw [Real.sqrt_div (by linarith [hb.one]), div_eq_mul_inv]
  have h2 : Tendsto (fun b : ℕ => ((√(2 * Real.log ((b : ℝ) + 1)) * (√(∑ s : gridSite 2 b b b b, ‖W b s‖ ^ 2))⁻¹ * Mode.wt 2 (Mode.dia 2 (pt l k)) (Mode.row (pt l k)) : ℝ) : ℂ)) atTop
      (𝓝 ((1 / 2 * Mode.wt 2 (Mode.dia 2 (pt l k)) (Mode.row (pt l k)) : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp (h1.mul_const _)
  exact h2.mul (hg.const_mul _)

/-- **The values of a state near the low end.** -/
theorem site_limit (i : ℕ) : ∃ ζ : St i → ℂ, (∀ x, ‖ζ x‖ = 1) ∧ ∀ l : ℕ,
    Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt l (l + 1)))) (Fl i) (𝓝 ((1 / √((l : ℝ) + 1) : ℝ) : ℂ)) ∧
    Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt (l + 1) l))) (Fl i) (𝓝 ((1 / √((l : ℝ) + 1) : ℝ) : ℂ)) ∧
    Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt (l + 1) (l + 1)))) (Fl i) (𝓝 0) := by
  classical
  obtain ⟨C, t, p, g, W, ht, h⟩ := waves i
  have hx : ∀ x : St i, ∃ (z : ℂ) (k : ℕ), ‖z‖ = 1 ∧ (WaveOn 2 2 x.1 i C (p x.1) (g x.1) (W x.1) → ∀ s ∈ Gs (spins 2 0 x.1), Mode.row s ≤ √((x.1 : ℝ) + 1) →
      ‖(rt x.1 : ℂ) * (z * fld x s) - (-1) ^ (k * Mode.dia 2 s) * (((√(2 * Real.log ((x.1 : ℝ) + 1)) * (√(∑ s : gridSite 2 x.1 x.1 x.1 x.1, ‖W x.1 s‖ ^ 2))⁻¹ *
        Mode.wt 2 (Mode.dia 2 s) (Mode.row s) : ℝ) : ℂ) * Mode.lat 2 0 0 (g x.1) (s.1 / 2) (s.2 / 2))‖ ≤ √(2 * Real.log ((x.1 : ℝ) + 1) * (C * ((x.1 : ℝ) + 1) ^ (-(1 / 4) : ℝ)))) := fun x => by
    by_cases hw : WaveOn 2 2 x.1 i C (p x.1) (g x.1) (W x.1)
    · obtain ⟨z, k, h1, h2⟩ := near_point x hw
      exact ⟨z, k, h1, fun _ => h2⟩
    · exact ⟨1, 0, norm_one, fun h => absurd h hw⟩
  choose ζ k hζ hk using hx
  have err : Tendsto (fun x : St i => √(2 * Real.log ((x.1 : ℝ) + 1) * (C * ((x.1 : ℝ) + 1) ^ (-(1 / 4) : ℝ)))) (Fl i) (𝓝 0) := by
    have he := (error_tendsto (2 * C)).sqrt
    rw [Real.sqrt_zero] at he
    refine (lim_base he).congr fun x => ?_
    congr 1; ring
  have key : ∀ l k' : ℤ, 0 ≤ l → 0 ≤ k' → |l - k'| ≤ 1 → 1 ≤ l + k' → ∀ᶠ x : St i in Fl i,
      ‖(rt x.1 : ℂ) * (ζ x * fld x (pt l k')) - (-1) ^ (k x * Mode.dia 2 (pt l k')) * (((√(2 * Real.log ((x.1 : ℝ) + 1)) * (√(∑ s : gridSite 2 x.1 x.1 x.1 x.1, ‖W x.1 s‖ ^ 2))⁻¹ *
        Mode.wt 2 (Mode.dia 2 (pt l k')) (Mode.row (pt l k')) : ℝ) : ℂ) * Mode.lat 2 0 0 (g x.1) l k')‖ ≤ √(2 * Real.log ((x.1 : ℝ) + 1) * (C * ((x.1 : ℝ) + 1) ^ (-(1 / 4) : ℝ))) := fun l k' h1 h2 h3 h4 => by
    have hrow : ∀ᶠ b : ℕ in atTop, Mode.row (pt l k') ≤ √((b : ℝ) + 1) :=
      (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).eventually_ge_atTop _
    have hl : ∀ᶠ b : ℕ in atTop, l + 1 ≤ b := (eventually_ge_atTop (l + 1).toNat).mono fun b hb => by omega
    filter_upwards [ev_base h, ev_base hrow, ev_base hl] with x a1 a2 a3
    have := hk x a1 (pt l k') (pt_mem h3 h4 a3) a2
    have e1 : (pt l k').1 / 2 = l := by unfold pt; dsimp only; omega
    have e2 : (pt l k').2 / 2 = k' := by unfold pt; dsimp only; omega
    rwa [e1, e2] at this
  have even : ∀ l k' : ℤ, 0 ≤ l → 0 ≤ k' → |l - k'| ≤ 1 → 1 ≤ l + k' → Even (Mode.dia 2 (pt l k')) → ∀ c : ℂ,
      ((1 / 2 * Mode.wt 2 (Mode.dia 2 (pt l k')) (Mode.row (pt l k')) : ℝ) : ℂ) * Mode.lat 2 0 0 t l k' = c → Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt l k'))) (Fl i) (𝓝 c) := fun l k' h1 h2 h3 h4 he c hc => by
    have a1 := lim_base (i := i) (point_limit ht h l k')
    rw [hc] at a1
    have a2 := (squeeze_zero_norm' (key l k' h1 h2 h3 h4) err).add a1
    rw [zero_add] at a2
    refine a2.congr fun x => ?_
    rw [(he.mul_left (k x)).neg_one_pow, one_mul, sub_add_cancel]
  have z := zero_of_lim ht
  refine ⟨ζ, hζ, fun l => ⟨?_, ?_, ?_⟩⟩
  · have hd : Mode.dia 2 (pt l (l + 1)) = 0 := by unfold Mode.dia pt; dsimp only; omega
    have hr : Mode.row (pt l (l + 1)) = l + 1 := by unfold Mode.row pt; push_cast; ring
    refine even l (l + 1) (by omega) (by omega) (by rw [abs_le]; omega) (by omega) (by rw [hd]; exact Even.zero) _ ?_
    rw [(lat_const z l).2, lat_two ht, hd, hr]
    unfold Mode.wt
    rw [Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, inv_one, mul_one]
    push_cast; ring
  · have hd : Mode.dia 2 (pt (l + 1) l) = 2 := by unfold Mode.dia pt; dsimp only; omega
    have hr : Mode.row (pt (l + 1) l) = l + 1 := by unfold Mode.row pt; push_cast; ring
    refine even (l + 1) l (by omega) (by omega) (by rw [abs_le]; omega) (by omega) (by rw [hd]; exact even_two) _ ?_
    rw [(lat_const z l).1, lat_two ht, hd, hr]
    unfold Mode.wt
    rw [Nat.choose_self, Nat.cast_one, Real.sqrt_one, inv_one, mul_one]
    push_cast; ring
  · have a1 := lim_base (i := i) (point_limit ht h (l + 1) (l + 1))
    have e : Mode.lat 2 0 0 t ((l : ℤ) + 1) (l + 1) = 0 := by
      unfold Mode.lat; rw [z.diag_zero l, mul_zero]
    rw [e, mul_zero] at a1
    have a2 := (squeeze_zero_norm' (key (l + 1) (l + 1) (by omega) (by omega) (by simp) (by omega)) err)
    have a3 : Tendsto (fun x : St i => (-1 : ℂ) ^ (k x * Mode.dia 2 (pt (l + 1) (l + 1))) * (((√(2 * Real.log ((x.1 : ℝ) + 1)) * (√(∑ s : gridSite 2 x.1 x.1 x.1 x.1, ‖W x.1 s‖ ^ 2))⁻¹ *
        Mode.wt 2 (Mode.dia 2 (pt (l + 1) (l + 1))) (Mode.row (pt (l + 1) (l + 1))) : ℝ) : ℂ) * Mode.lat 2 0 0 (g x.1) (l + 1) (l + 1))) (Fl i) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ((tendsto_zero_iff_norm_tendsto_zero.1 a1).congr fun x => Eq.symm ?_)
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have a4 := a2.add a3
    rw [zero_add] at a4
    exact a4.congr fun x => sub_add_cancel _ _

end PairingMeasurements.Prof

/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the first exponentially small term at every level.
-/
import HearingSpins.MainOrder
import HearingSpins.ExpLevel

namespace HearingSpins.ExpMain

open Complex Filter Topology Set HalfStrip FixedDifferences FreeEnd PhaseRule PhaseRule.Rule ExpSize ExpLevel
open SixCoefficients.MainShape SixCoefficients.MainLevel

variable {m dn : ℕ} {lam : ℤ}

theorem scale : Scale (𝓝[>] (0 : ℝ)) (fun c => c ^ 2) len :=
  ⟨len_atTop, by filter_upwards [self_mem_nhdsWithin] with c hc using sq_eq_exp hc⟩

/-- The level of the data to second order. -/
theorem second_of_data (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {q : ℕ × ℕ} (hq : IsRecord dn q) :
    ∃ x : ℝ → Rec, (∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ c in 𝓝[>] (0 : ℝ), Ok m dn lam q N C c (x c)) ∧
      Sm (𝓝[>] (0 : ℝ)) (fun c => c ^ 2) len 2 fun c =>
        4 * (x c).E.im - (q.1 * (x c).p₀ + c ^ 2 * (tau8 m dn lam / 8) * MainOrder.br m dn lam (len c) q.1 (x c).p₀) := by
  obtain ⟨N, C, hC, h⟩ := exact_data hpar hmn hq
  obtain ⟨x, hx⟩ := ExpOne.choose_ev h
  refine ⟨x, ⟨N, C, hC, hx⟩, ?_⟩
  have hs := scale
  have hT := target_pos (m := m) (dn := dn) (lam := lam) q
  have hr : (0 : ℝ) < q.1 / 2 := by have : (0 : ℝ) < q.1 := by exact_mod_cast hq.1
                                    positivity
  have hsm : ∀ {V : Type} [NormedAddCommGroup V] {y : ℝ → V}, (∀ᶠ c in 𝓝[>] (0 : ℝ), ‖y c‖ ≤ C * (c ^ 2 * len c ^ N)) → Sm (𝓝[>] (0 : ℝ)) (fun c => c ^ 2) len 1 y :=
    fun h => ⟨N, C, hC, h.mono fun c hc => by rwa [pow_one]⟩
  have hinv : ∀ {y : ℝ → ℝ}, (∀ᶠ c in 𝓝[>] (0 : ℝ), target m dn lam q / 2 / len c ≤ y c) → Sm (𝓝[>] (0 : ℝ)) (fun c => c ^ 2) len 0 fun c => (y c)⁻¹ := by
    intro y hy
    refine ((Sm.const hs (target m dn lam q / 2)⁻¹).mul hs (Sm.len hs)).of_le ?_
    filter_upwards [hy, hs.basic] with c h1 h2
    have hL : 0 < len c := by linarith [h2.1]
    have h3 : 0 < target m dn lam q / 2 / len c := by positivity
    refine le_trans ?_ (le_abs_self _)
    rw [Real.norm_of_nonneg (inv_nonneg.2 (h3.le.trans h1))]
    exact (inv_anti₀ h3 h1).trans_eq (by rw [inv_div, div_eq_mul_inv, mul_comm])
  have hpi := hinv (hx.mono fun c h => h.p_low)
  have hpi₀ := hinv (hx.mono fun c h => h.p₀_low)
  have hpt : Tendsto (fun c => (x c).p) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hx.mono fun c h => h.p_mem.1⟩
    refine squeeze_zero' (hx.mono fun c h => h.p_mem.1.le) (hx.mono fun c h => h.p_high) ?_
    exact len_atTop.const_div_atTop _
  have hη : Sm (𝓝[>] (0 : ℝ)) (fun c => c ^ 2) len 1 fun c => (x c).η := hsm (hx.mono fun c h => h.η_near)
  obtain ⟨k1, k2⟩ := ExpRatio.first_order hs m (n := (dn : ℝ) / 2) (lam := lam) hr (D₃ := triple m dn lam) (Connection.gT m dn lam) hpt hpi
    (E := fun c => (x c).E) (η := fun c => (x c).η) (B := fun c => (x c).B) (B' := fun c => (x c).B') (f := fun c => (x c).f) (g := fun c => (x c).g)
    (hsm (hx.mono fun c h => h.E_near))
    (hx.mono fun c h => ⟨by have := h.f_sol; exact this, by have := h.g_sol; exact this, h.f_mult, h.g_mult, h.f_sing, h.g_sing, h.B'_ne, h.f_grow, h.g_grow, h.ratio⟩)
  have eτ : (((tau8 m dn lam : ℝ) / 8 : ℝ) : ℂ) = (lam : ℂ) / 2 * ((m : ℂ) ^ 2 - ((dn : ℂ) / 2) ^ 2) := by unfold tau8; push_cast; ring
  have key := ExpCalc.level hs (triple m dn lam) hr (target m dn lam q) ((tau8 m dn lam : ℝ) / 8) (E := fun c => (x c).E) (η := fun c => (x c).η) (hx.mono fun c h => h.p_mem) (hx.mono fun c h => h.p₀_mem)
    hpi hpi₀ (hsm (hx.mono fun c h => h.near)) (hx.mono fun c h => h.root) (hx.mono fun c h => h.zero) hη
    (k2.congr (Eventually.of_forall fun c => by rw [eτ]; push_cast; ring))
    (k1.congr (Eventually.of_forall fun c => by rw [eτ]; unfold ExpForm.e1; push_cast; ring))
  refine key.congr (Eventually.of_forall fun c => ?_)
  have hk : Connection.kp ((q.1 : ℝ) / 2) (x c).p₀ = (q.1 : ℂ) / 2 + (x c).p₀ * I := by unfold Connection.kp; push_cast; rfl
  rw [MainOrder.br, ← hk, show 2 * ((q.1 : ℝ) / 2) = q.1 by ring]

/-- **The first exponentially small term.** -/
theorem all_second : MainOrder.AllSecond := by
  intro m dn lam e hpar hmn he i
  obtain ⟨x, ⟨N, C, hC, hx⟩, N', C', hC', hS⟩ := second_of_data hpar hmn (e i).2
  -- the singular value is close to the approximate level of the record
  have happ : ∀ᶠ c in 𝓝[>] (0 : ℝ), approx m dn lam (len c) (e i) = ((e i : ℕ × ℕ).1 : ℝ) * (x c).p₀ := by
    filter_upwards [len_atTop.eventually (approx_spec (m := m) (dn := dn) (lam := lam) (e i)), hx] with c h1 h2
    exact (h1.2 _ ⟨(x c).p₀, h2.p₀_mem, rfl, h2.root⟩).symm
  have hclose : Close m dn lam (e i) fun c => 4 * (x c).E.im := by
    refine ⟨N, 4 * C + (e i : ℕ × ℕ).1 * C, ?_⟩
    filter_upwards [hx, happ, self_mem_nhdsWithin] with c h1 h2 hc
    have hk : Connection.kp (((e i : ℕ × ℕ).1 : ℝ) / 2) (x c).p = ((e i : ℕ × ℕ).1 : ℂ) / 2 + (x c).p * I := by unfold Connection.kp; push_cast; rfl
    have h3 := h1.E_near
    rw [hk] at h3
    have h4 := im_near h3
    have h5 := h1.near
    rw [h2, mul_assoc, ← sq_eq_exp hc, mul_comm (len c ^ N),
      show 4 * (x c).E.im - ((e i : ℕ × ℕ).1 : ℝ) * (x c).p₀ = 4 * ((x c).E.im - (e i : ℕ × ℕ).1 * (x c).p / 4) + (e i : ℕ × ℕ).1 * ((x c).p - (x c).p₀) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), Nat.abs_cast]
    have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) (e i : ℕ × ℕ).1)
    linarith
  -- its index is `i`
  have hup : ∀ᶠ c in 𝓝[>] (0 : ℝ), 4 * (x c).E.im < sigma m (dn / 2) lam (Even dn) c (i + 1) :=
    MainOrder.lt_of_gap hclose (he.close (i + 1)) (he.sep i (i + 1) (Nat.lt_succ_self i))
  have hlow : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ j, i = j + 1 → sigma m (dn / 2) lam (Even dn) c j < 4 * (x c).E.im := by
    rcases i with _ | j
    · exact Eventually.of_forall fun c j h => absurd h (by omega)
    · filter_upwards [MainOrder.lt_of_gap (he.close j) hclose (he.sep j (j + 1) (Nat.lt_succ_self j))] with c hc k hk
      obtain rfl : j = k := by omega
      exact hc
  have hfin : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ p ∈ Ioo (0 : ℝ) 1, IsApprox m dn lam (len c) (e i) (((e i : ℕ × ℕ).1 : ℝ) * p) ∧
      |sigma m (dn / 2) lam (Even dn) c i - ((e i : ℕ × ℕ).1 * p + c ^ 2 * (tau8 m dn lam / 8) * MainOrder.br m dn lam (len c) (e i : ℕ × ℕ).1 p)| ≤
        C' * c ^ 4 * len c ^ N' := by
    filter_upwards [hx, hS, hup, hlow, self_mem_nhdsWithin] with c h1 h2 h3 h4 hc
    have hl := sigma_isSingularList (m := m) (dn := dn) (lam := lam) hpar hc
    obtain ⟨j, hj⟩ := mem_of_isSingular hl (by linarith [h1.E_pos]) h1.sing
    have hij : j = i := by
      rcases lt_trichotomy j i with h5 | h5 | h5
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have h6 := hl.1 (show j ≤ k by omega)
        rw [hj] at h6
        exact absurd (h4 k rfl) (not_lt.2 h6)
      · exact h5
      · have h6 := hl.1 (show i + 1 ≤ j by omega)
        rw [hj] at h6
        exact absurd h3 (not_lt.2 h6)
    subst hij
    refine ⟨(x c).p₀, h1.p₀_mem, ⟨(x c).p₀, h1.p₀_mem, rfl, h1.root⟩, ?_⟩
    rw [Real.norm_eq_abs, ← hj] at h2
    refine h2.trans_eq ?_
    ring
  obtain ⟨c₀, h0, h1⟩ := MainOrder.exists_c₀ hfin
  exact ⟨N', C', c₀, h0, h1⟩

end HearingSpins.ExpMain

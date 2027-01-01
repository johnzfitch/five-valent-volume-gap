/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.1: the unitary operators `W₀(s)` at first order (`w_zero_state`), and the operators of the other two pairings from those of the first
one (`d_all`, `w_all`).
-/
import PairingMeasurements.StateTurnC
import PairingMeasurements.StateZero
import ThreePairings.WordScale

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip Form PairingMeasurements.StateTurn
open PairingMeasurements.Wave (ew Par)

variable {S : ℕ} {d : Fin 4 → ℕ}

lemma sector_pr (d : Fin 4 → ℕ) {b : ℕ} (hbS : S ≤ b) {H : ℤ} (hH : H ∈ sectors S) (ψ : EuclideanSpace ℂ (SpinIndex (spins S d b))) : act (sector (spins S d b) H) ψ = pr (spins S d b) (yy d b H) ψ := by
  have h5 : ((yy d b H : ℕ) : ℝ) = (spins S d b 4 : ℝ) + H := by
    change _ = ((b + d 3 : ℕ) : ℝ) + H
    exact_mod_cast yy_val d hbS hH
  unfold pr op Form.fn sector act
  rw [h5]
  refine congrArg (fun f => toEuclideanLin (pairFun (spins S d b) 0 4 f) ψ) (funext fun l => ?_)
  by_cases h6 : 2 * l = (spins S d b 4 : ℝ) + H
  · rw [ite_eq_left h6]; exact ((congrArg Complex.ofReal (ite_eq_left h6)).trans Complex.ofReal_one).symm
  · rw [ite_eq_right h6]; exact ((congrArg Complex.ofReal (ite_eq_right h6)).trans Complex.ofReal_zero).symm

/-- `W_k(s)` at first order. -/
def WOrder (S : ℕ) (d : Fin 4 → ℕ) (i : ℕ) (k : Fin 3) (s₀ : ℝ) : Prop := ∃ C : ℝ, ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ s ∈ Set.Icc (-s₀) s₀,
  ‖act (opW (spins S d b) (bigL d b) k s - ∑ H ∈ sectors S, ah d k H s • sector (spins S d b) H) ψ‖ ≤ C / √(bigL d b)

/-- `D_k` at first order. -/
def DOrderK (S : ℕ) (d : Fin 4 → ℕ) (i : ℕ) (k : Fin 3) : Prop := ∃ C : ℝ, ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
  ‖act (opD (spins S d b) (bigL d b) k - ∑ H ∈ sectors S, (tau d k H : ℂ) • sector (spins S d b) H) ψ‖ ≤ C / √(bigL d b)

/-- A sum over the sectors. -/
lemma act_sectors {a : Fin 5 → ℕ} (A : Op a) (s : Finset ℤ) (c : ℤ → ℂ) (v : EuclideanSpace ℂ (SpinIndex a)) : act (A - ∑ H ∈ s, c H • sector a H) v = act A v - ∑ H ∈ s, c H • act (sector a H) v := by
  unfold act; rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
  refine congrArg _ (sum_congr rfl fun H _ => ?_)
  rw [map_smul, LinearMap.smul_apply]

set_option maxHeartbeats 800000 in
/-- **`W₀(s)` at first order.** -/
theorem w_zero_state (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) (i : ℕ) (s₀ : ℝ) : WOrder S d i 0 s₀ := by
  have hN := near_all hS hev i
  obtain ⟨C₂, hC₂, h2⟩ := energy_state hS hev hN
  obtain ⟨θ, C₁, A, hθ, -, hC₁, hA, h1⟩ := hN
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  have key : ∀ H ∈ sectors S, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ s ∈ Set.Icc (-s₀) s₀,
      ‖act (opW (spins S d b) (bigL d b) 0 s) (pr (spins S d b) (yy d b H) ψ) - ah d 0 H s • pr (spins S d b) (yy d b H) ψ‖ ≤ C / √(bigL d b) := fun H hH => by
    obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, hτ, hmod⟩ := model_par hev hH
    obtain ⟨C, n₀, hC, ht⟩ := sector_test hθ al be Δ (C₀ + 2 * (d 0 + d 1 + d 2 + d 3 : ℕ)) (2 * A) |s₀| hbe hΔ (by positivity) (by positivity) (abs_nonneg _)
    refine ⟨C * (C₁ + C₂), by positivity, ?_⟩
    filter_upwards [h1, h2, hmod (max n₀ (⌈C₀⌉₊ + 1)), hL.eventually_ge_atTop 1, eventually_ge_atTop (8 * (2 + (d 0 + d 1 + d 2 + d 3)))] with b k1 k2 k3 k4 k5 ψ hψ s hs
    obtain ⟨m⟩ := k3.1
    obtain ⟨p1, p2, p3, p4, p5⟩ := k3.2 m
    obtain ⟨P, P', hP⟩ := model_pair m
    obtain ⟨t, c, ht1, ht2⟩ := k1 ψ hψ H hH m
    have hn1 : 1 ≤ (dat _ _ _ _ m.F).n := (Nat.succ_pos _).trans_le ((le_max_right _ _).trans p2)
    have hsz := size_near (S := S) d hC₀ k5 p4 hn1 p3
    generalize dat _ _ _ _ m.F = D at *
    have hnp : (0 : ℝ) < D.n := by exact_mod_cast hn1
    have hsL : 0 < √(bigL d b) := Real.sqrt_pos.2 (by linarith)
    have hC₀n : C₀ / D.n ≤ 1 := by
      rw [div_le_one hnp]
      have : (⌈C₀⌉₊ : ℝ) + 1 ≤ D.n := by exact_mod_cast (le_max_right _ _).trans p2
      linarith [Nat.le_ceil C₀]
    have ht3 : |t| ≤ A := by nlinarith [abs_nonneg t]
    have hlog : Real.log D.n ≤ 2 * bigL d b := by linarith [(abs_le.1 p3).1]
    have ht4 : |t| * √(Real.log D.n) ≤ 2 * A := by
      have h5 : √(Real.log D.n) ≤ 2 * bigL d b := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      have := mul_le_mul_of_nonneg_left h5 (abs_nonneg t)
      linarith
    have hs' : 0 ≤ (C₁ + C₂) / √(bigL d b) := by positivity
    have w1 : C₁ / √(bigL d b) ≤ (C₁ + C₂) / √(bigL d b) := div_le_div_of_nonneg_right (by linarith) hsL.le
    have w2 : C₂ / √(bigL d b) ≤ (C₁ + C₂) / √(bigL d b) := div_le_div_of_nonneg_right (by linarith) hsL.le
    have r := (ht _ _ 1 2 3 D _ P P' m.e hP (by decide) p1 ((le_max_left _ _).trans p2) (scl b) hsz (bigL d b) (p3.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hnp.le)) t (by linarith) ht4 _ c _ hs' (near_mono ht2 w1)
      (fun k hk => (k2 ψ hψ H hH k hk).trans (mul_le_mul_of_nonneg_right w2 (Real.exp_pos _).le))).2 s ((abs_le.2 hs).trans (le_abs_self s₀))
    rw [← mul_div_assoc] at r
    refine le_of_eq_of_le ?_ r
    congr 2
    · unfold opW funX funY logFun act opc
      simp only [Matrix.cons_val_zero]
      rw [Form.act_mul]
    · unfold ah; rw [← hτ]; push_cast; rw [mul_div_assoc]
  choose! C hC hb using key
  refine ⟨∑ H ∈ sectors S, C H, ?_⟩
  filter_upwards [(eventually_all_finset _).2 hb, eventually_ge_atTop S] with b hb hbS ψ hψ s hs
  have e : act (opW (spins S d b) (bigL d b) 0 s) ψ = ∑ H ∈ sectors S, act (opW (spins S d b) (bigL d b) 0 s) (pr (spins S d b) (yy d b H) ψ) := by
    conv_lhs => rw [← pr_sum d hbS ψ]
    unfold act; rw [map_sum]
  rw [act_sectors, e, ← sum_sub_distrib, sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun H hH => ?_)
  rw [sector_pr d hbS hH]
  exact hb H hH ψ hψ s hs

/-- The change of the order on the states of the family. -/
def Exch (S : ℕ) (d d' : Fin 4 → ℕ) (k : Fin 3) : Prop := ∀ b, ∃ U, Ex (spins S d b) (spins S d' b) k U

lemma Exch.state {d' : Fin 4 → ℕ} (hq : ∀ b i, q S d' b i = q S d b i) {b i : ℕ} {k : Fin 3} {U} (hU : Ex (spins S d b) (spins S d' b) k U) {ψ : EuclideanSpace ℂ (SpinIndex (spins S d b))} (h : IsState S d b i ψ) :
    IsState S d' b i (U ψ) := by
  have key : ∀ q : ℝ, IsUnitEigen (spins S d b) q ψ → IsUnitEigen (spins S d' b) q (U ψ) := fun q h => ⟨hU.inv ψ h.1, (hU.norm ψ).trans h.2.1, by rw [hU.tee ψ h.1, ← map_smul, h.2.2, map_smul]⟩
  unfold IsState; rw [hq]
  exact h.imp (key _) (key _)

/-- The operators of one pairing from those of the first pairing of another order. -/
theorem carry_k {d' : Fin 4 → ℕ} {k : Fin 3} (hE : Exch S d d' k) (hq : ∀ b i, q S d' b i = q S d b i) (hLL : ∀ b, bigL d' b = bigL d b) (hqh : ∀ H, qh d' 0 H = qh d k H) {i : ℕ} :
    (DOrder S d' i → DOrderK S d i k) ∧ ∀ s₀, WOrder S d' i 0 s₀ → WOrder S d i k s₀ := by
  constructor
  · rintro ⟨C, h⟩
    refine ⟨C, ?_⟩
    filter_upwards [h] with b hb ψ hψ
    obtain ⟨U, hU⟩ := hE b
    have h1 := hb (U ψ) (Exch.state hq hU hψ)
    rw [hLL, act_sectors] at h1
    rw [act_sectors, ← hU.norm, map_sub, map_sum]
    refine le_of_eq_of_le ?_ h1
    congr 2
    · unfold opD act; rw [Form.act_add, Form.act_add, map_add, hU.ex, hU.wy]
    · refine sum_congr rfl fun H _ => ?_
      rw [map_smul]
      have e1 : tau d' 0 H = tau d k H := by unfold tau; rw [hqh]
      rw [e1]; exact congrArg _ (hU.sec H ψ).symm
  · rintro s₀ ⟨C, h⟩
    refine ⟨C, ?_⟩
    filter_upwards [h] with b hb ψ hψ s hs
    obtain ⟨U, hU⟩ := hE b
    have h1 := hb (U ψ) (Exch.state hq hU hψ) s hs
    rw [hLL, act_sectors] at h1
    rw [act_sectors, ← hU.norm, map_sub, map_sum]
    refine le_of_eq_of_le ?_ h1
    congr 2
    · unfold opW act; rw [Form.act_mul, Form.act_mul, hU.wy, hU.ex]
    · refine sum_congr rfl fun H _ => ?_
      rw [map_smul]
      have e1 : ah d' 0 H s = ah d k H s := by unfold ah; rw [hqh]
      rw [e1]; exact congrArg _ (hU.sec H ψ).symm

/-- **The three pairings at first order.** -/
theorem all_k (hS : 0 < S) (hev : Even (S + d 0 + d 1 + d 2 + d 3)) (i : ℕ) (s₀ : ℝ) : ∀ k : Fin 3, DOrderK S d i k ∧ WOrder S d i k s₀ := by
  have hz : ∀ d : Fin 4 → ℕ, Even (S + d 0 + d 1 + d 2 + d 3) → DOrder S d i ∧ WOrder S d i 0 s₀ := fun d hev => ⟨d_zero_state hS d hev i, w_zero_state hS hev i s₀⟩
  have e1 : Exch S d (d ∘ Equiv.swap 0 1) 1 := fun b => by rw [spins_comp]; exact exists_ex_one _
  have e2 : Exch S d (d ∘ Equiv.swap 1 2) 2 := fun b => by rw [spins_comp]; exact exists_ex_two _
  have c1 := carry_k e1 (q_comp d _) (fun b => congrArg Real.log (bigM_comp d _ b)) (fun H => by
    have : PairingMeasurements.kap (d ∘ Equiv.swap 0 1) 0 = PairingMeasurements.kap d 1 := rfl
    unfold qh; rw [this]) (i := i)
  have c2 := carry_k e2 (q_comp d _) (fun b => congrArg Real.log (bigM_comp d _ b)) (fun H => by
    have : PairingMeasurements.kap (d ∘ Equiv.swap 1 2) 0 = PairingMeasurements.kap d 2 := rfl
    unfold qh; rw [this]) (i := i)
  have z1 := hz _ (even_comp (Equiv.swap 0 1) hev)
  have z2 := hz _ (even_comp (Equiv.swap 1 2) hev)
  intro k
  fin_cases k
  · exact hz d hev
  · exact ⟨c1.1 z1.1, c1.2 s₀ z1.2⟩
  · exact ⟨c2.1 z2.1, c2.2 s₀ z2.2⟩

end PairingMeasurements.StateSite

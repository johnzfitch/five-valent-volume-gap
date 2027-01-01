/-
The translation matrix of a basis has determinant one and the trace `TR`; its eigenvectors have a singular part at the corner; so the matrices that satisfy the linear test have real dimension one.
-/
import Separation.GroHerm
import Separation.GroPair
import Separation.CornerTurn
import Separation.GroTrace

namespace Separation.One

open Complex Filter Topology Set PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Rep Separation.Ext Separation.CornerZ Matrix Separation.Hrm

variable {m n lam ρ : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}

/-- The determinant and the trace. -/
theorem det_trace (hF : Ext.Basis m n lam ρ E F) (hM : ∀ w ∈ Rp, ∀ a, F a (w + 2 * Real.pi * I) = M.mulVec (fun b => F b w) a) {s : ℝ} (hs : 0 < s) :
    M.det = 1 ∧ M.trace = Connection.TR m n lam hs ρ E := by
  have hsm : (s : ℂ) ∈ Connection.RH := Connection.real_mem hs
  have hp : ((s : ℂ) + Connection.per) ∈ Connection.RH := Connection.per_mem hsm
  have sol : ∀ a, Connection.Sol (Connection.qL m n lam ρ E) (F a) := fun a => (hF.sol a).mono Rp_sub
  have e0 : ∀ w ∈ Connection.RH, ∀ a, F a (w + Connection.per) = M a 0 * F 0 w + M a 1 * F 1 w := fun w hw a => by
    have := hM w hw a
    unfold Connection.per
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  have d1 : ∀ w ∈ Connection.RH, ∀ a, HasDerivAt (F a) (deriv (F a) w) w := fun w hw a => (((sol a).1 _ hw).differentiableAt (Connection.isOpen_RH.mem_nhds hw)).hasDerivAt
  have e1 : ∀ a, deriv (F a) (s + Connection.per) = M a 0 * deriv (F 0) s + M a 1 * deriv (F 1) s := fun a => by
    have h1 : HasDerivAt (fun w => F a (w + Connection.per)) (deriv (F a) (s + Connection.per)) s := (d1 _ hp a).comp_add_const _ _
    have h2 := ((d1 _ hsm 0).const_mul (M a 0)).add ((d1 _ hsm 1).const_mul (M a 1))
    exact h1.unique (h2.congr_of_eventuallyEq (by filter_upwards [Connection.isOpen_RH.mem_nhds hsm] with w hw using e0 w hw a))
  have W0 : F 0 s * deriv (F 1) s - deriv (F 0) s * F 1 s ≠ 0 := hF.wr s (Rp_sub hsm)
  have Wc := PhaseRule.wronskian_const Connection.isOpen_RH Connection.convex_RH.isPreconnected (sol 0).1 (sol 1).1 (sol 0).2 (sol 1).2 hp hsm
  obtain ⟨a1, a2⟩ := Connection.fund_comb hs (sol 0)
  obtain ⟨b1, b2⟩ := Connection.fund_comb hs (sol 1)
  rw [e0 _ hsm 0] at a1
  rw [e1 0] at a2
  rw [e0 _ hsm 1] at b1
  rw [e1 1] at b2
  constructor
  · rw [det_fin_two]
    refine mul_right_cancel₀ W0 ?_
    rw [e0 _ hsm 0, e0 _ hsm 1, e1 0, e1 1] at Wc
    linear_combination Wc
  · rw [trace_fin_two]
    refine mul_right_cancel₀ W0 ?_
    unfold Connection.TR
    linear_combination deriv (F 1) s * a1 - F 1 s * a2 + F 0 s * b2 - deriv (F 0) s * b1

/-- A multiple of the half-turn has a known factor. -/
lemma turn_four (hm : 0 ≤ m) {k : ℤ} (hk : 2 * m = k) {g : ℂ → ℂ} (hg : Sol Om (fun w => coeff m n lam ρ w + E) g) {c : ℂ} (hc : ∀ w ∈ Lo, g (-w) = c * g w) {w₀ : ℂ} (hw₀ : w₀ ∈ Lo) (h0 : g w₀ ≠ 0) : c ^ 4 = 1 := by
  obtain ⟨Y, h, Z, δ, L, T⟩ := exists_pair hm n lam ρ E
  have hq := differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)
  obtain ⟨β, hβ⟩ := turn_Z T hq fun w => by simp only [coeff_neg]
  obtain ⟨a, b, hab⟩ := (T.sol.mono Lo_sub).exists_comb (T.reg.sol.mono Lo_sub) (hg.mono Lo_sub) isOpen_Lo convex_Lo.isPreconnected (hq.mono Lo_sub) hw₀ (by
    have := T.wr _ (Lo_sub hw₀)
    rw [show wr Z Y w₀ = -wr Y Z w₀ by unfold wr; ring, this]; norm_num)
  have ex : ∀ j : ℤ, exp (Real.pi * I * (1 / 2 + (j : ℂ) / 2)) ^ 4 = 1 := fun j => by
    rw [← exp_nat_mul]
    refine exp_eq_one_iff.2 ⟨1 + j, ?_⟩
    push_cast; ring
  have km : (m : ℂ) = (k : ℂ) / 2 := by
    have : ((2 * m : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by rw [hk]
    push_cast at this; linear_combination this / 2
  have comb2 := (T.sol.comb T.reg.sol isOpen_Om a b)
  -- the relation holds for the combination on the upper half too
  have hU : ∀ w ∈ Lo, g (-w) = a * Z (-w) + b * Y (-w) := by
    obtain ⟨a', b', hab'⟩ := T.sol.exists_comb T.reg.sol hg isOpen_Om preconnected_Om hq (Lo_sub hw₀) (by
      have := T.wr _ (Lo_sub hw₀)
      rw [show wr Z Y w₀ = -wr Y Z w₀ by unfold wr; ring, this]; norm_num)
    obtain ⟨rfl, rfl⟩ := pair_unique T (a := a) (b := b) (a' := a') (b' := b') fun w hw => (hab hw).symm.trans (hab' (Lo_sub hw))
    exact fun w hw => hab' (Up_sub (neg_mem_Up hw))
  obtain ⟨p1, p2⟩ := pair_unique T (a := c * a) (b := c * b) (a' := a * exp (Real.pi * I * (1 / 2 - m))) (b' := a * β + b * exp (Real.pi * I * (1 / 2 + m))) fun w hw => by
    have h1 := hc w hw
    have h2 : g w = a * Z w + b * Y w := hab hw
    rw [hU w hw, hβ w hw, T.reg.turn w hw, h2] at h1
    linear_combination -h1
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      apply h0
      rw [hab hw₀, ha]; ring
    rw [ha, zero_mul, zero_add, mul_comm] at p2
    rw [mul_left_cancel₀ hb p2, km]
    exact ex k
  · rw [mul_comm] at p1
    rw [mul_left_cancel₀ ha p1, km]
    have := ex (-k)
    rwa [show (1 / 2 + ((-k : ℤ) : ℂ) / 2 : ℂ) = 1 / 2 - (k : ℂ) / 2 by push_cast; ring] at this

/-- **An eigenvector without a singular part has a multiplier with the fourth power one.** -/
theorem four_of_regular {d dn : ℕ} (hF : Ext.Basis d (dn / 2) lam ρ E F) (hM : ∀ w ∈ Rp, ∀ a, F a (w + 2 * Real.pi * I) = M.mulVec (fun b => F b w) a) (hd : M.det = 1)
    {b : Fin 2 → ℂ} (hb : ∀ a, SingularCoeff d (fun x => F a x) (b a)) {ν : ℂ} {v : Fin 2 → ℂ} (hv : v ≠ 0) (hν : M.mulVec v = ν • v) (h0 : dt v b = 0) : ν ^ 4 = 1 := by
  have hq := differentiableOn_coeff (m := d) (n := (dn : ℝ) / 2) (lam := lam) (ρ := ρ) (E := E)
  let y : ℂ → ℂ := fun w => dt v fun a => F a w
  have sy : Sol Om (fun w => coeff d (dn / 2) lam ρ w + E) y := by
    have := (hF.sol 1).comb (hF.sol 0) isOpen_Om (v 0) (-v 1)
    have e : y = fun w => v 0 * F 1 w + -v 1 * F 0 w := funext fun w => by simp only [y, dt]; ring
    rw [e]; exact this
  -- the relation of determinants
  have mul : ∀ x : Fin 2 → ℂ, ν * dt v (M.mulVec x) = dt v x := fun x => by
    obtain ⟨a1, a2⟩ := mv_eq M v
    obtain ⟨b1, b2⟩ := mv_eq M x
    rw [hν] at a1 a2
    simp only [Pi.smul_apply, smul_eq_mul] at a1 a2
    rw [det_fin_two] at hd
    unfold dt
    rw [b1, b2]
    linear_combination (M 1 0 * x 0 + M 1 1 * x 1) * a1 - (M 0 0 * x 0 + M 0 1 * x 1) * a2 + (v 0 * x 1 - v 1 * x 0) * hd
  have ν0 : ν ≠ 0 := by
    rintro rfl
    have := mul ![-v 1, v 0]
    rw [zero_mul] at this
    have k := mul ![1, 0]
    have k' := mul ![0, 1]
    simp only [zero_mul, dt, cons_val_zero, cons_val_one] at k k'
    exact hv (funext fun i => by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.zero_apply] <;> [linear_combination -k'; linear_combination k])
  obtain ⟨Y, h, Z, δ, L, T⟩ := exists_pair (m := d) d.cast_nonneg ((dn : ℝ) / 2) lam ρ E
  obtain ⟨a, ha⟩ := Separation.Corner.prop_of_singular d.cast_nonneg hq T.reg sy (by
    have h1 := ((hb 1).const_mul (v 0)).sub ((hb 0).const_mul (v 1))
    have e : v 0 * b 1 - v 1 * b 0 = 0 := h0
    rw [e] at h1
    refine h1.congr fun x => ?_
    simp only [y, dt]; ring)
  set γ := exp (Real.pi * I * (1 / 2 + (d : ℝ))) with hγ
  have ty : ∀ w ∈ Lo, y (-w) = γ * y w := fun w hw => by
    rw [ha (Up_sub (neg_mem_Up hw)), ha (Lo_sub hw)]
    have := T.reg.turn w hw
    dsimp only
    rw [this]; ring
  have γ4 : γ ^ 4 = 1 := by
    rw [hγ, ← exp_nat_mul]
    refine exp_eq_one_iff.2 ⟨1 + 2 * d, ?_⟩
    push_cast; ring
  obtain ⟨G, hG, g1, g2⟩ := hF.sharp hM
  let g : ℂ → ℂ := fun w => dt v fun a => G a w
  have sg : Sol Om (fun w => coeff (dn / 2) d (-lam) ρ w + E) g := by
    have := (hG.sol 1).comb (hG.sol 0) isOpen_Om (v 0) (-v 1)
    have e : g = fun w => v 0 * G 1 w + -v 1 * G 0 w := funext fun w => by simp only [g, dt]; ring
    rw [e]; exact this
  have tg : ∀ w ∈ Lo, g (-w) = (ν * γ)⁻¹ * g w := fun w hw => by
    have hu : w + Real.pi * I ∈ Up := add_pi_mem_Up hw
    have hl : -(w + Real.pi * I) ∈ Lo := by simp only [Lo, Up, mem_ofPred_eq, neg_im] at hu ⊢; constructor <;> linarith [hu.1, hu.2]
    have k1 : g w = y (w + Real.pi * I) := by simp only [g, y]; congr 1; exact funext fun a => g1 w (Or.inr hw) a
    have k2 : ν * g (-w) = y (-(w + Real.pi * I)) := by
      have e : (fun a => G a (-w)) = M.mulVec fun b => F b (-(w + Real.pi * I)) := funext fun a => by
        rw [g2 _ (Or.inr (neg_mem_Up hw)) a, show -w - Real.pi * I = -(w + Real.pi * I) by ring]
      simp only [g, y]
      rw [e, mul]
    have k3 := ty _ hl
    rw [neg_neg, ← k1, ← k2] at k3
    rw [k3]
    have : γ ≠ 0 := exp_ne_zero _
    field_simp
  obtain ⟨w₀, hw₀, hne⟩ : ∃ w₀ ∈ Lo, g w₀ ≠ 0 := by
    by_contra! hn
    obtain ⟨c1, c2⟩ := comb_zero hG isOpen_Lo Lo_sub lo_pt.2 (x := -v 1) (y := v 0) fun w hw => by rw [← hn w hw]; simp only [g, dt]; ring
    exact hv (funext fun i => by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Pi.zero_apply] <;> [exact c2; exact neg_eq_zero.1 c1])
  have fin := turn_four (m := (dn : ℝ) / 2) (by positivity) (k := dn) (by push_cast; ring) sg tg hw₀ hne
  rw [inv_pow, mul_pow, γ4, mul_one] at fin
  exact inv_eq_one.1 fin

/-- **The space of the matrices of the test has real dimension one.** -/
theorem test_one {m dn : ℕ} {lam : ℤ} {s : ℝ} (hs : 0 < s) (hF : Ext.Basis m (dn / 2) lam ρ E F) {C₁ C₂ : Matrix (Fin 2) (Fin 2) ℂ} (h₁ : IsTest m dn lam ρ E F C₁) (h₂ : IsTest m dn lam ρ E F C₂)
    (t0 : Connection.TR m (dn / 2) lam hs ρ E ≠ 0) (t4 : Connection.TR m (dn / 2) lam hs ρ E ^ 2 ≠ 4) : ∃ r t : ℝ, (r, t) ≠ 0 ∧ (r : ℂ) • C₁ + (t : ℂ) • C₂ = 0 := by
  obtain ⟨M, m₁, hM⟩ := h₁.turn
  obtain ⟨M', m₂, hM'⟩ := h₂.turn
  have hM : ∀ w ∈ Rp, ∀ a, F a (w + 2 * Real.pi * I) = M.mulVec (fun b => F b w) a := hM
  have hM' : ∀ w ∈ Rp, ∀ a, F a (w + 2 * Real.pi * I) = M'.mulVec (fun b => F b w) a := hM'
  obtain rfl : M = M' := by
    ext a b
    have k := comb_zero hF isOpen_Rp Rp_sub (w₀ := 1) (by simp [Rp]) (x := M a 0 - M' a 0) (y := M a 1 - M' a 1) fun w hw => by
      have := (hM w hw a).symm.trans (hM' w hw a)
      simp only [mulVec, dotProduct, Fin.sum_univ_two] at this
      linear_combination this
    fin_cases b
    exacts [sub_eq_zero.1 k.1, sub_eq_zero.1 k.2]
  obtain ⟨hd, ht⟩ := det_trace hF hM hs
  obtain ⟨b, b1, b2⟩ := h₁.zero
  obtain ⟨b', b1', b2'⟩ := h₂.zero
  obtain rfl : b = b' := funext fun a => tendsto_nhds_unique (b1 a) (b1' a)
  have e : ((-1 : ℂ) ^ dn) = (((-1 : ℝ) ^ dn : ℝ) : ℂ) := by push_cast; rfl
  rw [e] at m₁ m₂
  refine dim_one h₁.herm h₂.herm (ε := (-1) ^ dn) (by rw [← pow_mul, mul_comm, pow_mul]; norm_num) m₁ m₂ hd (by rw [ht]; exact t4) b2 b2' fun ν v hv hν h0 => ?_
  have h4 := four_of_regular hF hM hd b1 hv hν h0
  -- the characteristic equation
  have hc : ν ^ 2 - M.trace * ν + 1 = 0 := by
    have : (M - ν • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := exists_mulVec_eq_zero_iff.1 ⟨v, hv, by rw [sub_mulVec, smul_mulVec, one_mulVec, hν, sub_self]⟩
    rw [det_fin_two] at this hd
    rw [trace_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero] at this
    linear_combination this - hd
  have ν0 : ν ≠ 0 := by rintro rfl; norm_num at h4
  rw [ht] at hc
  have h5 : (ν ^ 2 - 1) * (ν ^ 2 + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 h5 with h | h
  · refine t4 ?_
    have : (Connection.TR m (dn / 2) lam hs ρ E * ν) ^ 2 = 4 * ν ^ 2 := by
      rw [show Connection.TR m (dn / 2) lam hs ρ E * ν = 2 by linear_combination h - hc]
      linear_combination -4 * h
    rw [mul_pow] at this
    exact mul_right_cancel₀ (pow_ne_zero 2 ν0) this
  · refine t0 ?_
    have : Connection.TR m (dn / 2) lam hs ρ E * ν = 0 := by linear_combination h - hc
    exact (mul_eq_zero.1 this).resolve_right ν0

/-- The conjugate of the trace. -/
theorem test_conj {m dn : ℕ} {lam : ℤ} {s : ℝ} (hs : 0 < s) (hF : Ext.Basis m (dn / 2) lam ρ E F) {C : Matrix (Fin 2) (Fin 2) ℂ} (h : IsTest m dn lam ρ E F C) (h0 : C ≠ 0) :
    (starRingEnd ℂ) (Connection.TR m (dn / 2) lam hs ρ E) = (((-1 : ℝ) ^ dn : ℝ) : ℂ) * Connection.TR m (dn / 2) lam hs ρ E := by
  obtain ⟨M, m₁, hM⟩ := h.turn
  obtain ⟨hd, ht⟩ := det_trace hF hM hs
  have e : ((-1 : ℂ) ^ dn) = (((-1 : ℝ) ^ dn : ℝ) : ℂ) := by push_cast; rfl
  rw [e] at m₁
  rw [← ht]
  exact trace_conj h.herm h0 (by rw [← pow_mul, mul_comm, pow_mul]; norm_num) m₁ hd

end Separation.One

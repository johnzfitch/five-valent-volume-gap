/-
"The Other Conserved Quantity" (`conserved.tex`), Corollary 6.1, the limits `U(l)²`, part 1: the solutions of the left problem form a polynomial family in the frequency.
-/
import TwoReflections.LeftSolution
import TwoReflections.LeftUniqueShift

namespace ConservedQuantity.Share

open TwoReflections TwoReflections.Left Polynomial

/-- A polynomial family of solutions that are not zero for `0 < p ≤ 1`. -/
def PolyFam (S a dn R : ℕ) (Q : ℤ → ℤ → ℂ[X]) : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 → IsLeft S (-a) dn R (p * Complex.I) (fun i k => (Q i k).eval (p * Complex.I)) ∧ (fun i k => (Q i k).eval (p * Complex.I)) ≠ (0 : Fun)

lemma smul_cancel {c : ℂ} (hc : c ≠ 0) {f g : Fun} (h : ∀ i k, g i k = c * f i k) : f = fun i k => c⁻¹ * g i k :=
  funext fun i => funext fun k => by rw [h, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Two solutions that are not zero differ by a factor that is not zero. -/
lemma factor {S R : ℕ} {m dn : ℤ} {p : ℝ} (hR0 : 0 < R) (hp : 0 < p) (hS : 0 < S) (hpar : (dn - S) % 2 = 0) {f g : Fun} (hf : IsLeft S m dn R (p * Complex.I) f)
    (hg : IsLeft S m dn R (p * Complex.I) g) (hf0 : f ≠ 0) (hg0 : g ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ ∀ i k, g i k = c * f i k := by
  obtain ⟨c, hc⟩ := left_unique hR0 hp hS hpar f g hf hg hf0
  refine ⟨c, ?_, fun i k => sub_eq_zero.1 (hc i k)⟩
  rintro rfl
  exact hg0 (funext fun i => funext fun k => by simpa using hc i k)

theorem polyFam_base {S a dn : ℕ} (hS : 0 < S) (hpar : dn % 2 = S % 2) : ∃ Q, PolyFam S a dn S Q := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, 2 * κ = (S : ℤ) + 4 - 2 * a + dn := ⟨((S : ℤ) + 4 - 2 * a + dn) / 2, by omega⟩
  obtain ⟨G, hF, K, c₀, t₀, hK, hc, H⟩ := left_main (κ := κ) hS (a := a) (dn := dn) hpar hκ 1
  choose Q hQ using hF.poly
  refine ⟨Q, fun p hp hp1 => ?_⟩
  have e : (fun i k => (Q i k).eval (p * Complex.I)) = G (p * Complex.I) := funext fun i => funext fun k => (hQ i k _).symm
  rw [e]
  refine ⟨⟨hF.supp _, hF.eqM _, hF.eqC _⟩, fun h0 => ?_⟩
  obtain ⟨v, hv, h⟩ := H p hp hp1
  have key : ∀ t, t₀ ≤ t → c₀ ≤ K / (nu S t) ^ (3 / 4 : ℝ) := fun t ht => by
    have h1 := h t ht 0 (Nat.zero_le _)
    have h2 := h t ht 1 hS
    have q0 : ∀ j, qv S κ (G (p * Complex.I)) t j = 0 := fun j => by rw [h0]; simp [qv]
    rw [q0, zero_sub, norm_neg] at h1 h2
    have hn : 0 < nu S t := by unfold nu; positivity
    have hw : ‖(nu S t : ℂ) ^ (-(p * Complex.I))‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hn]; simp
    have h3 := norm_add_le (v * ((nu S t : ℂ) ^ (-(p * Complex.I)) + (-1) ^ (0 + 1) * reflLeft S a dn S p * (nu S t : ℂ) ^ (p * Complex.I)))
      (v * ((nu S t : ℂ) ^ (-(p * Complex.I)) + (-1) ^ (1 + 1) * reflLeft S a dn S p * (nu S t : ℂ) ^ (p * Complex.I)))
    rw [show v * ((nu S t : ℂ) ^ (-(p * Complex.I)) + (-1) ^ (0 + 1) * reflLeft S a dn S p * (nu S t : ℂ) ^ (p * Complex.I)) +
      v * ((nu S t : ℂ) ^ (-(p * Complex.I)) + (-1) ^ (1 + 1) * reflLeft S a dn S p * (nu S t : ℂ) ^ (p * Complex.I)) = 2 * v * (nu S t : ℂ) ^ (-(p * Complex.I)) by ring,
      norm_mul, norm_mul, hw, Complex.norm_ofNat] at h3
    have h4 := h3.trans (add_le_add h1 h2)
    linarith
  have hlim : Filter.Tendsto (fun t : ℕ => K / (nu S t) ^ (3 / 4 : ℝ)) Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.div_atTop tendsto_const_nhds ((tendsto_rpow_atTop (by norm_num)).comp ?_)
    refine Filter.tendsto_atTop_mono (fun t => ?_) tendsto_natCast_atTop_atTop
    unfold nu; linarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
  obtain ⟨t, h1, h2⟩ := ((hlim.eventually (gt_mem_nhds hc)).and (Filter.eventually_ge_atTop t₀)).exists
  exact absurd (key t h2) (not_le.2 h1)

open Classical in
/-- The raising operator on polynomial families. -/
noncomputable def raiseQ (S a dn : ℕ) (Q : ℤ → ℤ → ℂ[X]) : ℤ → ℤ → ℂ[X] := fun i k => if OnGrid (S + 2) (-a) dn i k then
    C (rW ((-a : ℤ) : ℂ) i) * Q (i - 1) k + C (rE ((-a : ℤ) : ℂ) i) * Q (i + 1) k + C (rS (((dn : ℤ) : ℂ) / 2) (off S + k)) * Q i (k - 1) + C (rN (((dn : ℤ) : ℂ) / 2) (off S + k)) * Q i (k + 1)
  else 0

lemma raiseQ_eval (S a dn : ℕ) (Q : ℤ → ℤ → ℂ[X]) (x : ℂ) :
    (fun i k => (raiseQ S a dn Q i k).eval x) = cut (S + 2) (-a) dn (raise (off S) ((-a : ℤ) : ℂ) (((dn : ℤ) : ℂ) / 2) fun i k => (Q i k).eval x) := by
  funext i k
  unfold raiseQ cut raise
  split_ifs <;> simp

theorem polyFam {R a dn : ℕ} (hR0 : 0 < R) (hpar : dn % 2 = R % 2) (q : ℕ) : ∃ Q, PolyFam (R + 2 * q) a dn R Q := by
  induction q with
  | zero => exact polyFam_base hR0 hpar
  | succ q ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨κ, hκ⟩ : ∃ κ : ℤ, 2 * κ = ((R + 2 * q : ℕ) : ℤ) + 4 - 2 * a + dn := ⟨(((R + 2 * q : ℕ) : ℤ) + 4 - 2 * a + dn) / 2, by omega⟩
    obtain ⟨G, α, β, c₀, h⟩ := tower (a := a) hR0 hpar 1 q hκ
    have hn := h.next (by omega) (by omega) (by omega) (by omega) (by push_cast at hκ ⊢; linarith)
    refine ⟨raiseQ (R + 2 * q) a dn Q, fun p hp hp1 => ?_⟩
    obtain ⟨c, hc, hcQ⟩ := factor hR0 hp (by omega) (by omega) (h.lev.left p hp hp1) (hQ p hp hp1).1 (h.ne_zero hR0 (by omega) (by omega) hp hp1) (hQ p hp hp1).2
    have e : (fun i k => (raiseQ (R + 2 * q) a dn Q i k).eval (p * Complex.I)) = fun i k => c * raiseG (R + 2 * q) (-a) dn G p i k := by
      rw [raiseQ_eval]
      funext i k
      unfold raiseG cut raise
      dsimp only
      simp only [hcQ]
      split_ifs <;> ring
    have h1 := hn.lev.left p hp hp1
    have h2 := hn.ne_zero hR0 (by omega) (by omega) hp hp1
    rw [e]
    refine ⟨h1.smul c, fun h0 => h2 (funext fun i => funext fun k => ?_)⟩
    exact (mul_eq_zero.1 (congrFun (congrFun h0 i) k)).resolve_left hc

end ConservedQuantity.Share

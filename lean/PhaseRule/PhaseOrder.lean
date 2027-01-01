/-
The orders of `Γ` and of `Q` at a real point: the order of `Γ` is `-1` at the integers `0, -1, -2, …` and zero elsewhere.
-/
import PhaseRule.PhaseFormula

namespace PhaseRule.PhaseAux

open Complex Filter Topology

open Classical in
/-- The order of `Γ`. -/
noncomputable def gammaOrder (s : ℂ) : ℤ := if ∃ n : ℕ, s = -n then -1 else 0

lemma order_Gamma_of_ne {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) : meromorphicOrderAt Gamma s = (0 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff (Meromorphic.Gamma s)]
  exact ⟨Gamma, analyticAt_Gamma hs, Gamma_ne_zero hs, Eventually.of_forall fun z => by simp⟩

/-- `Γ(z) = Γ(z + 1) / z` for the orders. -/
lemma order_Gamma_shift (s : ℂ) : meromorphicOrderAt Gamma s = meromorphicOrderAt Gamma (s + 1) - meromorphicOrderAt (fun z : ℂ => z) s := by
  have h1 : Gamma =ᶠ[𝓝[≠] s] fun z => (Gamma ∘ fun z => z + 1) z / z := by
    have h2 : ∀ᶠ z in 𝓝[≠] s, z ≠ 0 := by
      rcases eq_or_ne s 0 with rfl | hs
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hs)
    filter_upwards [h2] with z hz
    rw [Function.comp, Gamma_add_one z hz, mul_div_cancel_left₀ _ hz]
  have hg : AnalyticAt ℂ (fun z : ℂ => z + 1) s := by fun_prop
  have hd : deriv (fun z : ℂ => z + 1) s ≠ 0 := by simp
  have hm : MeromorphicAt (Gamma ∘ fun z : ℂ => z + 1) s :=
    MeromorphicAt.comp_analyticAt (g := fun z : ℂ => z + 1) (Meromorphic.Gamma (s + 1)) hg
  rw [meromorphicOrderAt_congr h1, fun_meromorphicOrderAt_div (g := fun z : ℂ => z) hm (MeromorphicAt.id s),
    meromorphicOrderAt_comp_of_deriv_ne_zero hg hd]

lemma order_Gamma_neg_nat (n : ℕ) : meromorphicOrderAt Gamma (-(n : ℂ)) = (-1 : ℤ) := by
  induction n with
  | zero =>
    have h1 : meromorphicOrderAt (fun z : ℂ => z) 0 = (1 : ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff (f := fun z : ℂ => z) (MeromorphicAt.id 0)]
      exact ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z => by simp⟩
    rw [Nat.cast_zero, neg_zero, order_Gamma_shift, h1, order_Gamma_of_ne (ne_neg_of_re_pos (by simp))]
    rfl
  | succ n ih =>
    have h0 : -((n + 1 : ℕ) : ℂ) ≠ 0 := neg_ne_zero.2 (by exact_mod_cast n.succ_ne_zero)
    have h1 : meromorphicOrderAt (fun z : ℂ => z) (-((n + 1 : ℕ) : ℂ)) = (0 : ℤ) := by
      rw [meromorphicOrderAt_eq_int_iff (f := fun z : ℂ => z) (MeromorphicAt.id _)]
      exact ⟨fun z => z, analyticAt_id, h0, Eventually.of_forall fun z => by simp⟩
    rw [order_Gamma_shift, h1, show -((n + 1 : ℕ) : ℂ) + 1 = -(n : ℂ) by push_cast; ring, ih]
    rfl

lemma order_Gamma (s : ℂ) : meromorphicOrderAt Gamma s = gammaOrder s := by
  rw [gammaOrder]
  split_ifs with h
  · obtain ⟨n, rfl⟩ := h
    exact order_Gamma_neg_nat n
  · exact order_Gamma_of_ne fun n hn => h ⟨n, hn⟩

lemma order_Gamma_comp {f : ℂ → ℂ} {r : ℂ} (hf : AnalyticAt ℂ f r) (hd : deriv f r ≠ 0) :
    MeromorphicAt (fun z => Gamma (f z)) r ∧ meromorphicOrderAt (fun z => Gamma (f z)) r = gammaOrder (f r) :=
  ⟨(Meromorphic.Gamma (f r)).comp_analyticAt hf, (meromorphicOrderAt_comp_of_deriv_ne_zero (f := Gamma) hf hd).trans (order_Gamma _)⟩

/-- The order of a quotient of the shape of `𝒢`. -/
lemma order_shape {a : ℂ → ℂ} {b : Fin 3 → ℂ → ℂ} {r : ℂ} (ha : AnalyticAt ℂ a r) (ha' : deriv a r ≠ 0) (hb : ∀ i, AnalyticAt ℂ (b i) r)
    (hb' : ∀ i, deriv (b i) r ≠ 0) : MeromorphicAt (fun z => Gamma (a z) ^ 2 / ∏ i, Gamma (b i z)) r ∧
      meromorphicOrderAt (fun z => Gamma (a z) ^ 2 / ∏ i, Gamma (b i z)) r =
        ((2 * gammaOrder (a r) - (gammaOrder (b 0 r) + gammaOrder (b 1 r) + gammaOrder (b 2 r)) : ℤ) : WithTop ℤ) := by
  obtain ⟨h1, h2⟩ := order_Gamma_comp ha ha'
  have h3 := fun i => (order_Gamma_comp (hb i) (hb' i)).1
  have h4 := fun i => (order_Gamma_comp (hb i) (hb' i)).2
  have h5 : MeromorphicAt (fun z => ∏ i, Gamma (b i z)) r := by
    simp only [Fin.prod_univ_three]
    exact ((h3 0).mul (h3 1)).mul (h3 2)
  refine ⟨(h1.pow 2).div h5, ?_⟩
  rw [fun_meromorphicOrderAt_div (h1.fun_pow 2) h5, fun_meromorphicOrderAt_pow h1, h2, meromorphicOrderAt_fun_prod fun i _ => h3 i,
    Fin.sum_univ_three, h4, h4, h4]
  rfl

/-- The order of `Q` at `r`. -/
noncomputable def orderQ (D : Fin 3 → ℝ) (r : ℂ) : ℤ :=
  2 * gammaOrder (1 + r) - (gammaOrder ((1 + D 0 + r) / 2) + gammaOrder ((1 + D 1 + r) / 2) + gammaOrder ((1 + D 2 + r) / 2)) -
    (2 * gammaOrder (1 + -r) - (gammaOrder ((1 + D 0 + -r) / 2) + gammaOrder ((1 + D 1 + -r) / 2) + gammaOrder ((1 + D 2 + -r) / 2)))

theorem order_bigQ (D : Fin 3 → ℝ) (r : ℂ) : MeromorphicAt (bigQ D) r ∧ meromorphicOrderAt (bigQ D) r = orderQ D r := by
  have d1 : HasDerivAt (fun z : ℂ => 1 + z) 1 r := (hasDerivAt_id' r).const_add 1
  have d2 : HasDerivAt (fun z : ℂ => 1 + -z) (-1) r := (hasDerivAt_neg' r).const_add 1
  have d3 : ∀ i, HasDerivAt (fun z : ℂ => (1 + D i + -z) / 2) (-1 / 2) r := fun i => ((hasDerivAt_neg' r).const_add _).div_const 2
  obtain ⟨h1, h2⟩ := order_shape (a := fun z => 1 + z) (b := fun i z => (1 + D i + z) / 2) (r := r) (by fun_prop)
    (by rw [d1.deriv]; norm_num) (fun i => by fun_prop) fun i => by rw [(hasDerivAt_half (D i) r).deriv]; norm_num
  obtain ⟨h3, h4⟩ := order_shape (a := fun z => 1 + -z) (b := fun i z => (1 + D i + -z) / 2) (r := r) (by fun_prop)
    (by rw [d2.deriv]; norm_num) (fun i => by fun_prop) fun i => by rw [(d3 i).deriv]; norm_num
  refine ⟨h1.div h3, ?_⟩
  exact (fun_meromorphicOrderAt_div h1 h3).trans (by rw [h2, h4]; rfl)

/-! ### The order at a half-integer -/

/-- The indicator of the integers `a ≤ 0` divisible by four. -/
def hit (a : ℤ) : ℤ := if a ≤ 0 ∧ a % 4 = 0 then 1 else 0

lemma gammaOrder_quarter {s : ℂ} {a : ℤ} (h : s = a / 4) : gammaOrder s = -hit a := by
  have h1 : (∃ n : ℕ, s = -n) ↔ a ≤ 0 ∧ a % 4 = 0 := by
    constructor
    · rintro ⟨n, hn⟩
      have h2 : (a : ℂ) = ((-4 * n : ℤ) : ℂ) := by push_cast; linear_combination 4 * hn - 4 * h
      have h3 : a = -4 * n := by exact_mod_cast h2
      omega
    · rintro ⟨h2, h3⟩
      refine ⟨(-a / 4).toNat, ?_⟩
      have h4 : a = -4 * ((-a / 4).toNat : ℤ) := by omega
      have h5 : (a : ℂ) = -4 * ((-a / 4).toNat : ℂ) := by exact_mod_cast congrArg (Int.cast (R := ℂ)) h4
      rw [h, h5]
      ring
  rw [gammaOrder, hit]
  by_cases h2 : a ≤ 0 ∧ a % 4 = 0
  · rw [ite_eq_left (h1.2 h2), ite_eq_left h2]
  · rw [ite_eq_right (mt h1.1 h2), ite_eq_right h2, neg_zero]

end PhaseRule.PhaseAux

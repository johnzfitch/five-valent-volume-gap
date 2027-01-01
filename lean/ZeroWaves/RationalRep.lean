/-
Functions that are polynomials in `ξ = 1 / (X - c)` and `η = 1 / (X + c)` with coefficients in `ℚ[X]`: bidegree, constant term, and the top
coefficient at `X = 0`. The mean over `t` of such a function is its constant term plus a function of the form in `Rat`.
-/
import ZeroWaves.RationalMean

namespace ZeroWaves

open Polynomial Real

/-- Evaluation of a polynomial in `η` over the polynomials in `ξ` over `ℚ[X]`. -/
noncomputable def ev (x ξ η : ℝ) : ℚ[X][X][X] →+* ℝ := eval₂RingHom (eval₂RingHom (aeval x : ℚ[X] →ₐ[ℚ] ℝ).toRingHom ξ) η

/-- `F(x, ξ, η)` is a polynomial of bidegree at most `(a, b)` in `(ξ, η)` with the constant term `c` and the top coefficient `t` at `x = 0`. -/
def Rep (a b : ℕ) (c : ℚ[X]) (t : ℚ) (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ Φ : ℚ[X][X][X], Φ.natDegree ≤ b ∧ (∀ j, (Φ.coeff j).natDegree ≤ a) ∧ (Φ.coeff 0).coeff 0 = c ∧ ((Φ.coeff b).coeff a).eval 0 = t ∧
    ∀ x ξ η, F x ξ η = ev x ξ η Φ

lemma Rep.congr {a b : ℕ} {c : ℚ[X]} {t : ℚ} {F G : ℝ → ℝ → ℝ → ℝ} (h : Rep a b c t F) (e : ∀ x ξ η, G x ξ η = F x ξ η) : Rep a b c t G := by
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨Φ, h1, h2, h3, h4, fun x ξ η => by rw [e, h5]⟩

lemma Rep.const (p : ℚ[X]) : Rep 0 0 p (p.eval 0) fun x _ _ => aeval x p := by
  refine ⟨C (C p), by simp, fun j => ?_, by simp, by simp, fun x ξ η => by simp [ev]⟩
  rw [coeff_C]; split_ifs <;> simp

lemma Rep.add {a b : ℕ} {c d : ℚ[X]} {t u : ℚ} {F G : ℝ → ℝ → ℝ → ℝ} (hF : Rep a b c t F) (hG : Rep a b d u G) :
    Rep a b (c + d) (t + u) fun x ξ η => F x ξ η + G x ξ η := by
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := hF
  obtain ⟨Ψ, k1, k2, k3, k4, k5⟩ := hG
  exact ⟨Φ + Ψ, natDegree_add_le_of_degree_le h1 k1, fun j => by rw [coeff_add]; exact natDegree_add_le_of_degree_le (h2 j) (k2 j),
    by simp [h3, k3], by simp [h4, k4], fun x ξ η => by change F x ξ η + G x ξ η = _; rw [map_add, h5, k5]⟩

lemma Rep.mul {a b a' b' : ℕ} {c d : ℚ[X]} {t u : ℚ} {F G : ℝ → ℝ → ℝ → ℝ} (hF : Rep a b c t F) (hG : Rep a' b' d u G) :
    Rep (a + a') (b + b') (c * d) (t * u) fun x ξ η => F x ξ η * G x ξ η := by
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := hF
  obtain ⟨Ψ, k1, k2, k3, k4, k5⟩ := hG
  refine ⟨Φ * Ψ, natDegree_mul_le_of_le h1 k1, fun j => ?_, by rw [mul_coeff_zero, mul_coeff_zero, h3, k3], ?_, fun x ξ η => by
    change F x ξ η * G x ξ η = _; rw [map_mul, h5, k5]⟩
  · rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun p _ => natDegree_mul_le_of_le (h2 _) (k2 _)
  · rw [coeff_mul_add_eq_of_natDegree_le h1 k1, coeff_mul_add_eq_of_natDegree_le (h2 _) (k2 _), eval_mul, h4, k4]

/-- Larger bidegrees are allowed; the top coefficient is then zero. -/
lemma Rep.lift {a b a' b' : ℕ} {c : ℚ[X]} {t : ℚ} {F : ℝ → ℝ → ℝ → ℝ} (hF : Rep a b c t F) (ha : a ≤ a') (hb : b ≤ b') (h : a + b < a' + b') :
    Rep a' b' c 0 F := by
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := hF
  refine ⟨Φ, h1.trans hb, fun j => (h2 j).trans ha, h3, ?_, h5⟩
  rcases Nat.lt_or_ge b b' with hb' | hb'
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 hb')]; simp
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h2 b') (show a < a' by omega))]; simp

lemma Rep.sum {a b : ℕ} (s : Finset ℕ) {c : ℕ → ℚ[X]} {t : ℕ → ℚ} {F : ℕ → ℝ → ℝ → ℝ → ℝ} (h : ∀ i ∈ s, Rep a b (c i) (t i) (F i)) :
    Rep a b (∑ i ∈ s, c i) (∑ i ∈ s, t i) fun x ξ η => ∑ i ∈ s, F i x ξ η := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp, by simp, by simp, by simp, by simp⟩
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i s)).add (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

lemma Rep.pow {a b : ℕ} {c : ℚ[X]} {t : ℚ} {F : ℝ → ℝ → ℝ → ℝ} (h : Rep a b c t F) (k : ℕ) :
    Rep (k * a) (k * b) (c ^ k) (t ^ k) fun x ξ η => F x ξ η ^ k := by
  induction k with
  | zero => simpa using Rep.const 1
  | succ k ih =>
    have := ih.mul h
    simp only [← pow_succ] at this
    rwa [Nat.succ_mul, Nat.succ_mul]

lemma Rep.smul {a b : ℕ} {c : ℚ[X]} {t : ℚ} {F : ℝ → ℝ → ℝ → ℝ} (h : Rep a b c t F) (r : ℚ) :
    Rep a b (C r * c) (r * t) fun x ξ η => (r : ℝ) * F x ξ η := by
  have := (Rep.const (C r)).mul h
  simpa using this

/-- A polynomial of a function of bidegree `(a, b)`. -/
lemma Rep.poly {a b : ℕ} {t : ℚ} {F : ℝ → ℝ → ℝ → ℝ} (hab : 0 < a + b) (h : Rep a b X t F) {p : ℚ[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    Rep (k * a) (k * b) p (p.coeff k * t ^ k) fun x ξ η => aeval (F x ξ η) p := by
  have h1 : Rep (k * a) (k * b) (∑ i ∈ Finset.range (k + 1), C (p.coeff i) * X ^ i) (∑ i ∈ Finset.range (k + 1), if i = k then p.coeff k * t ^ k else 0)
      fun x ξ η => ∑ i ∈ Finset.range (k + 1), (p.coeff i : ℝ) * F x ξ η ^ i := by
    refine Rep.sum _ fun i hi => ?_
    have hi := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h2 := (h.pow i).smul (p.coeff i)
    split_ifs with hk
    · subst hk; exact h2
    · refine h2.lift (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_right _ hi) ?_
      rw [← mul_add, ← mul_add]; exact Nat.mul_lt_mul_of_pos_right (by omega) hab
  have hs : ∑ i ∈ Finset.range (k + 1), C (p.coeff i) * X ^ i = p := (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm
  rw [hs] at h1
  rw [Finset.sum_ite_eq' , ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self k))] at h1
  refine h1.congr fun x ξ η => ?_
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  exact Finset.sum_congr rfl fun i _ => by rw [Rat.smul_def]

lemma Rat.sum {D : ℕ} {ι : Type*} (s : Finset ι) {v : ι → ℚ} {f : ι → ℝ → ℝ} (h : ∀ i ∈ s, Rat D (v i) (f i)) :
    Rat D (∑ i ∈ s, v i) fun q => ∑ i ∈ s, f i q := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self i s)).add (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

/-- The mean of a represented function. -/
noncomputable def mean (F : ℝ → ℝ → ℝ → ℝ) (q : ℝ) : ℝ := avg fun c => F (xq q) (1 / (xq q - c)) (1 / (xq q + c))

lemma ev_eq (x ξ η : ℝ) {Φ : ℚ[X][X][X]} {a b : ℕ} (h1 : Φ.natDegree ≤ b) (h2 : ∀ j, (Φ.coeff j).natDegree ≤ a) :
    ev x ξ η Φ = ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1), aeval x ((Φ.coeff p.2).coeff p.1) * (ξ ^ p.1 * η ^ p.2) := by
  rw [Finset.sum_product_right, ev, coe_eval₂RingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le h1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coe_eval₂RingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (h2 j)), Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_assoc]

lemma Rep.mean_sum {a b : ℕ} {c : ℚ[X]} {t : ℚ} {F : ℝ → ℝ → ℝ → ℝ} (h : Rep a b c t F) : ∃ φ : ℕ × ℕ → ℚ[X], φ (0, 0) = c ∧ (φ (a, b)).eval 0 = t ∧
    ∀ q, q ≠ 0 → |q| < 1 → mean F q - aeval (xq q) c =
      ∑ p ∈ (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).erase (0, 0), aeval (xq q) (φ p) * jm p.1 p.2 q := by
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun p => (Φ.coeff p.2).coeff p.1, h3, h4, fun q hq hq1 => ?_⟩
  have e : mean F q = ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1), aeval (xq q) ((Φ.coeff p.2).coeff p.1) * jm p.1 p.2 q := by
    unfold mean avg jm avg
    simp only [h5, ev_eq _ _ _ h1 h2]
    rw [intervalIntegral.integral_finsetSum fun p _ => ((cont_term hq hq1 p.1 p.2).const_mul _).intervalIntegrable _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_const_mul]; ring
  rw [e, ← Finset.add_sum_erase _ _ (show ((0, 0) : ℕ × ℕ) ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) by simp), jm_zero]
  simp only [h3]; ring

/-- The mean, if both variables occur. -/
lemma Rep.mean_rat {a b : ℕ} {c : ℚ[X]} {t : ℚ} {F : ℝ → ℝ → ℝ → ℝ} (h : Rep a b c t F) (ha : 1 ≤ a) (hb : 1 ≤ b) (ht : t ≠ 0) :
    ∃ v, v ≠ 0 ∧ Rat (a + b - 1) v fun q => mean F q - aeval (xq q) c := by
  obtain ⟨φ, _, h2, h3⟩ := h.mean_sum
  obtain ⟨v, hv, hv'⟩ := jm_rat_mixed (a - 1 + (b - 1)) (a - 1) (b - 1) rfl
  rw [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega, show a - 1 + (b - 1) + 1 = a + b - 1 by omega] at hv'
  refine ⟨t * v, mul_ne_zero ht hv.ne', ?_⟩
  have h4 := Rat.sum ((Finset.range (a + 1) ×ˢ Finset.range (b + 1)).erase (0, 0)) (D := a + b - 1) (v := fun p => if p = (a, b) then t * v else 0)
    (f := fun p q => aeval (xq q) (φ p) * jm p.1 p.2 q) (fun p hp => by
      obtain ⟨i, j⟩ := p
      simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, Finset.mem_product, Finset.mem_range] at hp
      by_cases he : (i, j) = (a, b)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have := hv'.mul_poly (φ (i, j))
        rw [h2] at this; simpa using this
      · rw [ite_eq_right he]
        have he' : ¬(i = a ∧ j = b) := fun h => he (by rw [h.1, h.2])
        have h0 : Rat (a + b - 1) 0 (jm i j) := by
          rcases i with _ | i
          · obtain ⟨w, hw⟩ := (jm_rat_pure (j - 1)).1
            rw [show j - 1 + 1 = j by omega] at hw
            exact (hw.congr fun q _ _ => jm_symm j q).lift (by omega)
          · rcases j with _ | j
            · obtain ⟨w, hw⟩ := (jm_rat_pure i).1
              exact hw.lift (by omega)
            · obtain ⟨w, _, hw⟩ := jm_rat_mixed (i + j) i j rfl
              exact hw.lift (by omega)
        simpa using h0.mul_poly (φ (i, j)))
  rw [Finset.sum_ite_eq', ite_eq_left (by simp; omega)] at h4
  exact h4.congr fun q hq hq1 => h3 q hq hq1

/-- The mean, if only the first variable occurs. -/
lemma Rep.mean_rat_pure {a : ℕ} {c : ℚ[X]} {t : ℚ} {F : ℝ → ℝ → ℝ → ℝ} (h : Rep a 0 c t F) :
    ∃ v, Rat 0 v fun q => mean F q - aeval (xq q) c := by
  obtain ⟨φ, _, h2, h3⟩ := h.mean_sum
  have h1 : ∀ i : ℕ, ∃ v, Rat 0 v (jm (i + 1) 0) := fun i => (jm_rat_pure i).1
  choose v hv using h1
  have h4 := Rat.sum ((Finset.range (a + 1) ×ˢ Finset.range (0 + 1)).erase (0, 0)) (D := 0) (v := fun p => (φ p).eval 0 * v (p.1 - 1))
    (f := fun p q => aeval (xq q) (φ p) * jm p.1 p.2 q) (fun p hp => by
      obtain ⟨i, j⟩ := p
      simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq, Finset.mem_product, Finset.mem_range] at hp
      obtain rfl : j = 0 := by omega
      obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact (hv i).mul_poly _)
  exact ⟨_, h4.congr fun q hq hq1 => h3 q hq hq1⟩

end ZeroWaves

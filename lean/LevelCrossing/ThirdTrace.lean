/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the traces of the exact pairs as double series, and the bound for all but the first term.
-/
import LevelCrossing.ThirdSyn
import LevelCrossing.ThirdSer
import LevelCrossing.ThirdKey
import LevelCrossing.ThirdFin

namespace LevelCrossing.ThirdTrace

open Complex Set Filter Topology ComplexConjugate PhaseRule PhaseRule.Connection ThirdBasis ThirdEnd ThirdSer ThirdFin

/-- The frequency of the term `(k, n)`. -/
noncomputable def mm (j : ℕ) (p : ℕ × ℕ) : ℝ := fr j + ((p.2 : ℤ) - p.1 : ℤ)

/-- **The two synthesis bounds.** -/
theorem syn_pair {K X : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X) (hKX : K * X ≤ 0.09) {Θ : ℕ → ℝ} {c : ℕ → ℕ × ℕ → ℂ} (c0 : ∀ j, c j (0, 0) = 1)
    (hc : ∀ j p, p ≠ (0, 0) → |mm j p| * ‖c j p‖ ≤ 1 / 4 * K ^ (p.1 + p.2)) {Z : ℕ → ℝ → ℝ}
    (hZ : ∀ j t, HasSum (fun p : ℕ × ℕ => mm j p * X ^ (p.1 + p.2) * (c j p * exp ((Θ j + mm j p * t : ℝ) * I)).re) (Z j t)) :
    Syn (fun j t => (Z j t + Z j (-t)) / 2 - fr j * (Real.cos (Θ j) * Real.cos (fr j * t))) (1 / 10) ∧
      Syn (fun j t => (Z j (-t) - Z j t) / 2 - fr j * (Real.sin (Θ j) * Real.sin (fr j * t))) (1 / 10) := by
  have m0 : ∀ j, mm j (0, 0) = fr j := fun j => by simp [mm]
  have ex : ∀ (j : ℕ) (p : ℕ × ℕ) (t : ℝ), (c j p * exp ((Θ j + mm j p * t : ℝ) * I)).re =
      (c j p * exp ((Θ j : ℝ) * I)).re * Real.cos (mm j p * t) - (c j p * exp ((Θ j : ℝ) * I)).im * Real.sin (mm j p * t) := fun j p t => by
    have : exp ((Θ j + mm j p * t : ℝ) * I) = exp ((Θ j : ℝ) * I) * exp ((mm j p * t : ℝ) * I) := by rw [← exp_add]; push_cast; ring_nf
    rw [this, ← mul_assoc, mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  have nm : ∀ j p, ‖c j p * exp ((Θ j : ℝ) * I)‖ = ‖c j p‖ := fun j p => by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hKX0 : 0 ≤ K * X := mul_nonneg hK hX
  have bd : ∀ j p x, p ≠ (0, 0) → |x| ≤ ‖c j p‖ → |mm j p * X ^ (p.1 + p.2) * x| ≤ 1 / 4 * (K * X) ^ (p.1 + p.2) := fun j p x hp hx => by
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hX _), mul_pow]
    calc _ = |mm j p| * |x| * X ^ (p.1 + p.2) := by ring
      _ ≤ 1 / 4 * K ^ (p.1 + p.2) * X ^ (p.1 + p.2) := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans (hc j p hp)) (pow_nonneg hX _)
      _ = _ := by ring
  constructor
  · refine ThirdSyn.syn_of_series true (C := fun j p => if p = (0, 0) then 0 else mm j p * X ^ (p.1 + p.2) * (c j p * exp ((Θ j : ℝ) * I)).re) hKX0 hKX
      (fun j => if_pos rfl) (fun j p hp => ?_) fun j t _ => ?_
    · simp only [hp, if_false]; exact bd j p _ hp ((abs_re_le_norm _).trans (nm j p).le)
    · have h1 := (((hZ j t).add (hZ j (-t))).div_const 2).sub (hasSum_ite_eq ((0, 0) : ℕ × ℕ) (fr j * (Real.cos (Θ j) * Real.cos (fr j * t))))
      refine h1.congr_fun fun p => ?_
      rw [ex, ex, mul_neg, Real.cos_neg, Real.sin_neg]
      show _ * ThirdSyn.trg true (mm j p) t = _
      unfold ThirdSyn.trg
      by_cases hp : p = (0, 0)
      · subst hp; simp only [if_true, c0, m0, one_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]; simp; ring
      · simp only [hp, if_false, if_true]; ring
  · refine ThirdSyn.syn_of_series false (C := fun j p => if p = (0, 0) then 0 else mm j p * X ^ (p.1 + p.2) * (c j p * exp ((Θ j : ℝ) * I)).im) hKX0 hKX
      (fun j => if_pos rfl) (fun j p hp => ?_) fun j t _ => ?_
    · simp only [hp, if_false]; exact bd j p _ hp ((abs_im_le_norm _).trans (nm j p).le)
    · have h1 := (((hZ j (-t)).sub (hZ j t)).div_const 2).sub (hasSum_ite_eq ((0, 0) : ℕ × ℕ) (fr j * (Real.sin (Θ j) * Real.sin (fr j * t))))
      refine h1.congr_fun fun p => ?_
      rw [ex, ex, mul_neg, Real.cos_neg, Real.sin_neg]
      show _ * ThirdSyn.trg false (mm j p) t = _
      unfold ThirdSyn.trg
      by_cases hp : p = (0, 0)
      · subst hp; simp only [if_true, c0, m0, one_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]; simp; ring
      · simp only [hp, if_false, Bool.false_eq_true]; ring

theorem kap_re (σ : ℝ) (j : ℕ) : (kap σ j).re = fr j := by
  unfold kap; rw [add_re, ofReal_re, re_ofReal_mul]; simp

theorem kap_im (σ : ℝ) (j : ℕ) : (kap σ j).im = σ / (2 * fr j) := by
  unfold kap; rw [add_im, ofReal_im, im_ofReal_mul]; simp

theorem far_kap (σ : ℝ) (j : ℕ) : Far (kap σ j) ∧ Far (-kap σ j) := by
  constructor
  · intro d
    refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm _))
    rw [add_re, kap_re, natCast_re]
    linarith [fr_ge j, d.cast_nonneg (α := ℝ)]
  · intro d
    refine le_trans ?_ (abs_re_le_norm _)
    rw [add_re, neg_re, kap_re, natCast_re]
    unfold fr
    rcases le_or_gt d j with h | h
    · rw [abs_of_nonpos] <;> · have : (d : ℝ) ≤ j := by exact_mod_cast h
                               linarith
    · have : (j : ℝ) + 1 ≤ d := by exact_mod_cast h
      rw [abs_of_nonneg] <;> linarith

variable {v : ℕ → ℝ} {K : ℝ}

/-- The product of the coefficients. -/
noncomputable def cc (v : ℕ → ℝ) (κ : ℂ) (p : ℕ × ℕ) : ℂ := sc v κ p.2 * conj (sc v (-κ) p.1)

theorem cc_zero (v : ℕ → ℝ) (κ : ℂ) : cc v κ (0, 0) = 1 := by simp [cc, sc_zero]

theorem cc_bound (hv : Sized v K) (σ : ℝ) (j : ℕ) {p : ℕ × ℕ} (hp : p ≠ (0, 0)) : |mm j p| * ‖cc v (kap σ j) p‖ ≤ 1 / 4 * K ^ (p.1 + p.2) := by
  obtain ⟨k, n⟩ := p
  obtain ⟨f1, f2⟩ := far_kap σ j
  have hK : 0 < K := by linarith [hv.1]
  set a := ‖sc v (kap σ j) n‖ with ha
  set b := ‖sc v (-kap σ j) k‖ with hb
  have hcc : ‖cc v (kap σ j) (k, n)‖ = a * b := by simp [cc, ha, hb]
  rw [hcc]
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  obtain ⟨a1, a2⟩ := sc_bound hv f1 n
  obtain ⟨b1, b2⟩ := sc_bound hv f2 k
  have q1 : fr j + n ≤ ‖((n : ℂ) + kap σ j)‖ := by
    refine le_trans (le_of_eq ?_) (re_le_norm _)
    rw [add_re, kap_re, natCast_re]; ring
  have q2 : |fr j - k| ≤ ‖((k : ℂ) + -kap σ j)‖ := by
    refine le_trans (le_of_eq ?_) (abs_re_le_norm _)
    rw [add_re, neg_re, kap_re, natCast_re, abs_sub_comm]; rfl
  have hm : mm j (k, n) = (fr j - k) + n := by unfold mm; push_cast; ring
  have hr := fr_ge j
  have hn0 := n.cast_nonneg (α := ℝ)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h => hp (by rw [h])
    obtain ⟨a3, a4⟩ := a2 hn
    rw [norm_mul] at a3
    have hb1 : b = 1 := by rw [hb, sc_zero, norm_one]
    rw [hm, hb1, abs_of_nonneg (by simp; linarith), zero_add, mul_one]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ha0) a3
    simpa using q1
  · obtain ⟨b3, b4⟩ := b2 hk
    rw [norm_mul] at b3
    have c1 : |fr j - k| * b ≤ 1 / 4 * K ^ k := (mul_le_mul_of_nonneg_right q2 hb0).trans b3
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have ha1 : a = 1 := by rw [ha, sc_zero, norm_one]
      rw [hm, ha1, one_mul]; simpa using c1
    · obtain ⟨a3, a4⟩ := a2 hn
      rw [norm_mul] at a3
      have c2 : n * a ≤ 1 / 4 * K ^ n := (mul_le_mul_of_nonneg_right (by linarith) ha0).trans a3
      have h1 : |mm j (k, n)| ≤ |fr j - k| + n := by rw [hm]; exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hn0])
      calc |mm j (k, n)| * (a * b) ≤ (|fr j - k| + n) * (a * b) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = |fr j - k| * b * a + n * a * b := by ring
        _ ≤ 1 / 4 * K ^ k * (1 / 2 * K ^ n) + 1 / 4 * K ^ n * (1 / 2 * K ^ k) :=
            add_le_add (mul_le_mul c1 a4 ha0 (by positivity)) (mul_le_mul c2 b4 hb0 (by positivity))
        _ = _ := by rw [pow_add]; ring

theorem wave (r p s τ : ℝ) : exp ((r + p * I) / 2 * (s + τ * I)) * conj (exp (-(r + p * I) / 2 * (s + τ * I))) = exp ((p * s + r * τ : ℝ) * I) := by
  rw [← exp_conj, ← exp_add]
  congr 1
  simp only [map_mul, map_div₀, map_neg, map_add, conj_ofReal, conj_I, map_ofNat]
  push_cast
  ring

theorem term_eq {r p s τ m : ℝ} {k n : ℕ} (hm : m = r + n - k) (a b : ℂ) :
    ((m * Real.exp s ^ (k + n) : ℝ) : ℂ) * (a * b * exp ((p * s + m * τ : ℝ) * I)) =
      exp ((p * s + r * τ : ℝ) * I) * (b * ((Real.exp s : ℂ) * exp (-(τ * I))) ^ k * (((r + p * I) / 2 + n) * a * ((Real.exp s : ℂ) * exp (τ * I)) ^ n) -
        (-(r - p * I) / 2 + k) * b * ((Real.exp s : ℂ) * exp (-(τ * I))) ^ k * (a * ((Real.exp s : ℂ) * exp (τ * I)) ^ n)) := by
  have e1 : exp ((p * s + m * τ : ℝ) * I) = exp ((p * s + r * τ : ℝ) * I) * (exp (τ * I) ^ n * exp (-(τ * I)) ^ k) := by
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
    congr 1
    rw [hm]; push_cast; ring
  rw [e1, hm, mul_pow, mul_pow]
  push_cast
  generalize exp ((p * s + r * τ) * I) = x
  generalize exp (τ * I) ^ n = y
  generalize exp (-(τ * I)) ^ k = y'
  rw [pow_add]
  ring

theorem prod_sum {a1 a2 b1 b2 : ℕ → ℂ} {A1 A2 B1 B2 : ℂ} (h1 : HasSum a1 A1) (h2 : HasSum a2 A2) (h3 : HasSum b1 B1) (h4 : HasSum b2 B2) (x : ℂ) :
    HasSum (fun p : ℕ × ℕ => x * (b2 p.1 * a1 p.2 - b1 p.1 * a2 p.2)) (x * (B2 * A1 - B1 * A2)) := by
  have d1 := h4.mul h1 (summable_mul_of_summable_norm h4.summable.norm h1.summable.norm)
  have d2 := h3.mul h2 (summable_mul_of_summable_norm h3.summable.norm h2.summable.norm)
  exact (d1.sub d2).mul_left x

theorem conj_sum {a : ℕ → ℂ} {A : ℂ} (h : HasSum a A) : HasSum (fun n => conj (a n)) (conj A) := hasSum_conj'.2 h

theorem alg (x y a b a' b' : ℂ) : x * a * (y * b) - x * a' * (y * b') = x * y * (b * a - b' * a') := by ring

theorem combine (v : ℕ → ℝ) (r p s τ : ℝ) :
    sol' v (r + p * I) (s + τ * I) * conj (sol v (-(r + p * I)) (s + τ * I)) - sol v (r + p * I) (s + τ * I) * conj (sol' v (-(r + p * I)) (s + τ * I)) =
      exp ((p * s + r * τ : ℝ) * I) * (conj (psum (sc v (-(r + p * I))) (exp (s + τ * I))) *
        ((r + p * I) / 2 * psum (sc v (r + p * I)) (exp (s + τ * I)) + exp (s + τ * I) * psum (dco (sc v (r + p * I))) (exp (s + τ * I))) -
        conj (-(r + p * I) / 2 * psum (sc v (-(r + p * I))) (exp (s + τ * I)) + exp (s + τ * I) * psum (dco (sc v (-(r + p * I)))) (exp (s + τ * I))) *
          psum (sc v (r + p * I)) (exp (s + τ * I))) := by
  rw [← wave]
  unfold sol sol'
  rw [map_mul, map_mul]
  exact alg _ _ _ _ _ _

theorem conj_term (r p s τ : ℝ) (b : ℂ) (k : ℕ) :
    conj (b * exp (s + τ * I) ^ k) = conj b * ((Real.exp s : ℂ) * exp (-(τ * I))) ^ k ∧
    conj ((-(r + p * I) / 2 + k) * b * exp (s + τ * I) ^ k) = (-(r - p * I) / 2 + k) * conj b * ((Real.exp s : ℂ) * exp (-(τ * I))) ^ k := by
  have hu : exp (s + τ * I) = (Real.exp s : ℂ) * exp (τ * I) := by rw [exp_add, ofReal_exp]
  have hu' : conj (exp (s + τ * I)) = (Real.exp s : ℂ) * exp (-(τ * I)) := by
    rw [hu, map_mul, conj_ofReal, ← exp_conj, map_mul, conj_I, conj_ofReal, mul_neg]
  have hc : conj (-(r + p * I) / 2 + k : ℂ) = -(r - p * I) / 2 + k := by
    simp only [map_div₀, map_neg, map_add, map_mul, conj_ofReal, conj_I, map_ofNat, conj_natCast]; ring
  constructor
  · rw [map_mul, map_pow, hu']
  · rw [map_mul, map_mul, map_pow, hu', hc]

/-- The double series of the two solutions. -/
theorem double (hv : Sized v K) (σ : ℝ) (j : ℕ) {s τ : ℝ} (hw : (s + τ * I : ℂ) ∈ Low K) :
    HasSum (fun p : ℕ × ℕ => ((mm j p * Real.exp s ^ (p.1 + p.2) : ℝ) : ℂ) * (cc v (kap σ j) p * exp ((σ / (2 * fr j) * s + mm j p * τ : ℝ) * I)))
      (sol' v (kap σ j) (s + τ * I) * conj (sol v (-kap σ j) (s + τ * I)) - sol v (kap σ j) (s + τ * I) * conj (sol' v (-kap σ j) (s + τ * I))) := by
  obtain ⟨f1, f2⟩ := far_kap σ j
  have a1 := sol'_series hv f1 hw
  have a2 := (conv_sc hv f1).hasSum hw
  have b1 := conj_sum (sol'_series hv f2 hw)
  have b2 := conj_sum ((conv_sc hv f2).hasSum hw)
  have d3 := prod_sum a1 a2 b1 b2 (exp ((σ / (2 * fr j) * s + fr j * τ : ℝ) * I))
  have hu : exp (s + τ * I) = (Real.exp s : ℂ) * exp (τ * I) := by rw [exp_add, ofReal_exp]
  have hcomb := combine v (fr j) (σ / (2 * fr j)) s τ
  have hκ : (fr j + (σ / (2 * fr j) : ℝ) * I : ℂ) = kap σ j := rfl
  rw [hκ] at hcomb
  rw [hcomb]
  refine d3.congr_fun fun q => ?_
  have hm : mm j q = fr j + q.2 - q.1 := by unfold mm; push_cast; ring
  have h1 := term_eq (p := σ / (2 * fr j)) (s := s) (τ := τ) hm (sc v (kap σ j) q.2) (conj (sc v (-kap σ j) q.1))
  have h2 := conj_term (fr j) (σ / (2 * fr j)) s τ (sc v (-kap σ j) q.1) q.1
  rw [hκ] at h1 h2
  rw [← hu] at h1
  rw [h2.1, h2.2]
  exact h1

end LevelCrossing.ThirdTrace

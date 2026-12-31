/-
Theorem 9.1 with bounded errors, and the consequences used for the frozen statements.
-/
import SharpSlope.TailNecessary
import SharpSlope.Extension

namespace SharpSlope

open Finset ThreeSpin

/-- The leading sum. -/
noncomputable def hQ (Q : ℝ) (i : ℕ) : ℝ := if (i : ℝ) + 1 ≤ Q then 1 / ((i : ℝ) + 1) else 0

theorem hQ_nonneg (Q : ℝ) (i : ℕ) : 0 ≤ hQ Q i := by unfold hQ; split_ifs <;> positivity

theorem sum_hQ {a r K₀ : ℕ} (ha : 1 ≤ a) (h : (a : ℝ) - 2 * r ≤ K₀) :
    |∑ i ∈ range (r + 1), hQ √a i - Real.log a / 2| ≤ 1 + Real.log (2 + 2 * K₀) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have Q1 : 1 ≤ √(a : ℝ) := Real.one_le_sqrt.2 ha'
  have Q0 : 0 < √(a : ℝ) := by linarith
  have K0 : (0 : ℝ) ≤ K₀ := by positivity
  have r0 : (0 : ℝ) ≤ r := by positivity
  have h1 := sum_cut (L := 1 / √(a : ℝ)) (A := 2 + 2 * K₀) (r := r) (by positivity) (by linarith) ?_ ?_
  · rw [one_div_one_div, Real.log_sqrt (by positivity)] at h1
    convert h1 using 4 with i _
    unfold hQ
    congr 1
    rw [mul_one_div, div_le_one Q0]
  · rw [mul_one_div, ← mul_div_assoc, le_div_iff₀ Q0, one_mul]
    have : √(a : ℝ) ≤ a := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have : 0 ≤ (r : ℝ) * K₀ := by positivity
    linarith
  · have : 1 / √(a : ℝ) ≤ 1 := by rw [div_le_one Q0]; exact Q1
    linarith

/-- `1/N ≲ 1/√a` for bounded `B - A` and `r - A`. -/
theorem lam_small {a e m r K₀ : ℕ} (ha : 1 ≤ a) (he : 1 ≤ e) (h1 : 2 * (r : ℝ) - a ≤ K₀)
    (h2 : (a : ℝ) - 2 * r ≤ K₀) :
    lam (a + 2 * e) m a r ≤ (2 * (2 * e + 2 * m) + K₀ + 1) / √a := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hm' : (0 : ℝ) ≤ m := by positivity
  have K0 : (0 : ℝ) ≤ K₀ := by positivity
  have Q1 : 1 ≤ √(a : ℝ) := Real.one_le_sqrt.2 ha'
  have Q0 : 0 < √(a : ℝ) := by linarith
  have Q2 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ a)
  set s : ℝ := 2 * e + 2 * m with hs
  have s1 : 1 ≤ s := by rw [hs]; linarith
  have η : √((((a + 2 * e : ℕ) : ℝ) + 2 * m) ^ 2 - (a + 1) ^ 2) ≤ 2 * s * √(a : ℝ) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Q2]
    have e1 : ((a + 2 * e : ℕ) : ℝ) + 2 * m = a + s := by rw [hs]; push_cast; ring
    rw [e1]
    have t1 : (a : ℝ) * s * 1 ≤ a * s * s := mul_le_mul_of_nonneg_left s1 (by positivity)
    have t2 : 1 * s ^ 2 ≤ a * s ^ 2 := mul_le_mul_of_nonneg_right ha' (by positivity)
    nlinarith
  have y : |2 * (r : ℝ) - (a + 1)| ≤ (K₀ + 1) * √(a : ℝ) := by
    have : ((K₀ : ℝ) + 1) * 1 ≤ (K₀ + 1) * √(a : ℝ) := mul_le_mul_of_nonneg_left Q1 (by positivity)
    rw [abs_le]; constructor <;> linarith
  unfold lam
  rw [div_le_div_iff₀ (by positivity) Q0]
  have hb : √(a : ℝ) ^ 2 ≤ ((a + 2 * e : ℕ) : ℝ) := by rw [Q2]; push_cast; linarith
  calc _ ≤ (2 * s * √(a : ℝ) + (K₀ + 1) * √(a : ℝ)) * √(a : ℝ) := by gcongr
    _ = (2 * s + K₀ + 1) * √(a : ℝ) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-! ### One term of the two sums -/

/-- The bounds inside the window. -/
theorem term_head {b TM T w σ m x n Q E W V : ℝ} (hb : 0 < b) (hTM : 0 < TM) (n1 : 1 ≤ n) (hQ0 : 0 < Q)
    (hx : x = n / Q) (x1 : x ≤ 1) (hE : 0 ≤ E) (hV : 0 ≤ V) (hσ : 0 ≤ σ) (hm : 0 ≤ m)
    (t1 : (1 - E * x) * TM ≤ T) (t2 : T ≤ (1 + E * x) * TM) (hw : |w| ≤ W) (hw1 : |w - 1| ≤ V * x)
    (p1 : b * TM ≤ σ * (m / n)) (p2 : σ * (m / n - m ^ 2 * (m + 1) / n ^ 2) ≤ b * TM) :
    σ * (m * (1 / n)) - σ * ((m ^ 2 * (m + 1) + (W * E + V) * m) * (1 / n ^ 2 + 1 / Q)) ≤
      b * w * T ∧ T ^ 2 ≤ (1 + (2 * E + E ^ 2) * x) * TM ^ 2 := by
  have n0 : 0 < n := by linarith
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have W0 : 0 ≤ W := (abs_nonneg _).trans hw
  constructor
  · have d1 : |T - TM| ≤ E * x * TM := abs_le.2 ⟨by linarith, by linarith⟩
    have d2 : |b * w * T - b * TM| ≤ (W * E + V) * x * (b * TM) := by
      rw [show b * w * T - b * TM = b * (w * (T - TM)) + b * TM * (w - 1) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul (b * TM), abs_of_pos hb, abs_of_pos (mul_pos hb hTM)]
      have e1 : |w| * |T - TM| ≤ W * (E * x * TM) := mul_le_mul hw d1 (abs_nonneg _) W0
      have e2 := mul_le_mul_of_nonneg_left e1 hb.le
      have e3 := mul_le_mul_of_nonneg_left hw1 (mul_pos hb hTM).le
      linarith
    have d3 : (W * E + V) * x * (b * TM) ≤ σ * ((W * E + V) * m * (1 / Q)) := by
      calc _ ≤ (W * E + V) * x * (σ * (m / n)) := mul_le_mul_of_nonneg_left p1 (by positivity)
        _ = _ := by rw [hx]; field_simp
    have d4 := (abs_le.1 d2).1
    have r1 : 0 ≤ σ * (m ^ 2 * (m + 1) * (1 / Q)) := by positivity
    have r2 : 0 ≤ σ * ((W * E + V) * m * (1 / n ^ 2)) := by positivity
    have e4 : σ * (m / n - m ^ 2 * (m + 1) / n ^ 2) =
      σ * (m * (1 / n)) - σ * (m ^ 2 * (m + 1) * (1 / n ^ 2)) := by ring
    rw [e4] at p2
    linarith
  · have T0 : -((1 + E * x) * TM) ≤ T := by
      have : 0 ≤ E * x * TM := by positivity
      linarith
    have h1 := sq_le_sq' T0 t2
    refine h1.trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have : x ^ 2 ≤ x := by nlinarith
    have := mul_le_mul_of_nonneg_left this (sq_nonneg E)
    nlinarith

/-- The bound outside the window for the first sum. -/
theorem term_tail {b w T σ B Q W k n m' A₀ A₁ : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ k / (n * √n)) (hw : |w| ≤ W)
    (hW : 0 ≤ W) (hσ : 0 ≤ σ) (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hk : 0 ≤ k / (n * √n))
    (hT : T ^ 2 ≤ σ ^ 2 * (B * Q)) (hA0 : 0 ≤ σ * (A₀ * (√Q / (n * √n))))
    (hA : A₁ = A₀ + k * W * √B) :
    σ * (m' * 0) - σ * (A₁ * (√Q / (n * √n))) ≤ b * w * T := by
  have h1 : |T| ≤ σ * (√B * √Q) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rwa [mul_pow, mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hQ]
  have h2 : |b * w * T| ≤ k / (n * √n) * W * (σ * (√B * √Q)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hb0]
    exact mul_le_mul (mul_le_mul hb hw (abs_nonneg _) hk) h1 (abs_nonneg _) (mul_nonneg hk hW)
  have h3 := (abs_le.1 h2).1
  have h4 : k / (n * √n) * W * (σ * (√B * √Q)) = σ * (k * W * √B * (√Q / (n * √n))) := by ring
  rw [h4] at h3
  rw [hA]; linarith

/-- The bound outside the window for the second sum. -/
theorem term_tail' {T σ B Q n o A₀ A₂ : ℝ} (hT : T ^ 2 ≤ σ ^ 2 * (B * Q)) (hn : Q ≤ n) (hQ : 0 < Q)
    (hn0 : 0 < n) (hB : 0 ≤ B) (hA0 : 0 ≤ A₀) (ho : 0 < o) (hon : n * n ≤ o) (hA : A₂ = A₀ + B + 1) :
    T ^ 2 / o ≤ σ ^ 2 * (2 * 0) + σ ^ 2 * (A₂ * (√Q / (n * √n))) := by
  have uv := Real.sqrt_le_sqrt hn
  have h3 : Q / o ≤ √Q / (n * √n) := by
    refine (div_le_div_of_nonneg_left hQ.le (by positivity) hon).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 := Real.mul_self_sqrt hQ.le
    have e2 := Real.mul_self_sqrt hn0.le
    have : √Q * √n ≤ n := by
      calc _ ≤ √n * √n := mul_le_mul_of_nonneg_right uv (Real.sqrt_nonneg _)
        _ = _ := e2
    calc Q * (n * √n) = √Q * n * (√Q * √n) := by linear_combination (-(n * √n)) * e1
      _ ≤ √Q * n * n := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  calc _ ≤ σ ^ 2 * (B * Q) / o := div_le_div_of_nonneg_right hT ho.le
    _ = σ ^ 2 * B * (Q / o) := by ring
    _ ≤ σ ^ 2 * B * (√Q / (n * √n)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ _ := by
      have r1 : 0 ≤ σ ^ 2 * ((A₀ + 1) * (√Q / (n * √n))) := by positivity
      rw [hA]; linarith

theorem exp_le_lin {y c : ℝ} (hy : 0 ≤ y) (hyc : y ≤ c) : Real.exp y ≤ 1 + y * Real.exp c := by
  have h1 := Real.add_one_le_exp (-y)
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
  have h4 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hyc) hy
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 9.1, the lower bound with a bounded error.** -/
theorem necessary_log {m e K₀ : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) : ∃ (B₀ : ℕ) (R : ℝ), 1 ≤ B₀ ∧ 0 ≤ R ∧
    ∀ a r : ℕ, B₀ ≤ a → r ≤ a → |2 * (r : ℤ) - a| ≤ K₀ → a % 2 = (a + 2 * e) % 2 →
      ∀ x : ℕ → ℝ, Represents (a + 2 * e) m a r x →
        (m : ℝ) ^ 2 / 4 * Real.log a - R ≤ shellCost m r x := by
  obtain ⟨cc, W, M, hcc, hW, hM, hT⟩ := transfer_model hm
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨c0, c0'⟩ := cW_pos K e K₀
  have d0 := dW_ge K K₀
  have s0 := sM_pos K
  -- constants
  set σ := √(sM K) with hσ
  have σ0 : 0 < σ := Real.sqrt_pos.2 s0
  have σ2 : σ ^ 2 = sM K := Real.sq_sqrt s0.le
  set c := cW' K e K₀ with hc
  set E := c * Real.exp c with hE
  have E0 : 0 ≤ E := by positivity
  have cE : c ≤ E := le_mul_of_one_le_right c0'.le (Real.one_le_exp c0'.le)
  set V := M * (2 * (2 * e + 2 * (K + 1 : ℕ)) + K₀ + 1) with hV
  have V0 : 0 ≤ V := by positivity
  set J : ℝ := 2 + 2 * e + (K + 1 : ℕ) with hJ
  have J1 : 1 ≤ J := by rw [hJ]; have : (0 : ℝ) ≤ e := by positivity
                        have : (0 : ℝ) ≤ (K + 1 : ℕ) := by positivity
                        linarith
  set B := Real.exp (dW K K₀ * c) ^ 2 * (2 * dW K K₀ * J) with hB
  have B0 : 0 ≤ B := by positivity
  set mm : ℝ := (K : ℝ) + 1 with hmm
  have mm0 : 0 ≤ mm := by positivity
  set A₁ := (mm ^ 2 * (mm + 1) + (W * E + V) * mm) + (K + 2) ^ 2 * W * √B with hA₁
  set A₂ := 2 * (2 * E + E ^ 2) + B + 1 with hA₂
  have A10 : 0 ≤ A₁ := by positivity
  have A20 : 0 < A₂ := by positivity
  have hlog : 0 ≤ Real.log (2 + 2 * K₀) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg K₀ : (0 : ℝ) ≤ K₀)])
  refine ⟨⌈(3 * cW K e K₀) ^ 2⌉₊ + 1, mm ^ 2 / 2 * (1 + Real.log (2 + 2 * K₀)) +
    (mm * (6 * A₁) + mm ^ 2 * (6 * A₂) / 4), by omega, by positivity,
    fun a r ha hr hrK hpar x hx => ?_⟩
  have ha1 : 1 ≤ a := by omega
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hrK' : |2 * (r : ℝ) - a| ≤ K₀ := by exact_mod_cast hrK
  obtain ⟨hr2, hr1⟩ := abs_le.1 hrK'
  have P : Par (K + 1) e K₀ a r ((a : ℝ) + 1 + 2 * e + (K + 1 : ℕ)) :=
    ⟨hm, he, hr, rfl, by linarith, by linarith⟩
  set L : ℝ := (a : ℝ) + 1 + 2 * e + (K + 1 : ℕ) with hL'
  obtain ⟨L4, L0⟩ := P.Lpos
  set Q := √(a : ℝ) with hQd
  set q := √L with hq
  have Q1 : 1 ≤ Q := Real.one_le_sqrt.2 ha1'
  have Q0 : 0 < Q := by linarith
  have Q2 : Q ^ 2 = a := Real.sq_sqrt (by linarith)
  have q2 : q ^ 2 = L := Real.sq_sqrt L0.le
  have qQ : Q ≤ q := Real.sqrt_le_sqrt (by linarith)
  have q0 : 0 < q := by linarith
  have q1 : 3 * cW K e K₀ ≤ q := by
    refine le_trans (Real.le_sqrt_of_sq_le ?_) qQ
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega : ⌈(3 * cW K e K₀) ^ 2⌉₊ ≤ a)
  have qJ : q ≤ J * Q := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, q2, Q2]
    have h1 : L ≤ J * a := by
      rw [hJ, hL']
      have : (2 * (e : ℝ) + (K + 1 : ℕ)) * 1 ≤ (2 * e + (K + 1 : ℕ)) * a :=
        mul_le_mul_of_nonneg_left ha1' (by positivity)
      linarith
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith
  obtain ⟨w, w1, w2, w3⟩ := hT a (a + 2 * e) r (by omega) hr
  have hlam := lam_small (m := K + 1) (r := r) (K₀ := K₀) ha1 he hr1 (by linarith)
  obtain ⟨l0, -, -⟩ := lam_bounds (a := a) (b := a + 2 * e) (m := K + 1) (r := r) (by omega) hr (by omega)
  set T : ℕ → ℝ := Tf K a r L with hTd
  have T0 : ∀ i ≤ r, 0 ≤ T i := fun i hi => P.TT_nonneg K hi
  have Tup : ∀ i ≤ r, T i ^ 2 ≤ σ ^ 2 * (B * Q) := fun i hi => by
    refine (Tf_le P q2 q1 hi).trans ?_
    rw [σ2, hB]
    calc _ ≤ Real.exp (dW K K₀ * c) ^ 2 * (sM K * (2 * dW K K₀ * (J * Q))) := by gcongr
      _ = _ := by ring
  have wW : ∀ i ≤ r, |w i| ≤ W := fun i hi => (w2 i hi).trans (mul_le_of_le_one_right hW (by
    rw [Real.exp_le_one_iff, neg_nonpos]; positivity))
  -- head
  have head : ∀ i ≤ r, (i : ℝ) + 1 ≤ Q →
      σ * (mm * (1 / ((i : ℝ) + 1))) - σ * ((mm ^ 2 * (mm + 1) + (W * E + V) * mm) *
        (1 / ((i : ℝ) + 1) ^ 2 + 1 / Q)) ≤ bM K i * w i * T i ∧
      T i ^ 2 ≤ (1 + (2 * E + E ^ 2) * (((i : ℝ) + 1) / Q)) * TM K i ^ 2 := by
    intro i hi hiQ
    have i0 : (0 : ℝ) ≤ i := by positivity
    have x1 : ((i : ℝ) + 1) / Q ≤ 1 := (div_le_one Q0).2 hiQ
    have hw : (i : ℝ) + 1 + (K + 1 : ℕ) + K₀ ≤ dW K K₀ * q := by
      have : (((K + 1 : ℕ) : ℝ) + K₀) * 1 ≤ ((K + 1 : ℕ) + K₀) * q :=
        mul_le_mul_of_nonneg_left (Q1.trans qQ) (by positivity)
      have : 0 ≤ (5 * ((K + 1 : ℕ) : ℝ) + 2 * K₀ + 11) * q := by positivity
      unfold dW; linarith
    obtain ⟨t1, t2⟩ := Tf_window P q2 q1 hi hw
    have y0 : 0 ≤ (i : ℝ) * (c / q) := by positivity
    have y1 : (i : ℝ) * (c / q) ≤ c * (((i : ℝ) + 1) / Q) := by
      calc (i : ℝ) * (c / q) ≤ (i + 1) * (c / Q) :=
            mul_le_mul (by linarith) (div_le_div_of_nonneg_left c0'.le Q0 qQ) (by positivity)
              (by positivity)
        _ = _ := by ring
    have x0 : 0 ≤ ((i : ℝ) + 1) / Q := by positivity
    have y2 : (i : ℝ) * (c / q) ≤ c := y1.trans (mul_le_of_le_one_right c0'.le x1)
    have TMp := TM_pos K i
    obtain ⟨p1, p2⟩ := bT_bounds K i
    refine term_head (bM_pos K i) TMp (by linarith) Q0 rfl x1 E0 V0 σ0.le mm0 ?_ ?_ (wW i hi) ?_ p1 ?_
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ TMp.le) t1
      have := mul_le_mul_of_nonneg_right cE x0
      linarith
    · refine t2.trans (mul_le_mul_of_nonneg_right ((exp_le_lin y0 y2).trans ?_) TMp.le)
      have := mul_le_mul_of_nonneg_right y1 (Real.exp_pos c).le
      rw [hE]; linarith
    · refine (w3 i hi).trans ?_
      calc _ ≤ M * (((i : ℝ) + 1) * ((2 * (2 * e + 2 * (K + 1 : ℕ)) + K₀ + 1) / Q)) := by gcongr
        _ = _ := by rw [hV]; ring
    · refine le_trans (le_of_eq ?_) p2
      rw [hmm]; ring
  -- the two sums
  have s1 : ∀ i ∈ range (r + 1), σ * (mm * hQ Q i) - σ * (A₁ * ep Q i) ≤
      transfer (a + 2 * e) (K + 1) a r (K + 1) i * T i := by
    intro i hi
    have hi' : i ≤ r := by rw [mem_range] at hi; omega
    have i0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have e1 : transfer (a + 2 * e) (K + 1) a r (K + 1) i = bM K i * w i := by
      rw [w1 i, Nat.add_sub_cancel]
    rw [e1]
    unfold hQ ep
    split_ifs with h
    · refine le_trans ?_ (head i hi' h).1
      have : 0 ≤ σ * ((K + 2) ^ 2 * W * √B * (1 / ((i : ℝ) + 1) ^ 2 + 1 / Q)) := by positivity
      rw [hA₁]; linarith
    · exact term_tail (bM_pos K i).le (bM_le K i) (wW i hi') hW σ0.le B0 (by linarith) (by positivity)
        (Tup i hi') (by positivity) hA₁
  have hω : ∀ i : ℕ, 0 < ((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1) := fun i => by positivity
  have s2 : ∀ i ∈ range (r + 1), T i ^ 2 / (((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1)) ≤
      σ ^ 2 * (2 * hQ Q i) + σ ^ 2 * (A₂ * ep Q i) := by
    intro i hi
    have hi' : i ≤ r := by rw [mem_range] at hi; omega
    have i0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have K0 : (0 : ℝ) ≤ K := by positivity
    unfold hQ ep
    split_ifs with h
    · have h1 := (head i hi' h).2
      have h2 := TM_le K i
      rw [← σ2] at h2
      have x0 : 0 ≤ (1 + (2 * E + E ^ 2) * (((i : ℝ) + 1) / Q)) := by positivity
      have h3 : (2 * (i : ℝ) + 2 * K + 3) / (((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1)) ≤
          2 / (i + 1) := by
        rw [div_le_div_iff₀ (hω i) i0]; push_cast
        nlinarith [mul_nonneg K0 i0.le, mul_nonneg K0 K0]
      calc _ ≤ (1 + (2 * E + E ^ 2) * (((i : ℝ) + 1) / Q)) * (σ ^ 2 * (2 * i + 2 * K + 3)) /
              (((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1)) :=
            div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 x0)) (hω i).le
        _ = (1 + (2 * E + E ^ 2) * (((i : ℝ) + 1) / Q)) * σ ^ 2 * ((2 * i + 2 * K + 3) /
              (((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1))) := by ring
        _ ≤ (1 + (2 * E + E ^ 2) * (((i : ℝ) + 1) / Q)) * σ ^ 2 * (2 / (i + 1)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = σ ^ 2 * (2 * (1 / (i + 1))) + σ ^ 2 * (2 * (2 * E + E ^ 2) * (1 / Q)) := by
            field_simp
        _ ≤ _ := by
            have r1 : 0 ≤ σ ^ 2 * ((B + 1) * (1 / Q)) := by positivity
            have r2 : 0 ≤ σ ^ 2 * (A₂ * (1 / ((i : ℝ) + 1) ^ 2)) := by positivity
            have r3 : σ ^ 2 * (A₂ * (1 / Q)) = σ ^ 2 * (2 * (2 * E + E ^ 2) * (1 / Q)) +
              σ ^ 2 * ((B + 1) * (1 / Q)) := by rw [hA₂]; ring
            linarith
    · refine term_tail' (Tup i hi') (not_le.1 h).le Q0 i0 B0 (by positivity) (hω i) ?_ hA₂
      push_cast; nlinarith
  have S1 := sum_le_sum s1
  have S2 := sum_le_sum s2
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at S1
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at S2
  have ept := sum_ep Q1 (r + 1)
  have hΛ := sum_hQ (r := r) (K₀ := K₀) ha1 (by linarith)
  have Λ0 : 0 ≤ ∑ i ∈ range (r + 1), hQ Q i := sum_nonneg fun i _ => hQ_nonneg Q i
  set Λ := ∑ i ∈ range (r + 1), hQ Q i
  have rep := represents_aux (m := K + 1) (r := r) (by omega : 1 ≤ a + 2 * e) (by omega) hpar hr
  have inv := P.invariant K hx rep
  have CS := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (r + 1))
    (r := fun i => x i * T i) (f := fun i => ((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1) * x i ^ 2)
    (g := fun i => T i ^ 2 / (((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1)))
    (fun i _ => by positivity) (fun i _ => by positivity) (fun i _ => le_of_eq (by
      have := (hω i).ne'
      field_simp))
  have fin := dual_scalar (m := mm) (Λ := Λ) (c₁ := 6 * A₁) (c₂ := 6 * A₂) (X := shellCost (K + 1) r x)
    (σ := σ) mm0 Λ0 (by positivity) (by positivity) σ0 (sum_nonneg fun i _ => by positivity)
    (S₁ := ∑ i ∈ range (r + 1), x i * T i) ?_ ?_ CS
  · have hm' : (((K + 1 : ℕ) : ℝ)) ^ 2 = mm ^ 2 := by rw [hmm]; push_cast; ring
    rw [hm']
    have h1 := mul_le_mul_of_nonneg_left (abs_le.1 hΛ).1 (by positivity : 0 ≤ mm ^ 2 / 2)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ept A10) σ0.le
    have h2 : ∑ i ∈ range (r + 1), x i * T i =
      ∑ i ∈ range (r + 1), transfer (a + 2 * e) (K + 1) a r (K + 1) i * T i := inv
    rw [h2]; linarith
  · have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ept A20.le) (sq_nonneg σ)
    linarith

/-- **Theorem 9.1, the upper bound with a bounded error.** -/
theorem transfer_log {m e : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) : ∃ R : ℝ, 0 ≤ R ∧ ∀ a r : ℕ, 1 ≤ a → r ≤ a →
    shellCost m r (transfer (a + 2 * e) m a r m) ≤ (m : ℝ) ^ 2 / 4 * Real.log a + R := by
  obtain ⟨K, hK, h⟩ := transfer_cost_log hm
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hl : 0 ≤ Real.log (1 + 2 * e) := Real.log_nonneg (by linarith)
  refine ⟨K + (m : ℝ) ^ 2 / 4 * Real.log (1 + 2 * e), by positivity, fun a r ha hr => ?_⟩
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h1 := (abs_le.1 (h a (a + 2 * e) r (by omega) hr)).2
  obtain ⟨l0, -, l2⟩ := lam_bounds (a := a) (b := a + 2 * e) (m := m) (r := r) (by omega) hr hm
  set l := lam (a + 2 * e) m a r
  have h2 : 2 * Real.log (1 / l) ≤ Real.log a + Real.log (1 + 2 * e) := by
    rw [← Real.log_mul (by linarith) (by linarith), one_div,
      show (2 : ℝ) * Real.log l⁻¹ = Real.log ((l⁻¹) ^ 2) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    rw [inv_pow, inv_le_comm₀ (by positivity) (by positivity)]
    refine le_trans ?_ l2
    rw [one_div]
    refine inv_anti₀ (by push_cast; positivity) ?_
    push_cast; nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (m : ℝ) ^ 2 / 4)
  linarith

/-- The midpoint of two representations. -/
theorem represents_mid {b m a r : ℕ} {x y : ℕ → ℝ} (hx : Represents b m a r x)
    (hy : Represents b m a r y) : Represents b m a r (fun i => (x i + y i) / 2) := by
  intro z hz
  have h1 := hx z hz
  have h2 := hy z hz
  have h3 : ∀ A X Y : ℝ, A = X → A = Y → A = (X + Y) / 2 := fun A X Y h h' => by linarith
  refine (h3 _ _ _ h1 h2).trans ?_
  rw [← sum_add_distrib, sum_div]
  exact sum_congr rfl fun i _ => by ring

theorem cost_parallel (m r : ℕ) (x y : ℕ → ℝ) : shellCost m r (fun i => x i - y i) =
    2 * shellCost m r x + 2 * shellCost m r y - 4 * shellCost m r (fun i => (x i + y i) / 2) := by
  unfold shellCost
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

end SharpSlope

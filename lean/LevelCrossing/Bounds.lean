/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 3: the coefficients of the four series grow at most like a geometric sequence, with the
ratio `6/5` for the series at `z = 0, -1` and `3` for the Taylor series, from an explicit index on.
-/
import LevelCrossing.Series

namespace LevelCrossing.Ser

open PhaseRule.Connection Complex

/-- A sequence that grows by the factor `q` from the index `N` on. -/
theorem grow {X : ℕ → ℝ} {q : ℝ} {N : ℕ} (h : ∀ n, N ≤ n → X (n + 1) ≤ q * X n) (hq : 0 ≤ q) (j : ℕ) : X (N + j) ≤ q ^ j * X N := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc _ ≤ q * X (N + j) := h _ (by omega)
      _ ≤ q * (q ^ j * X N) := mul_le_mul_of_nonneg_left ih hq
      _ = _ := by ring

theorem grow' {X : ℕ → ℝ} {q C : ℝ} {N : ℕ} (h0 : ∀ n, 0 ≤ X n) (hC : ∀ n, X (n + 1) ≤ C * X n) (h : ∀ n, N ≤ n → X (n + 1) ≤ q * X n) (hq : 1 ≤ q)
    (hqC : q ≤ C) (n : ℕ) : X n ≤ C ^ N * X 0 * q ^ n := by
  have hC0 : 0 ≤ C := by linarith
  have h1 : ∀ n, X n ≤ C ^ n * X 0 := fun n => by simpa using grow (N := 0) (fun n _ => hC n) hC0 n
  rcases le_total n N with hn | hn
  · calc _ ≤ C ^ n * X 0 := h1 n
      _ ≤ C ^ N * X 0 * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hq.trans hqC) hn) (h0 0)
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hq) (mul_nonneg (pow_nonneg hC0 _) (h0 0))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc _ ≤ q ^ j * X N := grow h (by linarith) j
      _ ≤ q ^ (N + j) * (C ^ N * X 0) :=
        mul_le_mul (pow_le_pow_right₀ hq (by omega)) (h1 N) (h0 N) (by positivity)
      _ = _ := by ring

theorem nrm3 {A B C x y z : ℂ} {α β γ X : ℝ} (hA : ‖A‖ ≤ α) (hB : ‖B‖ ≤ β) (hC : ‖C‖ ≤ γ) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X) (hz : ‖z‖ ≤ X) :
    ‖A * x + B * y + C * z‖ ≤ (α + β + γ) * X := by
  have h : ∀ {A x : ℂ} {α : ℝ}, ‖A‖ ≤ α → ‖x‖ ≤ X → ‖A * x‖ ≤ α * X := fun h h' => by
    rw [norm_mul]; exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)
  linarith [norm_add₃_le (a := A * x) (b := B * y) (c := C * z), h hA hx, h hB hy, h hC hz]

theorem norm_real_cast {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z = r) : ‖z‖ = r := by rw [h, Complex.norm_real, Real.norm_of_nonneg hr]

variable {e a D H : ℂ}

/-- One step of the series at `z = 0`. -/
theorem us_step (ha : ‖a‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hH : ‖H‖ ≤ 1) (n : ℕ) {X : ℝ} (hX : ‖us a D H n‖ ≤ X) :
    ‖uc a D H (n + 1)‖ ≤ (((n : ℝ) + 1) * (n + 1 / 2) + 3) / ((n + 1) * (n + 2)) * X := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨h1, h23⟩ := norm_prod_le_iff.1 hX
  obtain ⟨h2, h3⟩ := norm_prod_le_iff.1 h23
  have h4 : ‖((n : ℂ) + 1) * (n + 1 / 2)‖ = ((n : ℝ) + 1) * (n + 1 / 2) := norm_real_cast (by positivity) (by push_cast; ring)
  have h5 : ‖((n : ℂ) + 1) * (n + 2)‖ = ((n : ℝ) + 1) * (n + 2) := norm_real_cast (by positivity) (by push_cast; ring)
  have h6 := nrm3 ((norm_sub_le a (((n : ℂ) + 1) * (n + 1 / 2))).trans (add_le_add ha h4.le)) hD hH h1 h2 h3
  change ‖(_ : ℂ) / _‖ ≤ _
  rw [norm_div, h5, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h6.trans (le_of_eq (by ring))) (by positivity)

/-- One step of both series at `z = 0`. -/
theorem uv_step (ha : ‖a‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hH : ‖H‖ ≤ 1) (n : ℕ) :
    ‖(us a D H (n + 1), vs a D H (n + 1))‖ ≤ 8 * ‖(us a D H n, vs a D H n)‖ ∧
      (14 ≤ n → ‖(us a D H (n + 1), vs a D H (n + 1))‖ ≤ 6 / 5 * ‖(us a D H n, vs a D H n)‖) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set X := ‖(us a D H n, vs a D H n)‖ with hXdef
  have hX0 : 0 ≤ X := norm_nonneg _
  have hu : ‖us a D H n‖ ≤ X := norm_fst_le (us a D H n, vs a D H n)
  have hv : ‖vs a D H n‖ ≤ X := norm_snd_le (us a D H n, vs a D H n)
  obtain ⟨u1, h23⟩ := norm_prod_le_iff.1 hu
  obtain ⟨u2, u3⟩ := norm_prod_le_iff.1 h23
  obtain ⟨v1, h23'⟩ := norm_prod_le_iff.1 hv
  obtain ⟨v2, v3⟩ := norm_prod_le_iff.1 h23'
  have hp : (0 : ℝ) < (n + 1) * (n + 2) := by positivity
  have h1 := us_step ha hD hH n hu
  have key : ∀ r q : ℝ, r ≤ q → 1 ≤ q → (((n : ℝ) + 1) * (n + 1 / 2) + 3) ≤ r * ((n + 1) * (n + 2)) →
      (((n : ℝ) + 1) * (n + 1 / 2) + 3) + ((2 * n + 3) * r + (2 * n + 3 / 2)) ≤ q * ((n + 1) * (n + 2)) →
      ‖(us a D H (n + 1), vs a D H (n + 1))‖ ≤ q * X := by
    intro r q hrq hq hq1 hq2
    have hXq : X ≤ q * X := le_mul_of_one_le_left hX0 hq
    have hu' : ‖uc a D H (n + 1)‖ ≤ r * X := h1.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).2 hq1) hX0)
    have h4 : ‖((n : ℂ) + 1) * (n + 1 / 2)‖ = ((n : ℝ) + 1) * (n + 1 / 2) := norm_real_cast (by positivity) (by push_cast; ring)
    have h5 : ‖((n : ℂ) + 1) * (n + 2)‖ = ((n : ℝ) + 1) * (n + 2) := norm_real_cast (by positivity) (by push_cast; ring)
    have h6 := nrm3 ((norm_sub_le a (((n : ℂ) + 1) * (n + 1 / 2))).trans (add_le_add ha h4.le)) hD hH v1 v2 v3
    have h7 : ‖a * ((2 * n + 3) * uc a D H (n + 1) + (2 * n + 3 / 2) * uc a D H n)‖ ≤ ((2 * n + 3) * r + (2 * n + 3 / 2)) * X := by
      have e1 : ‖(2 * (n : ℂ) + 3)‖ = 2 * (n : ℝ) + 3 := norm_real_cast (by positivity) (by push_cast; ring)
      have e2 : ‖(2 * (n : ℂ) + 3 / 2)‖ = 2 * (n : ℝ) + 3 / 2 := norm_real_cast (by positivity) (by push_cast; ring)
      have e3 : ‖(2 * (n : ℂ) + 3) * uc a D H (n + 1)‖ ≤ (2 * n + 3) * (r * X) := by
        rw [norm_mul, e1]; exact mul_le_mul_of_nonneg_left hu' (by positivity)
      have e4 : ‖(2 * (n : ℂ) + 3 / 2) * uc a D H n‖ ≤ (2 * n + 3 / 2) * X := by
        rw [norm_mul, e2]; exact mul_le_mul_of_nonneg_left u1 (by positivity)
      rw [norm_mul]
      calc _ ≤ 1 * ‖(2 * (n : ℂ) + 3) * uc a D H (n + 1) + (2 * n + 3 / 2) * uc a D H n‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; linarith [norm_add_le ((2 * (n : ℂ) + 3) * uc a D H (n + 1)) ((2 * n + 3 / 2) * uc a D H n)]
    have hv' : ‖vc a D H (n + 1)‖ ≤ q * X := by
      change ‖(_ : ℂ) / _‖ ≤ _
      rw [norm_div, h5, div_le_iff₀ hp]
      calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add h6 h7)
        _ = ((((n : ℝ) + 1) * (n + 1 / 2) + 3) + ((2 * n + 3) * r + (2 * n + 3 / 2))) * X := by ring
        _ ≤ (q * ((n + 1) * (n + 2))) * X := mul_le_mul_of_nonneg_right hq2 hX0
        _ = _ := by ring
    exact norm_prod_le_iff.2 ⟨norm_prod_le_iff.2 ⟨hu'.trans (mul_le_mul_of_nonneg_right hrq hX0), norm_prod_le_iff.2 ⟨u1.trans hXq, u2.trans hXq⟩⟩,
      norm_prod_le_iff.2 ⟨hv', norm_prod_le_iff.2 ⟨v1.trans hXq, v2.trans hXq⟩⟩⟩
  refine ⟨key 2 8 (by norm_num) (by norm_num) (by nlinarith) (by nlinarith), fun h14 => ?_⟩
  have h14' : (14 : ℝ) ≤ n := by exact_mod_cast h14
  exact key (6 / 5) (6 / 5) le_rfl (by norm_num) (by nlinarith) (by nlinarith)

theorem uv_zero : ‖(us a D H 0, vs a D H 0)‖ ≤ 1 := by simp [us, vs, Prod.norm_def]

/-- One step of the series at `z = -1`. -/
theorem ws_step (he : e = 0 ∨ e = 1) (ha : ‖a‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hH : ‖H‖ ≤ 1) (n : ℕ) :
    ‖ws e a D H (n + 1)‖ ≤ 15 * ‖ws e a D H n‖ ∧ (14 ≤ n → ‖ws e a D H (n + 1)‖ ≤ 6 / 5 * ‖ws e a D H n‖) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set X := ‖ws e a D H n‖ with hXdef
  have hX0 : 0 ≤ X := norm_nonneg _
  obtain ⟨u1, h23⟩ := norm_prod_le_iff.1 hXdef.ge
  obtain ⟨u2, u3⟩ := norm_prod_le_iff.1 h23
  obtain ⟨ε, hε, hεe⟩ : ∃ ε : ℝ, 0 ≤ ε ∧ e = ε := by rcases he with rfl | rfl; exacts [⟨0, le_rfl, by simp⟩, ⟨1, zero_le_one, by simp⟩]
  have hp : (0 : ℝ) < (n + 1) * (n + 1 / 2 + ε) := by positivity
  have h5 : ‖((n : ℂ) + 1) * (n + 1 / 2 + e)‖ = ((n : ℝ) + 1) * (n + 1 / 2 + ε) := norm_real_cast hp.le (by rw [hεe]; push_cast; ring)
  have h6 : ‖((n : ℂ) + 1) * (n + 1 / 2 + e) - a + D - H‖ ≤ ((n : ℝ) + 1) * (n + 1 / 2 + ε) + 3 := by
    linarith [norm_sub_le (((n : ℂ) + 1) * (n + 1 / 2 + e) - a + D) H, norm_add_le (((n : ℂ) + 1) * (n + 1 / 2 + e) - a) D,
      norm_sub_le (((n : ℂ) + 1) * (n + 1 / 2 + e)) a]
  have h7 : ‖-(D - 2 * H)‖ ≤ 3 := by
    rw [norm_neg]
    have : ‖2 * H‖ = 2 * ‖H‖ := by rw [norm_mul]; simp
    linarith [norm_sub_le D (2 * H)]
  have h8 := nrm3 h6 h7 (show ‖-H‖ ≤ 1 by rwa [norm_neg]) u1 u2 u3
  have key : ∀ q : ℝ, 1 ≤ q → ((n : ℝ) + 1) * (n + 1 / 2 + ε) + 7 ≤ q * ((n + 1) * (n + 1 / 2 + ε)) → ‖ws e a D H (n + 1)‖ ≤ q * X := by
    intro q hq hq1
    have hXq : X ≤ q * X := le_mul_of_one_le_left hX0 hq
    refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨u1.trans hXq, u2.trans hXq⟩⟩
    have e1 : (ws e a D H (n + 1)).1 = (((n + 1) * (n + 1 / 2 + e) - a + D - H) * (ws e a D H n).1 + -(D - 2 * H) * (ws e a D H n).2.1 +
        -H * (ws e a D H n).2.2) / ((n + 1) * (n + 1 / 2 + e)) := by rw [ws]; ring
    rw [e1, norm_div, h5, div_le_iff₀ hp]
    calc _ ≤ _ := h8
      _ = (((n : ℝ) + 1) * (n + 1 / 2 + ε) + 7) * X := by ring
      _ ≤ (q * ((n + 1) * (n + 1 / 2 + ε))) * X := mul_le_mul_of_nonneg_right hq1 hX0
      _ = _ := by ring
  refine ⟨key 15 (by norm_num) (by nlinarith [mul_nonneg hn hε, mul_nonneg hn hn]), fun h14 => ?_⟩
  have h14' : (14 : ℝ) ≤ n := by exact_mod_cast h14
  exact key (6 / 5) (by norm_num) (by nlinarith [mul_nonneg hn hε])

theorem ws_zero : ‖ws e a D H 0‖ ≤ 1 := by simp [ws, Prod.norm_def]

/-- The bounds, uniform in the parameters. -/
theorem uv_bound (ha : ‖a‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hH : ‖H‖ ≤ 1) (n : ℕ) :
    ‖uc a D H n‖ ≤ 8 ^ 14 * (6 / 5) ^ n ∧ ‖vc a D H n‖ ≤ 8 ^ 14 * (6 / 5) ^ n := by
  have h := grow' (fun n => norm_nonneg (us a D H n, vs a D H n)) (fun n => (uv_step ha hD hH n).1) (fun n => (uv_step ha hD hH n).2)
    (by norm_num) (by norm_num) n
  have h1 : ‖(us a D H n, vs a D H n)‖ ≤ 8 ^ 14 * (6 / 5) ^ n := h.trans (by
    have := mul_le_mul_of_nonneg_left (uv_zero (a := a) (D := D) (H := H)) (show (0 : ℝ) ≤ 8 ^ 14 * (6 / 5) ^ n by positivity)
    linarith)
  obtain ⟨h2, h3⟩ := norm_prod_le_iff.1 h1
  exact ⟨(norm_prod_le_iff.1 h2).1, (norm_prod_le_iff.1 h3).1⟩

theorem wc_bound (he : e = 0 ∨ e = 1) (ha : ‖a‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hH : ‖H‖ ≤ 1) (n : ℕ) : ‖wc e a D H n‖ ≤ 15 ^ 14 * (6 / 5) ^ n := by
  have h := grow' (fun n => norm_nonneg (ws e a D H n)) (fun n => (ws_step he ha hD hH n).1) (fun n => (ws_step he ha hD hH n).2)
    (by norm_num) (by norm_num) n
  have h1 : ‖ws e a D H n‖ ≤ 15 ^ 14 * (6 / 5) ^ n := h.trans (by
    have := mul_le_mul_of_nonneg_left (ws_zero (e := e) (a := a) (D := D) (H := H)) (show (0 : ℝ) ≤ 15 ^ 14 * (6 / 5) ^ n by positivity)
    linarith)
  exact (norm_prod_le_iff.1 h1).1

/-- The weighted norm of a state of the Taylor series. -/
noncomputable def tn (p : ℂ × ℂ × ℂ × ℂ) : ℝ := ‖(p.1, 3 * p.2.1, 9 * p.2.2.1, 27 * p.2.2.2)‖

theorem tn_le {p : ℂ × ℂ × ℂ × ℂ} {X : ℝ} : tn p ≤ X ↔ ‖p.1‖ ≤ X ∧ 3 * ‖p.2.1‖ ≤ X ∧ 9 * ‖p.2.2.1‖ ≤ X ∧ 27 * ‖p.2.2.2‖ ≤ X := by
  simp only [tn, norm_prod_le_iff, norm_mul, Complex.norm_ofNat]

variable {t : ℝ} {q0 q1 q2 y0 y1 : ℂ}

/-- One step of the Taylor series. -/
theorem ts_step (h0 : 0 ≤ t) (h1 : t ≤ 1) {q : ℝ} (hq : 3 ≤ q) (n : ℕ)
    (h : (9 * ‖q0‖ + 3 * ‖q1‖ + ‖q2‖) / 27 ≤ (q - 7 / 3) * ((n + 1) * (n + 2))) :
    tn (ts t q0 q1 q2 y0 y1 (n + 1)) ≤ q * tn (ts t q0 q1 q2 y0 y1 n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  obtain ⟨x1, x2, x3, x4⟩ := tn_le.1 (le_refl (tn (ts t q0 q1 q2 y0 y1 n)))
  set X := tn (ts t q0 q1 q2 y0 y1 n) with hX
  have hX0 : 0 ≤ X := norm_nonneg _
  have hp : (0 : ℝ) < (n + 1) * (n + 2) := by positivity
  have h5 : ‖((n : ℂ) + 1) * (n + 2)‖ = ((n : ℝ) + 1) * (n + 2) := norm_real_cast (by positivity) (by push_cast; ring)
  refine tn_le.2 ⟨?_, ?_, ?_, ?_⟩
  · have e1 : ‖((n : ℂ) + 1) * ((1 + t) * n + 2 + t / 2)‖ ≤ 2 * (((n : ℝ) + 1) * (n + 2)) := by
      rw [norm_real_cast (r := ((n : ℝ) + 1) * ((1 + t) * n + 2 + t / 2)) (by positivity) (by push_cast; ring)]
      nlinarith [mul_nonneg hn (sub_nonneg.2 h1)]
    have e2 : ‖(t : ℂ) * n * (n + 3 / 2) + q0‖ ≤ ((n : ℝ) + 1) * (n + 2) + ‖q0‖ := by
      refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
      rw [norm_real_cast (r := t * n * (n + 3 / 2)) (by positivity) (by push_cast; ring)]
      nlinarith [mul_nonneg (mul_nonneg hn hn) (sub_nonneg.2 h1), mul_nonneg hn (sub_nonneg.2 h1)]
    have m : ∀ {A x : ℂ} {α β : ℝ}, ‖A‖ ≤ α → ‖x‖ ≤ β → ‖A * x‖ ≤ α * β := fun h h' => by
      rw [norm_mul]; exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)
    rw [ts]
    simp only
    rw [norm_div, norm_neg, h5, div_le_iff₀ hp]
    have m1 := m e1 x1
    have m2 := m e2 (show ‖(ts t q0 q1 q2 y0 y1 n).2.1‖ ≤ X / 3 by linarith)
    have m3 := m (le_refl ‖q1‖) (show ‖(ts t q0 q1 q2 y0 y1 n).2.2.1‖ ≤ X / 9 by linarith)
    have m4 := m (le_refl ‖q2‖) (show ‖(ts t q0 q1 q2 y0 y1 n).2.2.2‖ ≤ X / 27 by linarith)
    have := mul_le_mul_of_nonneg_right h hX0
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add m1 m2)) m3)) m4).trans ?_)
    linarith
  · exact mul_le_mul hq x1 (norm_nonneg _) (by linarith)
  · change 9 * ‖(ts t q0 q1 q2 y0 y1 n).2.1‖ ≤ _
    nlinarith [norm_nonneg (ts t q0 q1 q2 y0 y1 n).2.1]
  · change 27 * ‖(ts t q0 q1 q2 y0 y1 n).2.2.1‖ ≤ _
    nlinarith [norm_nonneg (ts t q0 q1 q2 y0 y1 n).2.2.1]

/-- The bound for the Taylor series, uniform in the parameters. -/
theorem tc_bound (Q : ℝ) : ∃ K : ℝ, ∀ (t : ℝ) (q0 q1 q2 y0 y1 : ℂ), 0 ≤ t → t ≤ 1 → ‖q0‖ ≤ Q → ‖q1‖ ≤ Q → ‖q2‖ ≤ Q → ‖y0‖ ≤ Q → ‖y1‖ ≤ Q →
    ∀ n, ‖tc t q0 q1 q2 y0 y1 n‖ ≤ K * 3 ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_ge Q
  refine ⟨(3 + |Q|) ^ N * (3 * |Q|), fun t q0 q1 q2 y0 y1 h0 h1 a0 a1 a2 b0 b1 n => ?_⟩
  have hQ : 0 ≤ Q := (norm_nonneg _).trans a0
  rw [abs_of_nonneg hQ]
  have hs : ∀ n : ℕ, (9 * ‖q0‖ + 3 * ‖q1‖ + ‖q2‖) / 27 ≤ (3 + Q - 7 / 3) * (((n : ℝ) + 1) * (n + 2)) := fun n => by
    have : (2 : ℝ) ≤ ((n : ℝ) + 1) * (n + 2) := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hs' : ∀ n : ℕ, N ≤ n → (9 * ‖q0‖ + 3 * ‖q1‖ + ‖q2‖) / 27 ≤ ((3 : ℝ) - 7 / 3) * (((n : ℝ) + 1) * (n + 2)) := fun n hn => by
    have : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    nlinarith
  have h := grow' (X := fun n => tn (ts t q0 q1 q2 y0 y1 n)) (fun n => norm_nonneg _) (fun n => ts_step h0 h1 (by linarith) n (hs n))
    (fun n hn => ts_step h0 h1 le_rfl n (hs' n hn)) (by norm_num) (by linarith) n
  have hz : tn (ts t q0 q1 q2 y0 y1 0) ≤ 3 * Q := tn_le.2 ⟨by change ‖y1‖ ≤ _; linarith, by change 3 * ‖y0‖ ≤ _; linarith, by simp [ts]; linarith,
    by simp [ts]; linarith⟩
  have h2 := (tn_le.1 (h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity)) (by positivity)))).2.1
  change 3 * ‖tc t q0 q1 q2 y0 y1 n‖ ≤ _ at h2
  linarith [norm_nonneg (tc t q0 q1 q2 y0 y1 n)]

/-! ### Convergence -/

theorem conv_uc {a D H : ℂ} (ha : ‖a‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hH : ‖H‖ ≤ 1) : Conv (uc a D H) (5 / 6) := by
  have := conv_of_geo (q := 6 / 5) (by norm_num) fun n => (uv_bound ha hD hH n).1
  norm_num at this; exact this
theorem conv_vc {a D H : ℂ} (ha : ‖a‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hH : ‖H‖ ≤ 1) : Conv (vc a D H) (5 / 6) := by
  have := conv_of_geo (q := 6 / 5) (by norm_num) fun n => (uv_bound ha hD hH n).2
  norm_num at this; exact this
theorem conv_wc {e a D H : ℂ} (he : e = 0 ∨ e = 1) (ha : ‖a‖ ≤ 1) (hD : ‖D‖ ≤ 1) (hH : ‖H‖ ≤ 1) : Conv (wc e a D H) (5 / 6) := by
  have := conv_of_geo (q := 6 / 5) (by norm_num) (wc_bound he ha hD hH)
  norm_num at this; exact this
theorem conv_tc {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (q0 q1 q2 y0 y1 : ℂ) : Conv (tc t q0 q1 q2 y0 y1) (1 / 3) := by
  obtain ⟨K, hK⟩ := tc_bound (‖q0‖ + ‖q1‖ + ‖q2‖ + ‖y0‖ + ‖y1‖)
  have := conv_of_geo (q := 3) (by norm_num) (hK t q0 q1 q2 y0 y1 h0 h1 (by linarith [norm_nonneg q1, norm_nonneg q2, norm_nonneg y0, norm_nonneg y1])
    (by linarith [norm_nonneg q0, norm_nonneg q2, norm_nonneg y0, norm_nonneg y1])
    (by linarith [norm_nonneg q0, norm_nonneg q1, norm_nonneg y0, norm_nonneg y1])
    (by linarith [norm_nonneg q0, norm_nonneg q1, norm_nonneg q2, norm_nonneg y1])
    (by linarith [norm_nonneg q0, norm_nonneg q1, norm_nonneg q2, norm_nonneg y0]))
  rwa [← one_div] at this

end LevelCrossing.Ser

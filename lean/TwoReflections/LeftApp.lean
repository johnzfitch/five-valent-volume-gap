/-
"Two Reflections at Fixed Common Spin", the left problem for `J > r`: a small calculus of approximations that are uniform in `0 < p ≤ P`.

A function of `(p, t)` is approximated by another one, `App P F A`, if `F - A = O(t^(-3/4))` uniformly in `p`, and `A` is bounded.
-/
import TwoReflections.LeftExpand
import TwoReflections.LeftWaves
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace TwoReflections.Approx

open Filter Topology Asymptotics Complex

/-- Large `t`, uniformly in `0 < p ≤ P`. -/
def lim (P : ℝ) : Filter (ℝ × ℕ) := 𝓟 (Set.Ioc 0 P) ×ˢ atTop

noncomputable def rate (z : ℝ × ℕ) : ℝ := 1 / (((z.2 : ℝ) + 1) ^ (3 / 4 : ℝ))

variable {P : ℝ}

lemma lim_iff {q : ℝ × ℕ → Prop} : (∀ᶠ z in lim P, q z) ↔ ∃ t₀ : ℕ, ∀ p, 0 < p → p ≤ P → ∀ t, t₀ ≤ t → q (p, t) := by
  rw [lim, eventually_prod_iff]
  constructor
  · rintro ⟨pa, h1, pb, h2, h⟩
    obtain ⟨t₀, h3⟩ := eventually_atTop.1 h2
    exact ⟨t₀, fun p hp hp' t ht => h (h1 ⟨hp, hp'⟩) (h3 t ht)⟩
  · rintro ⟨t₀, h⟩
    exact ⟨fun p => p ∈ Set.Ioc 0 P, mem_principal_self _, fun t => t₀ ≤ t, eventually_ge_atTop t₀, fun {p} hp {t} ht => h p hp.1 hp.2 t ht⟩

lemma tendsto_time : Tendsto (fun z : ℝ × ℕ => z.2) (lim P) atTop := tendsto_snd

lemma rate_pos (z : ℝ × ℕ) : 0 < rate z := by unfold rate; positivity

lemma rate_le (z : ℝ × ℕ) : rate z ≤ 1 := by
  unfold rate
  rw [div_le_one (by positivity)]
  exact Real.one_le_rpow (by have : (0 : ℝ) ≤ z.2 := Nat.cast_nonneg _; linarith) (by norm_num)

/-- The approximation. -/
structure App (P : ℝ) (F A : ℝ × ℕ → ℂ) : Prop where
  err : (fun z => F z - A z) =O[lim P] rate
  bdd : A =O[lim P] fun _ => (1 : ℝ)

variable {F A G B : ℝ × ℕ → ℂ}

lemma rate_one : (rate : ℝ × ℕ → ℝ) =O[lim P] fun _ => (1 : ℝ) := IsBigO.of_bound 1 (Eventually.of_forall fun z => by
  rw [Real.norm_eq_abs, abs_of_pos (rate_pos z), norm_one, one_mul]; exact rate_le z)

lemma App.bound (h : App P F A) : F =O[lim P] fun _ => (1 : ℝ) := ((h.err.trans rate_one).add h.bdd).congr_left fun z => by ring

lemma App.add (h : App P F A) (h' : App P G B) : App P (fun z => F z + G z) fun z => A z + B z :=
  ⟨(h.err.add h'.err).congr_left fun z => by ring, h.bdd.add h'.bdd⟩

lemma App.sub (h : App P F A) (h' : App P G B) : App P (fun z => F z - G z) fun z => A z - B z :=
  ⟨(h.err.sub h'.err).congr_left fun z => by ring, h.bdd.sub h'.bdd⟩

lemma App.mul (h : App P F A) (h' : App P G B) : App P (fun z => F z * G z) fun z => A z * B z := by
  constructor
  · have h1 := h.err.mul h'.bound
    have h2 := h.bdd.mul h'.err
    simp only [mul_one, one_mul] at h1 h2
    exact (h1.add h2).congr_left fun z => by ring
  · have := h.bdd.mul h'.bdd
    simpa only [mul_one] using this

/-- A bounded function approximates itself. -/
lemma app_self (h : A =O[lim P] fun _ => (1 : ℝ)) : App P A A := ⟨by simpa using isBigO_zero _ _, h⟩

lemma app_const (c : ℂ) : App P (fun _ => c) fun _ => c := app_self (isBigO_const_const _ one_ne_zero _)

lemma App.congr {F' A' : ℝ × ℕ → ℂ} (h : App P F A) (h1 : ∀ᶠ z in lim P, F z = F' z) (h2 : ∀ᶠ z in lim P, A z = A' z) : App P F' A' :=
  ⟨h.err.congr' (by filter_upwards [h1, h2] with z a b; rw [a, b]) EventuallyEq.rfl, h.bdd.congr' h2 EventuallyEq.rfl⟩

lemma App.trans (h : App P F A) (h' : App P A B) : App P F B := ⟨(h.err.add h'.err).congr_left fun z => by ring, h'.bdd⟩

/-- A bound that holds for `0 < p ≤ P` and large `t`. -/
lemma app_iff_bound (h : ∃ (K : ℝ) (t₀ : ℕ), ∀ p, 0 < p → p ≤ P → ∀ t, t₀ ≤ t → ‖F (p, t) - A (p, t)‖ ≤ K / (((t : ℝ) + 1) ^ (3 / 4 : ℝ))) (hA : A =O[lim P] fun _ => (1 : ℝ)) : App P F A := by
  obtain ⟨K, t₀, h⟩ := h
  refine ⟨IsBigO.of_bound K (lim_iff.2 ⟨t₀, fun p hp hp' t ht => (h p hp hp' t ht).trans (le_of_eq ?_)⟩), hA⟩
  rw [Real.norm_eq_abs, abs_of_pos (rate_pos _), rate, mul_one_div]

lemma App.exists_bound (h : App P F A) : ∃ (K : ℝ) (t₀ : ℕ), 0 ≤ K ∧ ∀ p, 0 < p → p ≤ P → ∀ t, t₀ ≤ t → ‖F (p, t) - A (p, t)‖ ≤ K / (((t : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
  obtain ⟨K, hK, h1⟩ := h.err.exists_nonneg
  obtain ⟨t₀, h2⟩ := lim_iff.1 h1.bound
  refine ⟨K, t₀, hK, fun p hp hp' t ht => (h2 p hp hp' t ht).trans (le_of_eq ?_)⟩
  rw [Real.norm_eq_abs, abs_of_pos (rate_pos _), rate, mul_one_div]

/-- An error `O(1 / t)`. -/
lemma app_of_inv {c : ℕ → ℂ} {a : ℂ} {K : ℝ} (h : ∀ᶠ t in atTop, ‖c t - a‖ ≤ K / ((t : ℝ) + 1)) : App P (fun z => c z.2) fun _ => a := by
  refine ⟨IsBigO.of_bound |K| ?_, isBigO_const_const _ one_ne_zero _⟩
  filter_upwards [tendsto_time.eventually h] with z hz
  refine hz.trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (rate_pos _), rate, mul_one_div]
  have h1 : (1 : ℝ) ≤ (z.2 : ℝ) + 1 := by have : (0 : ℝ) ≤ z.2 := Nat.cast_nonneg _; linarith
  have h2 : (((z.2 : ℝ) + 1) ^ (3 / 4 : ℝ)) ≤ (z.2 : ℝ) + 1 := Waves.root_le (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ z.2)])
  calc K / ((z.2 : ℝ) + 1) ≤ |K| / ((z.2 : ℝ) + 1) := by gcongr; exact le_abs_self K
    _ ≤ _ := by gcongr

/-- The next `t`. -/
lemma App.next (h : App P F A) : App P (fun z => F (z.1, z.2 + 1)) fun z => A (z.1, z.2 + 1) := by
  have T : Tendsto (fun z : ℝ × ℕ => (z.1, z.2 + 1)) (lim P) (lim P) := tendsto_id.prodMap (tendsto_add_atTop_nat 1)
  refine ⟨(h.err.comp_tendsto T).trans (IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)), h.bdd.comp_tendsto T⟩
  simp only [Function.comp, Real.norm_eq_abs, one_mul, rate]
  push_cast
  gcongr
  linarith

/-- A rational function of the row to first and second order. -/
lemma app_exp {f : ℝ → ℝ} {a b : ℝ} (h : Expand.Exp2 f a b) (c : ℝ) :
    App P (fun z => ((f (2 * (z.2 : ℝ) + c) : ℝ) : ℂ)) (fun _ => (a : ℂ)) ∧
      App P (fun z => ((((z.2 : ℝ) + 1) * (f (2 * (z.2 : ℝ) + c) - a) : ℝ) : ℂ)) fun _ => ((b / 2 : ℝ) : ℂ) := by
  obtain ⟨C, u₀, hC, hu, H⟩ := h
  have ev : ∀ᶠ t : ℕ in atTop, u₀ + 2 * |c| + 4 ≤ (t : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  constructor
  · refine app_of_inv (c := fun t => ((f (2 * (t : ℝ) + c) : ℝ) : ℂ)) (K := |b| + C) ?_
    filter_upwards [ev] with t ht
    have c1 := neg_abs_le c
    have c0 := abs_nonneg c
    set u := 2 * (t : ℝ) + c with hu'
    have u1 : (t : ℝ) + 1 ≤ u := by linarith
    have t0 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
    have h1 := H u (by linarith)
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, show f u - a = (f u - a - b / u) + b / u by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by linarith : 0 < u)]
    have h2 : C / u ^ 2 ≤ C / ((t : ℝ) + 1) := by gcongr; nlinarith
    have h3 : |b| / u ≤ |b| / ((t : ℝ) + 1) := by gcongr
    rw [add_div]; linarith
  · refine app_of_inv (c := fun t => ((((t : ℝ) + 1) * (f (2 * (t : ℝ) + c) - a) : ℝ) : ℂ)) (K := C + |b| * (|c| + 2)) ?_
    filter_upwards [ev] with t ht
    have c1 := neg_abs_le c
    have c2 := le_abs_self c
    have c0 := abs_nonneg c
    set u := 2 * (t : ℝ) + c with hu'
    have u1 : (t : ℝ) + 1 ≤ u := by linarith
    have t0 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
    have u0 : 0 < u := by linarith
    have h1 := H u (by linarith)
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    have e : ((t : ℝ) + 1) * (f u - a) - b / 2 = ((t : ℝ) + 1) * (f u - a - b / u) + b * (2 - c) / (2 * u) := by
      have ht' : (t : ℝ) = (u - c) / 2 := by rw [hu']; ring
      clear_value u
      rw [ht']; field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos t0, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 2 * u)]
    have h2 : ((t : ℝ) + 1) * |f u - a - b / u| ≤ C / ((t : ℝ) + 1) := by
      calc _ ≤ ((t : ℝ) + 1) * (C / u ^ 2) := mul_le_mul_of_nonneg_left h1 t0.le
        _ ≤ ((t : ℝ) + 1) * (C / ((t : ℝ) + 1) ^ 2) := by gcongr
        _ = _ := by field_simp
    have h3 : |b| * |2 - c| / (2 * u) ≤ |b| * (|c| + 2) / ((t : ℝ) + 1) := by
      have : |2 - c| ≤ |c| + 2 := by rw [abs_le]; constructor <;> linarith
      gcongr
      linarith
    rw [add_div]; linarith

/-- The waves. -/
noncomputable def wave (e : ℝ) (z : ℝ × ℕ) : ℂ := (((z.2 : ℝ) + 1 : ℝ) : ℂ) ^ (((e * z.1 : ℝ) : ℂ) * I)

lemma wave_norm (e : ℝ) (z : ℝ × ℕ) : ‖wave e z‖ = 1 := Waves.norm_wave (by positivity) _

lemma wave_bdd (e : ℝ) : (wave e) =O[lim P] fun _ => (1 : ℝ) := IsBigO.of_bound 1 (Eventually.of_forall fun z => by rw [wave_norm]; simp)

/-- The waves at two rows that are close. -/
lemma wave_close {N M p : ℝ} (hN : 0 < N) (hM : 0 < M) : ‖(N : ℂ) ^ ((p : ℂ) * I) - (M : ℂ) ^ ((p : ℂ) * I)‖ ≤ |p| * |Real.log N - Real.log M| := by
  rw [Waves.cpow_real hN, Waves.cpow_real hM]
  have e : exp ((p * Real.log N : ℝ) * I) - exp ((p * Real.log M : ℝ) * I) = exp ((p * Real.log M : ℝ) * I) * (exp (((p * Real.log N - p * Real.log M : ℝ) : ℂ) * I) - 1) := by
    rw [mul_sub, ← exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm _ I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]

lemma log_close {N M : ℝ} (hN : 0 < N) (hM : 0 < M) : |Real.log N - Real.log M| ≤ |N - M| / min N M := by
  have key : ∀ {a b : ℝ}, 0 < a → a ≤ b → |Real.log a - Real.log b| ≤ |a - b| / min a b := fun {a b} ha hab => by
    have hb := ha.trans_le hab
    have h1 := Real.log_le_log ha hab
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith), min_eq_left hab, ← Real.log_div hb.ne' ha.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
    field_simp
  rcases le_total N M with h | h
  · exact key hN h
  · rw [abs_sub_comm, abs_sub_comm N, min_comm]; exact key hM h

/-- The wave at a row with a fixed distance. -/
lemma wave_at (e c : ℝ) : App P (fun z => (((z.2 : ℝ) + c : ℝ) : ℂ) ^ (((e * z.1 : ℝ) : ℂ) * I)) (wave e) := by
  refine app_iff_bound ⟨|e| * |P| * (2 * |c - 1|), ⌈2 * |c| + 1⌉₊, fun p hp hp' t ht => ?_⟩ (wave_bdd e)
  have h1 : 2 * |c| + 1 ≤ (t : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ht)
  have c0 := abs_nonneg c
  have c1 := neg_abs_le c
  have a1 : (0 : ℝ) < (t : ℝ) + c := by linarith
  have a2 : (0 : ℝ) < (t : ℝ) + 1 := by linarith
  refine (wave_close (p := e * p) a1 a2).trans ?_
  have h2 := log_close a1 a2
  have h3 : ((t : ℝ) + 1) / 2 ≤ min ((t : ℝ) + c) ((t : ℝ) + 1) := le_min (by linarith) (by linarith)
  have h4 : |(t : ℝ) + c - ((t : ℝ) + 1)| / min ((t : ℝ) + c) ((t : ℝ) + 1) ≤ 2 * |c - 1| / (((t : ℝ) + 1) ^ (3 / 4 : ℝ)) := by
    rw [show (t : ℝ) + c - ((t : ℝ) + 1) = c - 1 by ring]
    have h5 : (((t : ℝ) + 1) ^ (3 / 4 : ℝ)) ≤ (t : ℝ) + 1 := Waves.root_le (by linarith)
    calc |c - 1| / min ((t : ℝ) + c) ((t : ℝ) + 1) ≤ |c - 1| / (((t : ℝ) + 1) / 2) := by gcongr
      _ = 2 * |c - 1| / ((t : ℝ) + 1) := by field_simp
      _ ≤ _ := by gcongr
  have h6 : |e * p| ≤ |e| * |P| := by
    rw [abs_mul]; gcongr
  calc |e * p| * |Real.log ((t : ℝ) + c) - Real.log ((t : ℝ) + 1)| ≤ (|e| * |P|) * (2 * |c - 1| / (((t : ℝ) + 1) ^ (3 / 4 : ℝ))) :=
        mul_le_mul h6 (h2.trans h4) (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma wave_next (e : ℝ) : App P (fun z => wave e (z.1, z.2 + 1)) (wave e) :=
  (wave_at e 2).congr (Eventually.of_forall fun z => by simp only [wave]; congr 2; push_cast; ring) (Eventually.of_forall fun _ => rfl)

end TwoReflections.Approx

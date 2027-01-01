/-
"Two Reflections at Fixed Common Spin", the low levels, part 21: the profiles of the positive frequencies are complete on the odd diagonals, and the waves of the
records with the constants are complete on `[0, 1]`.
-/
import TwoReflections.LowWave
import TwoReflections.CountRecords

namespace TwoReflections.Low

open Polynomial Finset

/-- The products of `S` factors `1 + X`, `1 - X`. -/
noncomputable def Vk (k : ℕ) : Submodule ℝ ℝ[X] := Submodule.span ℝ {f | ∃ a b : ℕ, a + b = k ∧ f = (1 + X) ^ a * (1 - X) ^ b}

lemma Vk_mul {k : ℕ} {f : ℝ[X]} (hf : f ∈ Vk k) : (1 + X) * f ∈ Vk (k + 1) ∧ (1 - X) * f ∈ Vk (k + 1) := by
  constructor
  · refine Submodule.span_induction (p := fun f _ => (1 + X) * f ∈ Vk (k + 1)) ?_ (by simp) (fun f g _ _ h1 h2 => by rw [mul_add]; exact add_mem h1 h2)
      (fun r f _ h => by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h) hf
    rintro _ ⟨a, b, h, rfl⟩
    exact Submodule.subset_span ⟨a + 1, b, by omega, by ring⟩
  · refine Submodule.span_induction (p := fun f _ => (1 - X) * f ∈ Vk (k + 1)) ?_ (by simp) (fun f g _ _ h1 h2 => by rw [mul_add]; exact add_mem h1 h2)
      (fun r f _ h => by rw [mul_smul_comm]; exact Submodule.smul_mem _ r h) hf
    rintro _ ⟨a, b, h, rfl⟩
    exact Submodule.subset_span ⟨a, b + 1, by omega, by ring⟩

lemma X_mem (m n : ℕ) : (X : ℝ[X]) ^ n ∈ Vk (n + m) := by
  have two : ∀ {k : ℕ} {f : ℝ[X]}, f ∈ Vk k → f ∈ Vk (k + 1) ∧ X * f ∈ Vk (k + 1) := fun {k f} hf => by
    obtain ⟨h1, h2⟩ := Vk_mul hf
    have e1 : f = (1 / 2 : ℝ) • ((1 + X) * f + (1 - X) * f) := by
      rw [show (1 + X) * f + (1 - X) * f = (2 : ℝ) • f by rw [show ((2 : ℝ) • f) = f + f by rw [two_smul]]; ring, smul_smul]; norm_num
    have e2 : X * f = (1 / 2 : ℝ) • ((1 + X) * f - (1 - X) * f) := by
      rw [show (1 + X) * f - (1 - X) * f = (2 : ℝ) • (X * f) by rw [two_smul]; ring, smul_smul]; norm_num
    exact ⟨by rw [e1]; exact Submodule.smul_mem _ _ (add_mem h1 h2), by rw [e2]; exact Submodule.smul_mem _ _ (sub_mem h1 h2)⟩
  induction m with
  | zero =>
    induction n with
    | zero => exact Submodule.subset_span ⟨0, 0, rfl, by simp⟩
    | succ n ih => rw [pow_succ']; exact (two ih).2
  | succ m ih => exact (two ih).1

lemma coeff_flip (p : ℝ[X]) (n : ℕ) : (p.comp (-X)).coeff n = (-1) ^ n * p.coeff n := by
  have h := comp_C_mul_X_coeff (p := p) (r := (-1 : ℝ)) (n := n)
  rw [show (C (-1 : ℝ) * X : ℝ[X]) = -X by simp] at h
  rw [h, mul_comm]

lemma profile_coeff (S R n : ℕ) : ((Left.profile S R n : ℤ) : ℝ) = ((1 + X : ℝ[X]) ^ ((S + R) / 2) * (1 - X) ^ ((S - R) / 2)).coeff n := by
  unfold Left.profile
  have h : ((1 + X : ℝ[X]) ^ ((S + R) / 2) * (1 - X) ^ ((S - R) / 2)) = ((1 + X : ℤ[X]) ^ ((S + R) / 2) * (1 - X) ^ ((S - R) / 2)).map (Int.castRingHom ℝ) := by simp
  rw [h, coeff_map]; simp

/-- **The profiles are complete** on the odd diagonals. -/
theorem profile_complete {S : ℕ} {u : ℕ → ℝ} (h0 : ∀ n, n % 2 = 0 → u n = 0)
    (h : ∀ R, 0 < R → R ≤ S → R % 2 = S % 2 → ∑ n ∈ range (S + 1), (Left.profile S R n : ℝ) * u n = 0) : ∀ n ≤ S, u n = 0 := by
  let φ : ℝ[X] →ₗ[ℝ] ℝ := ∑ n ∈ range (S + 1), (u n) • lcoeff ℝ n
  have hφ : ∀ f, φ f = ∑ n ∈ range (S + 1), f.coeff n * u n := fun f => by
    simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, lcoeff_apply, smul_eq_mul]
    exact sum_congr rfl fun n _ => mul_comm _ _
  have flip : ∀ f, φ (f.comp (-X)) = -φ f := fun f => by
    rw [hφ, hφ, ← sum_neg_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [coeff_flip]
    rcases Nat.mod_two_eq_zero_or_one n with h1 | h1
    · rw [h0 n h1]; simp
    · rw [Odd.neg_one_pow (Nat.odd_iff.2 h1)]; ring
  have hcomp : ∀ a b : ℕ, ((1 + X : ℝ[X]) ^ a * (1 - X) ^ b).comp (-X) = (1 + X) ^ b * (1 - X) ^ a := fun a b => by
    simp only [mul_comp, pow_comp, add_comp, sub_comp, one_comp, X_comp]; ring
  have pos : ∀ a b : ℕ, a + b = S → b < a → φ ((1 + X) ^ a * (1 - X) ^ b) = 0 := fun a b hab hlt => by
    have h1 := h (a - b) (by omega) (by omega) (by omega)
    rw [hφ, ← h1]
    refine sum_congr rfl fun n _ => ?_
    rw [profile_coeff, show (S + (a - b)) / 2 = a by omega, show (S - (a - b)) / 2 = b by omega]
  have all : ∀ f ∈ Vk S, φ f = 0 := fun f hf => by
    refine Submodule.span_induction (p := fun f _ => φ f = 0) ?_ (map_zero _) (fun f g _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun r f _ h1 => by rw [map_smul, h1, smul_zero]) hf
    rintro _ ⟨a, b, hab, rfl⟩
    rcases lt_trichotomy a b with h1 | h1 | h1
    · have h2 := flip ((1 + X) ^ b * (1 - X) ^ a)
      rw [hcomp, pos b a (by omega) h1, neg_zero] at h2; exact h2
    · subst h1
      have h2 := flip ((1 + X) ^ a * (1 - X) ^ a)
      rw [hcomp] at h2; linarith
    · exact pos a b hab h1
  intro n hn
  have h1 := all (X ^ n) (by have := X_mem (S - n) n; rwa [Nat.add_sub_cancel' hn] at this)
  rw [hφ, sum_eq_single n (fun k _ hk => by rw [coeff_X_pow, ite_eq_right hk, zero_mul]) fun h2 => absurd (mem_range.2 (Nat.lt_succ_of_le hn)) h2, coeff_X_pow,
    ite_eq_left rfl, one_mul] at h1
  exact h1

open Real FreeEnd FreeEnd.Lower.Basis FreeEnd.Upper PhaseRule Count MeasureTheory

/-- The wave from the high end is the mode from the low end up to a sign. -/
lemma wv_md (l r : Prop) (j : ℕ) : ∃ s : ℝ, ∀ t, md l (j + del l r / 2) t = s * wv r (π * (j + del l r / 2) * (t - 1)) := by
  classical
  have sq : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
  have e : ∀ ν t : ℝ, π * ν * (t - 1) = π * ν * t - π * ν := fun ν t => by ring
  unfold md wv del
  by_cases hl : l <;> by_cases hr : r
  · refine ⟨(-1) ^ j, fun t => ?_⟩
    rw [ite_eq_left hl, ite_eq_left hr, ite_eq_left ⟨hl, hr⟩, e, cos_sub, show π * ((j : ℝ) + ((0 : ℕ) : ℝ) / 2) = j * π by push_cast; ring, cos_nat_mul_pi, sin_nat_mul_pi]
    linear_combination -(cos (j * π * t)) * sq
  · refine ⟨-(-1) ^ j, fun t => ?_⟩
    rw [ite_eq_left hl, ite_eq_right hr, ite_eq_right (fun h => hr h.2), ite_eq_left (Or.inl hl), e, sin_sub,
      show π * ((j : ℝ) + ((1 : ℕ) : ℝ) / 2) = j * π + π / 2 by push_cast; ring, cos_add_pi_div_two, sin_add_pi_div_two, cos_nat_mul_pi, sin_nat_mul_pi]
    linear_combination -(cos ((j * π + π / 2) * t)) * sq
  · refine ⟨(-1) ^ j, fun t => ?_⟩
    rw [ite_eq_right hl, ite_eq_left hr, ite_eq_right (fun h => hl h.1), ite_eq_left (Or.inr hr), e, cos_sub,
      show π * ((j : ℝ) + ((1 : ℕ) : ℝ) / 2) = j * π + π / 2 by push_cast; ring, cos_add_pi_div_two, sin_add_pi_div_two, cos_nat_mul_pi, sin_nat_mul_pi]
    linear_combination -(sin ((j * π + π / 2) * t)) * sq
  · refine ⟨-(-1) ^ j, fun t => ?_⟩
    rw [ite_eq_right hl, ite_eq_right hr, ite_eq_right (fun h => hl h.1), ite_eq_right (fun h => h.elim hl hr), e, sin_sub,
      show π * ((j : ℝ) + ((2 : ℕ) : ℝ) / 2) = j * π + π by push_cast; ring, cos_add_pi, sin_add_pi, cos_nat_mul_pi, sin_nat_mul_pi]
    linear_combination -(sin ((j * π + π) * t)) * sq

/-- **The waves are complete.** -/
theorem wave_complete (l r : Prop) {f : ℝ → ℝ} (hf : Continuous f) (h0 : l ∧ r → ∫ t in (0 : ℝ)..1, f t = 0)
    (h : ∀ j : ℕ, 2 * j + del l r ≠ 0 → ∫ t in (0 : ℝ)..1, f t * wv r (π * (j + del l r / 2) * (t - 1)) = 0) : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = 0 := by
  have h1 := parseval l r hf
  have h2 : ∀ j : ℕ, ∫ x in (0 : ℝ)..1, f x * md l (j + del l r / 2) x = 0 := fun j => by
    by_cases hj : 2 * j + del l r = 0
    · have hd : del l r = 0 := by omega
      have hlr : l ∧ r := by
        unfold del at hd
        by_contra h3
        rw [ite_eq_right h3] at hd
        split_ifs at hd
      have hj0 : j = 0 := by omega
      refine Eq.trans (intervalIntegral.integral_congr (g := f) fun t _ => ?_) (h0 hlr)
      rw [hd, hj0]
      unfold md; rw [ite_eq_left hlr.1]; simp
    · obtain ⟨s, hs⟩ := wv_md l r j
      rw [show (fun x => f x * md l (j + del l r / 2) x) = fun t => s * (f t * wv r (π * (j + del l r / 2) * (t - 1))) from funext fun t => by rw [hs]; ring,
        intervalIntegral.integral_const_mul, h j hj, mul_zero]
  simp only [h2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h1
  have h3 : ∫ x in (0 : ℝ)..1, f x ^ 2 = 0 := h1.unique hasSum_zero
  intro t ht
  by_contra h4
  have h5 := intervalIntegral.integral_pos (a := 0) (b := 1) (f := fun x => f x ^ 2) zero_lt_one (hf.pow 2).continuousOn (fun x _ => sq_nonneg _) ⟨t, ht, by positivity⟩
  linarith

end TwoReflections.Low

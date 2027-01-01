/-
"Two Reflections at Fixed Common Spin", the quasi-mode on the left: the size of the gauge factor, a power of the row up to `1 + O(1 / N)`.
-/
import TwoReflections.ModeGauge

namespace TwoReflections.Mode

open Finset Real

/-- `f = 1 + O(1 / N)`, uniformly. -/
def Ap {ι : Type*} (N f : ι → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |f i - 1| ≤ C / N i

section

variable {ι : Type*} {N f g : ι → ℝ}

lemma Ap.mul (hN : ∀ i, 1 / 2 ≤ N i) (hf : Ap N f) (hg : Ap N g) : Ap N fun i => f i * g i := by
  obtain ⟨C, hC, h1⟩ := hf
  obtain ⟨E, hE, h2⟩ := hg
  refine ⟨C * (1 + 2 * E) + E, by positivity, fun i => ?_⟩
  have h0 : 0 < N i := by linarith [hN i]
  have h3 : E / N i ≤ 2 * E := by rw [div_le_iff₀ h0]; nlinarith [hN i]
  have h4 : |g i| ≤ 1 + 2 * E := by
    have := abs_add_le (g i - 1) 1
    rw [sub_add_cancel, abs_one] at this
    linarith [h2 i]
  rw [show f i * g i - 1 = (f i - 1) * g i + (g i - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, add_div, mul_div_right_comm]
  exact add_le_add (mul_le_mul (h1 i) h4 (abs_nonneg _) (by positivity)) (h2 i)

lemma Ap.prod (hN : ∀ i, 1 / 2 ≤ N i) {F : ℕ → ι → ℝ} (r : ℕ) (h : ∀ j < r, Ap N (F j)) : Ap N fun i => ∏ j ∈ range r, F j i := by
  induction r with
  | zero => exact ⟨0, le_rfl, fun i => by simp⟩
  | succ r ih =>
    simp only [prod_range_succ]
    exact (ih fun j hj => h j (by omega)).mul hN (h r (by omega))

lemma Ap.lin (hN : ∀ i, 1 / 2 ≤ N i) {x : ι → ℝ} {D : ℝ} (h : ∀ i, |x i - N i| ≤ D) : Ap N fun i => x i / N i := by
  by_cases hι : Nonempty ι
  swap
  · exact ⟨0, le_rfl, fun i => absurd ⟨i⟩ hι⟩
  refine ⟨D, (abs_nonneg _).trans (h hι.some), fun i => ?_⟩
  have h0 : 0 < N i := by linarith [hN i]
  rw [div_sub_one h0.ne', abs_div, abs_of_pos h0]
  exact div_le_div_of_nonneg_right (h i) h0.le

lemma Ap.lin_inv (hN : ∀ i, 1 / 2 ≤ N i) {x : ι → ℝ} {D : ℝ} (h1 : ∀ i, 1 ≤ x i) (h : ∀ i, |x i - N i| ≤ D) : Ap N fun i => N i / x i := by
  by_cases hι : Nonempty ι
  swap
  · exact ⟨0, le_rfl, fun i => absurd ⟨i⟩ hι⟩
  have hD : 0 ≤ D := (abs_nonneg _).trans (h hι.some)
  refine ⟨D * (1 + D), by positivity, fun i => ?_⟩
  have h0 : 0 < N i := by linarith [hN i]
  have hx : 0 < x i := by linarith [h1 i]
  rw [div_sub_one hx.ne', abs_div, abs_of_pos hx, div_le_div_iff₀ hx h0, abs_sub_comm]
  have h2 : N i ≤ (1 + D) * x i := by nlinarith [(abs_le.1 (h i)).1, h1 i]
  calc _ ≤ D * ((1 + D) * x i) := mul_le_mul (h i) h2 h0.le hD
    _ = _ := by ring

lemma Ap.sqrt (h : ∀ i, 0 ≤ f i) (hf : Ap N f) : Ap N fun i => √(f i) := by
  obtain ⟨C, hC, h1⟩ := hf
  refine ⟨C, hC, fun i => ?_⟩
  have := near_sqrt (U := √(f i)) (W := 1) (sqrt_nonneg _) one_pos (e := C / N i) (by rw [sq_sqrt (h i), one_pow]; exact h1 i)
  rwa [div_one] at this

end

/-- The sites of the left problem, as pairs of real numbers. -/
def Sites (S a dn : ℕ) : Type := {q : ℝ × ℝ // (a : ℝ) ≤ q.1 ∧ (dn : ℝ) / 2 ≤ q.2 ∧ (S : ℝ) / 2 ≤ q.1 + q.2 ∧ |q.1 - q.2| ≤ S / 2}

/-- **The size of the gauge factor.** -/
theorem gauge_size (S a dn : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ l t : ℝ, (a : ℝ) ≤ l → (dn : ℝ) / 2 ≤ t → (S : ℝ) / 2 ≤ l + t → |l - t| ≤ S / 2 →
    ∃ ν : ℝ, |ν - 1| ≤ C / ((l + t + 1) / 2) ∧ √(gsq S a dn l t) = √2 ^ (S + 3) * ((l + t + 1) / 2) ^ ((S : ℝ) / 2 + 2 - a + dn / 2) * ν := by
  let N : Sites S a dn → ℝ := fun q => (q.1.1 + q.1.2 + 1) / 2
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have hN : ∀ q, 1 / 2 ≤ N q := fun q => by
    obtain ⟨h1, h2, h3, h4⟩ := q.2
    change 1 / 2 ≤ (q.1.1 + q.1.2 + 1) / 2
    linarith
  have habs : ∀ q : Sites S a dn, -(S / 2 : ℝ) ≤ q.1.1 - q.1.2 ∧ q.1.1 - q.1.2 ≤ S / 2 := fun q => abs_le.1 q.2.2.2.2
  have a1 : Ap N fun q => (q.1.1 + 1 / 2) / N q := Ap.lin hN (D := S) fun q => by
    have := habs q
    change |q.1.1 + 1 / 2 - (q.1.1 + q.1.2 + 1) / 2| ≤ _
    rw [abs_le]; constructor <;> linarith
  have a2 : Ap N fun q => (q.1.2 + 1 / 2) / N q := Ap.lin hN (D := S) fun q => by
    have := habs q
    change |q.1.2 + 1 / 2 - (q.1.1 + q.1.2 + 1) / 2| ≤ _
    rw [abs_le]; constructor <;> linarith
  have a3 : Ap N fun q => ∏ j ∈ range dn, (q.1.2 - dn / 2 + 1 + j) / N q := Ap.prod hN (F := fun j q => (q.1.2 - dn / 2 + 1 + j) / N q) dn fun j hj =>
    Ap.lin hN (D := S + 1 + dn) fun q => by
      have := habs q
      have hj' : (j : ℝ) ≤ dn := by exact_mod_cast hj.le
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      change |q.1.2 - dn / 2 + 1 + j - (q.1.1 + q.1.2 + 1) / 2| ≤ _
      rw [abs_le]; constructor <;> linarith
  have a4 : Ap N fun q => ∏ j ∈ range (S + 1), ((q.1.1 + q.1.2 - S / 2 + 1 + j) / 2) / N q :=
    Ap.prod hN (F := fun j q => ((q.1.1 + q.1.2 - S / 2 + 1 + j) / 2) / N q) (S + 1) fun j hj =>
    Ap.lin hN (D := S + 1) fun q => by
      have hj' : (j : ℝ) ≤ S := by exact_mod_cast Nat.lt_succ_iff.1 hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      change |(q.1.1 + q.1.2 - S / 2 + 1 + j) / 2 - (q.1.1 + q.1.2 + 1) / 2| ≤ _
      rw [abs_le]; constructor <;> linarith
  have a5 : Ap N fun q => ∏ j ∈ range (2 * a), N q / (q.1.1 - a + 1 + j) := Ap.prod hN (F := fun j q => N q / (q.1.1 - a + 1 + j)) (2 * a) fun j hj =>
    Ap.lin_inv hN (D := S + 1 + 2 * a) (fun q => by
      have := q.2.1
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith) fun q => by
      have := habs q
      have hj' : (j : ℝ) ≤ 2 * a := by exact_mod_cast hj.le
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      change |q.1.1 - a + 1 + j - (q.1.1 + q.1.2 + 1) / 2| ≤ _
      rw [abs_le]; constructor <;> linarith
  have key := ((((a1.mul hN a2).mul hN a3).mul hN a4).mul hN a5)
  have heq : ∀ q : Sites S a dn, gsq S a dn q.1.1 q.1.2 = 2 ^ (S + 3) * (N q ^ ((S : ℝ) / 2 + 2 - a + dn / 2)) ^ 2 *
      ((q.1.1 + 1 / 2) / N q * ((q.1.2 + 1 / 2) / N q) * (∏ j ∈ range dn, (q.1.2 - dn / 2 + 1 + j) / N q) *
        (∏ j ∈ range (S + 1), ((q.1.1 + q.1.2 - S / 2 + 1 + j) / 2) / N q) * ∏ j ∈ range (2 * a), N q / (q.1.1 - a + 1 + j)) := fun q => by
    have hNq : 0 < N q := by linarith [hN q]
    have e1 : (N q ^ ((S : ℝ) / 2 + 2 - a + dn / 2)) ^ 2 = N q ^ (S + 4 + dn) / N q ^ (2 * a) := by
      rw [← rpow_natCast, ← rpow_mul hNq.le, ← rpow_natCast (N q) (S + 4 + dn), ← rpow_natCast (N q) (2 * a), ← rpow_sub hNq]
      congr 1; push_cast; ring
    have p5 := (asc_pos (r := 2 * a) (show 0 < q.1.1 - a + 1 by linarith [q.2.1])).ne'
    rw [e1]
    simp only [prod_div_distrib, prod_const, card_range]
    change _ = _ * (_ * (asc dn (q.1.2 - dn / 2 + 1) / _) * (asc (S + 1) (q.1.1 + q.1.2 - S / 2 + 1) / _ / _) * (_ / asc (2 * a) (q.1.1 - a + 1)))
    unfold gsq
    change N q * _ * _ / _ = _
    have := hNq.ne'
    generalize N q = n at *
    generalize asc (2 * a) (q.1.1 - a + 1) = A at *
    field_simp
    ring
  have hpos : ∀ q : Sites S a dn, 0 ≤ (q.1.1 + 1 / 2) / N q * ((q.1.2 + 1 / 2) / N q) * (∏ j ∈ range dn, (q.1.2 - dn / 2 + 1 + j) / N q) *
        (∏ j ∈ range (S + 1), ((q.1.1 + q.1.2 - S / 2 + 1 + j) / 2) / N q) * ∏ j ∈ range (2 * a), N q / (q.1.1 - a + 1 + j) := fun q => by
    have h1 := (gsq_pos (S := S) q.2.1 q.2.2.1 q.2.2.2.1).le
    rw [heq q] at h1
    have hNq : 0 < N q := by linarith [hN q]
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  obtain ⟨C, hC, h⟩ := key.sqrt hpos
  refine ⟨C, hC, fun l t h1 h2 h3 h4 => ⟨_, h ⟨(l, t), h1, h2, h3, h4⟩, ?_⟩⟩
  have := heq ⟨(l, t), h1, h2, h3, h4⟩
  dsimp only at this
  have hNq : 0 < N ⟨(l, t), h1, h2, h3, h4⟩ := by linarith [hN ⟨(l, t), h1, h2, h3, h4⟩]
  rw [this, sqrt_mul (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity)]
  congr 2
  rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, mul_self_sqrt (by norm_num)]

end TwoReflections.Mode

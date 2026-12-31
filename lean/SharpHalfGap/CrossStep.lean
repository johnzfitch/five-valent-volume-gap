/-
"The Sharp Five-Valent Gap at Common Spin One Half", Proposition A.1, the levels below `50000`:
the quotient `Y/Z` over several sites at once, and the bridge from the sign of `Z` to the least zero.
-/
import SharpHalfGap.PhaseLevels
import SharpHalfGap.PhaseSecond

namespace SharpHalfGap

open Finset

variable {ρ μ : ℕ → ℝ} {w v : ℝ}

/-- The energy identity. -/
lemma energy_identity (ρ μ : ℕ → ℝ) (w : ℝ) (n : ℕ) :
    w * ∑ i ∈ range n, ρ i * sZ ρ μ w i ^ 2 =
      sZ ρ μ w n * sY ρ μ w n + w * ∑ i ∈ range n, μ i * sY ρ μ w (i + 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih, sZ_succ, sY_succ]; ring

/-- If `Z` is not positive at some site up to `M`, then the least zero of `Z_M` is at most `w`. -/
theorem le_of_sZ_nonpos {M : ℕ} (hρ : ∀ i < M, 0 < ρ i) (hμ : ∀ i < M, 0 < μ i) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ v, 0 < v → sZ ρ μ v M = 0 → g ≤ v) (hw : 0 < w)
    (hz : ∃ n, n ≤ M ∧ sZ ρ μ w n ≤ 0) : g ≤ w := by
  classical
  obtain ⟨hn, hz1⟩ := Nat.find_spec hz
  have hmin : ∀ j < Nat.find hz, 0 < sZ ρ μ w j := fun j hj => by
    have := Nat.find_min hz hj
    push Not at this
    exact this (by omega)
  generalize Nat.find hz = n at hn hz1 hmin
  have hn0 : n ≠ 0 := by rintro rfl; rw [sZ_zero] at hz1; linarith
  have hY : ∀ j, j ≤ n → 0 ≤ sY ρ μ w j ∧ (0 < j → 0 < sY ρ μ w j) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := (ih (by omega)).1
      have h2 := mul_pos (mul_pos hw (hρ j (by omega))) (hmin j (by omega))
      rw [sY_succ]; exact ⟨by linarith, fun _ => by linarith⟩
  have hray := rayleigh (Y := fun i => sY ρ μ w (min i n)) (by omega) hρ hμ hg h (by simp)
  have hsub : range n ⊆ range M := range_subset_range.2 hn
  have e1 : ∑ i ∈ range n, μ i * sY ρ μ w (i + 1) ^ 2 ≤
      ∑ i ∈ range M, μ i * sY ρ μ w (min (i + 1) n) ^ 2 := by
    refine (le_of_eq (sum_congr rfl fun i hi => ?_)).trans (sum_le_sum_of_subset_of_nonneg hsub
      fun i hi _ => mul_nonneg (hμ i (mem_range.1 hi)).le (sq_nonneg _))
    rw [min_eq_left (by have := mem_range.1 hi; omega)]
  have e2 : ∑ i ∈ range M, (sY ρ μ w (min (i + 1) n) - sY ρ μ w (min i n)) ^ 2 / ρ i =
      w * (w * ∑ i ∈ range n, ρ i * sZ ρ μ w i ^ 2) := by
    rw [← sum_subset hsub fun i _ hi => ?_, mul_sum, mul_sum]
    · refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.1 hi
      have := (hρ i (by omega)).ne'
      rw [min_eq_left (by omega), min_eq_left (by omega), sY_succ]; field_simp; ring
    · have : n ≤ i := by simpa using hi
      rw [min_eq_right (by omega), min_eq_right (by omega)]; simp
  rw [e2, energy_identity] at hray
  have hA : 0 < ∑ i ∈ range n, μ i * sY ρ μ w (i + 1) ^ 2 := by
    refine sum_pos (fun i hi => ?_) (nonempty_range_iff.2 hn0)
    have hi := mem_range.1 hi
    exact mul_pos (hμ i (by omega)) (pow_pos ((hY (i + 1) (by omega)).2 (by omega)) 2)
  have h3 : sZ ρ μ w n * sY ρ μ w n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz1 (hY n le_rfl).1
  have h4 := mul_le_mul_of_nonneg_left e1 (sq_nonneg g)
  have h5 := mul_nonpos_of_nonneg_of_nonpos hw.le h3
  refine le_of_sq_le_sq ?_ hw.le
  refine le_of_mul_le_mul_right ?_ hA
  nlinarith

/-- Several sites, from above. -/
lemma up_sites {i L : ℕ} {t R m : ℝ} (hρ : ∀ j < L, 0 ≤ v * ρ (i + j)) (hμ : ∀ j < L, 0 ≤ v * μ (i + j))
    (hR : ∑ j ∈ range L, v * ρ (i + j) ≤ R) (hm : ∑ j ∈ range L, v * μ (i + j) ≤ m)
    (h1 : m * (t + R) < 1) (ht : 0 ≤ t) (hY : 0 ≤ sY ρ μ v i) (hZ : 0 < sZ ρ μ v i)
    (hT : sY ρ μ v i ≤ t * sZ ρ μ v i) :
    0 < sZ ρ μ v (i + L) ∧ 0 ≤ sY ρ μ v (i + L) ∧
      sY ρ μ v (i + L) ≤ (t + R) / (1 - m * (t + R)) * sZ ρ μ v (i + L) := by
  have hR0 : 0 ≤ R := (sum_nonneg fun j hj => hρ j (mem_range.1 hj)).trans hR
  have key : ∀ j, j ≤ L → 0 < sZ ρ μ v (i + j) ∧ 0 ≤ sY ρ μ v (i + j) ∧
      sY ρ μ v (i + j) * (1 - (∑ k ∈ range j, v * μ (i + k)) * (t + R)) ≤
        (t + ∑ k ∈ range j, v * ρ (i + k)) * sZ ρ μ v (i + j) := by
    intro j
    induction j with
    | zero => intro _; simp only [sum_range_zero, add_zero, zero_mul, sub_zero, mul_one]; exact ⟨hZ, hY, hT⟩
    | succ j ih =>
      intro hj
      obtain ⟨z0, y0, hq⟩ := ih (by omega)
      have r0 := hρ j (by omega)
      have u0 := hμ j (by omega)
      have hRj : ∑ k ∈ range (j + 1), v * ρ (i + k) ≤ R := (sum_le_sum_of_subset_of_nonneg
        (range_subset_range.2 hj) fun k hk _ => hρ k (mem_range.1 hk)).trans hR
      have hMj : ∑ k ∈ range (j + 1), v * μ (i + k) ≤ m := (sum_le_sum_of_subset_of_nonneg
        (range_subset_range.2 hj) fun k hk _ => hμ k (mem_range.1 hk)).trans hm
      have hM0 : 0 ≤ ∑ k ∈ range j, v * μ (i + k) := sum_nonneg fun k hk => hμ k (by
        have := mem_range.1 hk; omega)
      rw [sum_range_succ] at hRj hMj
      rw [sum_range_succ, sum_range_succ, ← add_assoc, sZ_succ, sY_succ]
      generalize sZ ρ μ v (i + j) = Z at *
      generalize sY ρ μ v (i + j) = Y at *
      generalize ∑ k ∈ range j, v * μ (i + k) = A at *
      generalize ∑ k ∈ range j, v * ρ (i + k) = B at *
      generalize v * μ (i + j) = u at *
      generalize v * ρ (i + j) = r at *
      have ht1 : 0 ≤ t + R := by linarith
      have hD' : 0 < 1 - (A + u) * (t + R) := by
        have := mul_le_mul_of_nonneg_right hMj ht1; linarith
      have hut := mul_nonneg u0 ht1
      have hAt := mul_nonneg hM0 ht1
      have hD : 0 < 1 - A * (t + R) := by linarith [add_mul A u (t + R)]
      have hrZ := mul_nonneg r0 z0.le
      have a1 : (Y + r * Z) * (1 - A * (t + R)) ≤ (t + (B + r)) * Z := by
        have := mul_nonneg hrZ hAt; nlinarith
      have a2 : (Y + r * Z) * (1 - A * (t + R)) ≤ (t + R) * Z :=
        a1.trans (mul_le_mul_of_nonneg_right (by linarith) z0.le)
      have a3 : 0 < (Z - u * (Y + r * Z)) * (1 - A * (t + R)) := by
        have b1 := mul_le_mul_of_nonneg_left a2 u0
        have b2 := mul_pos z0 hD'
        nlinarith
      refine ⟨pos_of_mul_pos_left a3 hD.le, by linarith, ?_⟩
      have b1 : (t + (B + r)) * (u * (Y + r * Z)) ≤ (t + R) * (u * (Y + r * Z)) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg u0 (by linarith))
      nlinarith
  obtain ⟨a, b, c⟩ := key L le_rfl
  refine ⟨a, b, ?_⟩
  have ht1 : 0 ≤ t + R := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  calc _ ≤ sY ρ μ v (i + L) * (1 - (∑ k ∈ range L, v * μ (i + k)) * (t + R)) :=
        mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_right hm ht1; linarith) b
    _ ≤ _ := c.trans (mul_le_mul_of_nonneg_right (by linarith) a.le)

/-- Several sites, from below. -/
lemma dn_sites {i L : ℕ} {t R m : ℝ} (hρ : ∀ j < L, 0 ≤ v * ρ (i + j)) (hμ : ∀ j < L, 0 ≤ v * μ (i + j))
    (hR : R ≤ ∑ j ∈ range L, v * ρ (i + j)) (hm : m ≤ ∑ j ∈ range L, v * μ (i + j))
    (ht : 0 ≤ t) (hZ : ∀ j ≤ L, 0 < sZ ρ μ v (i + j)) (hT : t * sZ ρ μ v i ≤ sY ρ μ v i) :
    m * t < 1 ∧ (t / (1 - m * t) + R) * sZ ρ μ v (i + L) ≤ sY ρ μ v (i + L) := by
  have key : ∀ j, j ≤ L → 0 < 1 - (∑ k ∈ range j, v * μ (i + k)) * t ∧
      (t / (1 - (∑ k ∈ range j, v * μ (i + k)) * t) + ∑ k ∈ range j, v * ρ (i + k)) *
        sZ ρ μ v (i + j) ≤ sY ρ μ v (i + j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hT
    | succ j ih =>
      intro hj
      obtain ⟨hD, hq⟩ := ih (by omega)
      have z0 := hZ j (by omega)
      have z1 := hZ (j + 1) hj
      have r0 := hρ j (by omega)
      have u0 := hμ j (by omega)
      have hB : 0 ≤ ∑ k ∈ range j, v * ρ (i + k) := sum_nonneg fun k hk => hρ k (by
        have := mem_range.1 hk; omega)
      rw [← add_assoc, sZ_succ, sY_succ] at z1
      rw [sum_range_succ, sum_range_succ, show i + (j + 1) = i + j + 1 from rfl, sZ_succ, sY_succ]
      generalize sZ ρ μ v (i + j) = Z at *
      generalize sY ρ μ v (i + j) = Y at *
      generalize ∑ k ∈ range j, v * μ (i + k) = A at *
      generalize ∑ k ∈ range j, v * ρ (i + k) = B at *
      generalize v * μ (i + j) = u at *
      generalize v * ρ (i + j) = r at *
      obtain ⟨c, hc⟩ : ∃ c, c = t / (1 - A * t) := ⟨_, rfl⟩
      have hc0 : 0 ≤ c := hc ▸ div_nonneg ht hD.le
      have hcD : c * (1 - A * t) = t := by rw [hc]; exact div_mul_cancel₀ t hD.ne'
      rw [← hc] at hq
      have hy : (c + (B + r)) * Z ≤ Y + r * Z := by linarith
      have hy0 : 0 ≤ Y + r * Z := (by positivity : (0 : ℝ) ≤ (c + (B + r)) * Z).trans hy
      have huc : 0 < 1 - u * c := by
        have b1 : c * Z ≤ Y + r * Z := le_trans (by nlinarith [mul_nonneg (add_nonneg hB r0) z0.le]) hy
        have b2 := mul_le_mul_of_nonneg_left b1 u0
        have : 0 < (1 - u * c) * Z := by linarith
        exact pos_of_mul_pos_left this z0.le
      have hD' : 1 - (A + u) * t = (1 - A * t) * (1 - u * c) := by linear_combination u * hcD
      refine ⟨hD' ▸ mul_pos hD huc, ?_⟩
      rw [hD', ← div_div, ← hc]
      have hE : 0 ≤ B + r := add_nonneg hB r0
      rw [show c / (1 - u * c) + (B + r) = (c + (B + r) * (1 - u * c)) / (1 - u * c) by
        rw [add_div, mul_div_cancel_right₀ _ huc.ne'],
        div_mul_eq_mul_div, div_le_iff₀ huc]
      have p1 := mul_nonneg (mul_nonneg (mul_nonneg u0 hc0) hE) z0.le
      have p2 := mul_nonneg (mul_nonneg (mul_nonneg u0 hE) huc.le) hy0
      nlinarith
  obtain ⟨hD, h⟩ := key L le_rfl
  have hmt := mul_le_mul_of_nonneg_right hm ht
  refine ⟨by linarith, le_trans (mul_le_mul_of_nonneg_right (add_le_add ?_ hR) (hZ L le_rfl).le) h⟩
  exact div_le_div_of_nonneg_left ht hD (by linarith)

/-- One site, from below. -/
lemma dn_one {i : ℕ} {t R m : ℝ} (hμ : 0 ≤ v * μ i) (hR : R ≤ v * ρ i) (hm : m ≤ v * μ i)
    (ht : 0 ≤ t) (hR0 : 0 ≤ R) (hZ : 0 < sZ ρ μ v i) (hZ' : 0 < sZ ρ μ v (i + 1))
    (hT : t * sZ ρ μ v i ≤ sY ρ μ v i) :
    m * (t + R) < 1 ∧ (t + R) / (1 - m * (t + R)) * sZ ρ μ v (i + 1) ≤ sY ρ μ v (i + 1) := by
  have h1 : (t + R) * sZ ρ μ v i ≤ sY ρ μ v (i + 1) := by
    rw [sY_succ]; have := mul_le_mul_of_nonneg_right hR hZ.le; linarith
  rw [sZ_succ] at hZ' ⊢
  generalize sZ ρ μ v i = Z at *
  generalize sY ρ μ v (i + 1) = Y at *
  generalize v * μ i = u at *
  have hy0 : 0 ≤ Y := (by positivity : (0 : ℝ) ≤ (t + R) * Z).trans h1
  have h2 := mul_le_mul_of_nonneg_left h1 hμ
  have h3 : m * (t + R) ≤ u * (t + R) := mul_le_mul_of_nonneg_right hm (by positivity)
  have h4 : 0 < 1 - u * (t + R) := by
    have : 0 < (1 - u * (t + R)) * Z := by linarith
    exact pos_of_mul_pos_left this hZ.le
  refine ⟨by linarith, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_right h3 hy0
  nlinarith

/-- A block of the harmonic sum between its midpoint and chord bounds. -/
lemma harm_bounds {x y : ℝ} (hx : 0 < x) {L : ℕ} (hL : 1 ≤ L) (hy : y = x + L - 1) :
    2 * L / (x + y) ≤ ∑ j ∈ range L, 1 / (x + j) ∧
      ∑ j ∈ range L, 1 / (x + j) ≤ L * (x + y) / (2 * (x * y)) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hy0 : 0 < y := by linarith
  have e : 2 * ∑ j ∈ range L, 1 / (x + j) = ∑ j ∈ range L, (1 / (x + j) + 1 / (y - j)) := by
    rw [sum_add_distrib, two_mul]; congr 1
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hy]; push_cast; congr 1; ring
  have hj : ∀ j ∈ range L, 4 / (x + y) ≤ 1 / (x + j) + 1 / (y - j) ∧
      1 / (x + j) + 1 / (y - j) ≤ (x + y) / (x * y) := fun j hj => by
    have h1 : (j : ℝ) + 1 ≤ L := by exact_mod_cast mem_range.1 hj
    have h0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have h2 : 0 < y - j := by linarith
    have h3 : 0 < x + j := by linarith
    have h4 : 1 / (x + j) + 1 / (y - j) = (x + y) / ((x + j) * (y - j)) := by field_simp; ring
    rw [h4]
    constructor
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg (x + j - (y - j))]
    · refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ y - x - j)]
  constructor
  · have := sum_le_sum fun j h => (hj j h).1
    rw [← e, sum_const, card_range, nsmul_eq_mul] at this
    rw [show 2 * (L : ℝ) / (x + y) = L * (4 / (x + y)) / 2 by ring]; linarith
  · have := sum_le_sum fun j h => (hj j h).2
    rw [← e, sum_const, card_range, nsmul_eq_mul] at this
    rw [show L * (x + y) / (2 * (x * y)) = L * ((x + y) / (x * y)) / 2 by field_simp]; linarith

/-- The same sum in the other direction. -/
lemma harm_bounds_rev {x y : ℝ} (hx : 0 < x) {L : ℕ} (hL : 1 ≤ L) (hy : y = x + L - 1) :
    2 * L / (x + y) ≤ ∑ j ∈ range L, 1 / (y - j) ∧
      ∑ j ∈ range L, 1 / (y - j) ≤ L * (x + y) / (2 * (x * y)) := by
  have : ∑ j ∈ range L, 1 / (y - j) = ∑ j ∈ range L, 1 / (x + j) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hy]; push_cast; congr 1; ring
  rw [this]; exact harm_bounds hx hL hy

lemma phRho_split {M i : ℕ} (hi : i < M) : phRho 1 M i = 1 / ((i : ℝ) + 1) + 1 / ((M : ℝ) - i) := by
  have : (0 : ℝ) < M - i := sub_pos.2 (by exact_mod_cast hi)
  rw [phRho, ite_eq_left rfl]; field_simp; ring

lemma phMu_split (M i : ℕ) : phMu 1 M i = 1 / ((i : ℝ) + 1) - 1 / ((M : ℝ) + 2 + i) := by
  rw [phMu, ite_eq_left rfl]; field_simp; ring

set_option linter.unusedSectionVars false

section
variable {a b M i L : ℕ} (haM : a ≤ M) (hMb : M ≤ b) (hL : 1 ≤ L) (hi : i + L ≤ a)
include haM hMb hL hi

lemma sum_rho_le : ∑ j ∈ range L, phRho 1 M (i + j) ≤
    L * (((i : ℝ) + 1) + (i + L)) / (2 * (((i : ℝ) + 1) * (i + L))) +
      L * (((a : ℝ) - i) + (a + 1 - (i + L))) / (2 * (((a : ℝ) - i) * (a + 1 - (i + L)))) := by
  have h1 : (i : ℝ) + L ≤ a := by exact_mod_cast hi
  have h2 : (a : ℝ) ≤ M := by exact_mod_cast haM
  have e1 := (harm_bounds (x := (i : ℝ) + 1) (y := i + L) (by positivity) hL (by ring)).2
  have e2 := (harm_bounds_rev (x := (a : ℝ) + 1 - (i + L)) (y := a - i) (by linarith) hL (by ring)).2
  rw [add_comm ((a : ℝ) + 1 - (i + L)), mul_comm ((a : ℝ) + 1 - (i + L))] at e2
  refine le_trans ?_ (add_le_add e1 e2)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj := mem_range.1 hj
  have hj' : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
  rw [phRho_split (by omega)]; push_cast
  refine add_le_add (le_of_eq (by congr 1; ring)) (one_div_le_one_div_of_le (by linarith) (by linarith))

lemma le_sum_rho : 2 * L / (((i : ℝ) + 1) + (i + L)) + 2 * L / (2 * ((b : ℝ) + 1) - (((i : ℝ) + 1) + (i + L)))
    ≤ ∑ j ∈ range L, phRho 1 M (i + j) := by
  have h1 : (i : ℝ) + L ≤ a := by exact_mod_cast hi
  have h2 : (a : ℝ) ≤ M := by exact_mod_cast haM
  have h3 : (M : ℝ) ≤ b := by exact_mod_cast hMb
  have e1 := (harm_bounds (x := (i : ℝ) + 1) (y := i + L) (by positivity) hL (by ring)).1
  have e2 := (harm_bounds_rev (x := (b : ℝ) + 1 - (i + L)) (y := b - i) (by linarith) hL (by ring)).1
  rw [show (b : ℝ) + 1 - (i + L) + (b - i) = 2 * ((b : ℝ) + 1) - (((i : ℝ) + 1) + (i + L)) by ring] at e2
  refine (add_le_add e1 e2).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj := mem_range.1 hj
  have hj' : (j : ℝ) + 1 ≤ L := by exact_mod_cast hj
  rw [phRho_split (by omega)]; push_cast
  refine add_le_add (le_of_eq (by congr 1; ring)) (one_div_le_one_div_of_le (by linarith) (by linarith))

lemma sum_mu_le : ∑ j ∈ range L, phMu 1 M (i + j) ≤
    L * (((i : ℝ) + 1) + (i + L)) / (2 * (((i : ℝ) + 1) * (i + L))) -
      2 * L / (2 * ((b : ℝ) + 1) + (((i : ℝ) + 1) + (i + L))) := by
  have h3 : (M : ℝ) ≤ b := by exact_mod_cast hMb
  have e1 := (harm_bounds (x := (i : ℝ) + 1) (y := i + L) (by positivity) hL (by ring)).2
  have e2 := (harm_bounds (x := (b : ℝ) + 2 + i) (y := b + 1 + (i + L)) (by positivity) hL (by ring)).1
  rw [show (b : ℝ) + 2 + i + (b + 1 + (i + L)) = 2 * ((b : ℝ) + 1) + (((i : ℝ) + 1) + (i + L)) by ring] at e2
  refine le_trans ?_ (sub_le_sub e1 e2)
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [phMu_split]; push_cast
  refine sub_le_sub (le_of_eq (by congr 1; ring)) (one_div_le_one_div_of_le (by positivity) (by linarith))

lemma le_sum_mu : 2 * L / (((i : ℝ) + 1) + (i + L)) -
      L * (2 * ((a : ℝ) + 1) + (((i : ℝ) + 1) + (i + L))) /
        (2 * (((a : ℝ) + (i + 2)) * ((a : ℝ) + 1 + (i + L)))) ≤ ∑ j ∈ range L, phMu 1 M (i + j) := by
  have h2 : (a : ℝ) ≤ M := by exact_mod_cast haM
  have e1 := (harm_bounds (x := (i : ℝ) + 1) (y := i + L) (by positivity) hL (by ring)).1
  have e2 := (harm_bounds (x := (a : ℝ) + (i + 2)) (y := a + 1 + (i + L)) (by positivity) hL (by ring)).2
  rw [show (a : ℝ) + (i + 2) + (a + 1 + (i + L)) = 2 * ((a : ℝ) + 1) + (((i : ℝ) + 1) + (i + L)) by ring] at e2
  refine (sub_le_sub e1 e2).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [phMu_split]; push_cast
  refine sub_le_sub (le_of_eq (by congr 1; ring)) (one_div_le_one_div_of_le (by positivity) (by linarith))

end

end SharpHalfGap

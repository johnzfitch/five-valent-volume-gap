/-
Helpers for `ThreeSpin.Intercept`, "A bound for moving triples": sequences of triples with `R₀ = o(s^{1/3})`.
-/
import ThreeSpin.InterceptMoving

namespace ThreeSpin

open Matrix Finset Module Module.End VolumeGap VolumeGap.PencilAux Filter Topology

/-- The hypotheses of Theorem 1.1 on the doubled spins `a` and the doubled weight `M`: the spins are positive, and they
do not all agree modulo one, or two are equal, or, in increasing order `A < B < C`, one of the four conditions of
part 2 holds, or the smallest spin is at most `20`. -/
def InTheoremOne (a : Fin 3 → ℕ) (M : ℤ) : Prop :=
  (∀ i, 1 ≤ a i) ∧ (((∃ i j, a i % 2 ≠ a j % 2) ∨ ∃ i j, i ≠ j ∧ a i = a j) ∨
    (∃ σ : Equiv.Perm (Fin 3), a (σ 0) < a (σ 1) ∧ a (σ 1) < a (σ 2) ∧ (∀ i j, a i % 2 = a j % 2) ∧
      (a (σ 2) ≤ a (σ 1) + 4 ∨ a (σ 0) ^ 2 ≤ 2 * a (σ 1) ∨ 3 * a (σ 1) ≤ a (σ 2) ∨
        (a (σ 0) : ℤ) + |M| ≤ (a (σ 2) : ℤ) - a (σ 1))) ∨ ∃ i, a i ≤ 40)

/-- `R₀ = A + B + C`. -/
noncomputable def rZero (a : Fin 3 → ℕ) : ℝ := ((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2

namespace Icpt

/-- Theorem 1.1. -/
lemma sharp_of_mem {a : Fin 3 → ℕ} {M : ℤ} (h : InTheoremOne a M) {μ : ℝ} (hμ : IsUzEigenvalue a M μ) (h0 : μ ≠ 0) :
    SharpLevel a M μ := by
  obtain ⟨ha, h | ⟨σ, h1, h2, h3, h4⟩ | h⟩ := h
  · exact three_spin_mixed_or_equal ha h hμ h0
  · refine SharpLevel.of_perm σ ?_
    rw [← isUzEigenvalue_perm a σ] at hμ
    exact three_spin_ordered (a := a ∘ σ) (fun i => ha _) h1 h2 (fun i j => h3 _ _) h4 hμ h0
  · exact three_spin_small' ha h hμ h0

lemma nu_le_of_sharp {a : Fin 3 → ℕ} {M : ℤ} {μ : ℝ} (h : SharpLevel a M μ) : slopeNu ≤ |μ| := by
  rcases h with h | h
  · exact h.2.ge
  · exact (slopeNu_lt.trans h).le

section Seq

variable {a : ℕ → Fin 3 → ℕ} {M : ℕ → ℤ} {S a₅ : ℕ → ℕ} {q : ℕ → ℝ}

/-- `R₀³ / s → 0`. -/
lemma cube_tendsto (ho : Tendsto (fun n => rZero (a n) / ((S n : ℝ) / 2) ^ (1 / 3 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => rZero (a n) ^ 3 / ((S n : ℝ) / 2)) atTop (𝓝 0) := by
  have h := ho.pow 3
  rw [zero_pow (by norm_num)] at h
  refine h.congr fun n => ?_
  have : (((S n : ℝ) / 2) ^ (1 / 3 : ℝ)) ^ 3 = (S n : ℝ) / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [div_pow, this]

/-- The bound along a sequence. -/
lemma seq_bound (ha : ∀ n i, 1 ≤ a n i) (hS : ∀ n, 1 ≤ S n) (hM : ∀ n, (a₅ n : ℤ) = S n - M n)
    (hq : ∀ n, IsLevel8T (S n) (a₅ n) (a n) (q n))
    (ho : Tendsto (fun n => rZero (a n) / ((S n : ℝ) / 2) ^ (1 / 3 : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ ν : ℝ, (∀ μ : ℝ, IsUzEigenvalue (a n) (M n) μ → μ ≠ 0 → ν ≤ |μ|) →
      8 * ν - 12 * (rZero (a n) ^ 3 / ((S n : ℝ) / 2)) ≤ |q n| / ((S n : ℝ) / 2) := by
  filter_upwards [(cube_tendsto ho).eventually (gt_mem_nhds one_pos)] with n hn ν hν
  have hs : (0 : ℝ) < (S n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ S n := by exact_mod_cast hS n
    linarith
  have hR : 3 / 2 ≤ rZero (a n) := by
    have h0 : (1 : ℝ) ≤ a n 0 := by exact_mod_cast ha n 0
    have h1 : (1 : ℝ) ≤ a n 1 := by exact_mod_cast ha n 1
    have h2 : (1 : ℝ) ≤ a n 2 := by exact_mod_cast ha n 2
    unfold rZero; push_cast; linarith
  rw [div_lt_one hs] at hn
  have h3 : rZero (a n) < (S n : ℝ) / 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hR) (sub_nonneg.2 hR)]
  have h4 : ((a n 0 + a n 1 + a n 2 : ℕ) : ℤ) < S n := by
    have : ((a n 0 + a n 1 + a n 2 : ℕ) : ℝ) < S n := by unfold rZero at h3; linarith
    exact_mod_cast this
  have h5 := weight_le (hM n) (hq n)
  have h6 := le_abs_self (M n)
  have h7 := moving_bound_aux (ha n) (hM n) (by omega) hν (hq n)
  rw [le_div_iff₀ hs]
  have h8 : rZero (a n) ^ 3 / ((S n : ℝ) / 2) * ((S n : ℝ) / 2) = rZero (a n) ^ 3 := div_mul_cancel₀ _ hs.ne'
  change 8 * ((S n : ℝ) / 2) * ν - 12 * rZero (a n) ^ 3 ≤ |q n| at h7
  nlinarith

theorem seq_eventually (ha : ∀ n, InTheoremOne (a n) (M n)) (hS : ∀ n, 1 ≤ S n) (hM : ∀ n, (a₅ n : ℤ) = S n - M n)
    (hq : ∀ n, IsLevel8T (S n) (a₅ n) (a n) (q n))
    (ho : Tendsto (fun n => rZero (a n) / ((S n : ℝ) / 2) ^ (1 / 3 : ℝ)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 8 * slopeNu - ε < |q n| / ((S n : ℝ) / 2) := by
  filter_upwards [seq_bound (fun n => (ha n).1) hS hM hq ho,
    (cube_tendsto ho).eventually (gt_mem_nhds (show 0 < ε / 12 by positivity))] with n h1 h2
  have := h1 slopeNu fun μ hμ h0 => nu_le_of_sharp (sharp_of_mem (ha n) hμ h0)
  linarith

theorem seq_liminf (ha : ∀ n, InTheoremOne (a n) (M n)) (hS : ∀ n, 1 ≤ S n) (hM : ∀ n, (a₅ n : ℤ) = S n - M n)
    (hq : ∀ n, IsLevel8T (S n) (a₅ n) (a n) (q n))
    (ho : Tendsto (fun n => rZero (a n) / ((S n : ℝ) / 2) ^ (1 / 3 : ℝ)) atTop (𝓝 0)) :
    ((8 * slopeNu : ℝ) : EReal) ≤ liminf (fun n => ((|q n| / ((S n : ℝ) / 2) : ℝ) : EReal)) atTop := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  have hz' : z < 8 * slopeNu := by exact_mod_cast hz
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [seq_eventually ha hS hM hq ho (sub_pos.2 hz')] with n hn
  have : z ≤ |q n| / ((S n : ℝ) / 2) := by linarith
  exact_mod_cast this

theorem seq_exceptional (ha : ∀ n, InTheoremOne (a n) (M n)) (hS : ∀ n, 1 ≤ S n) (hM : ∀ n, (a₅ n : ℤ) = S n - M n)
    (hq : ∀ n, IsLevel8T (S n) (a₅ n) (a n) (q n))
    (ho : Tendsto (fun n => rZero (a n) / ((S n : ℝ) / 2) ^ (1 / 3 : ℝ)) atTop (𝓝 0))
    (hlim : Tendsto (fun n => |q n| / ((S n : ℝ) / 2)) atTop (𝓝 (8 * slopeNu))) :
    ∀ᶠ n in atTop, RayExtremal (a n) (M n) := by
  set ε := √1.53 / 2 - slopeNu with hε
  have hε0 : 0 < ε := sub_pos.2 slopeNu_lt
  filter_upwards [seq_bound (fun n => (ha n).1) hS hM hq ho,
    (cube_tendsto ho).eventually (gt_mem_nhds (show 0 < ε / 12 by positivity)),
    hlim.eventually (gt_mem_nhds (show 8 * slopeNu < 8 * slopeNu + ε by linarith))] with n h1 h2 h3
  by_contra hcon
  have := h1 (√1.53 / 2) fun μ hμ h0 => by
    rcases sharp_of_mem (ha n) hμ h0 with h | h
    · exact absurd h.1 hcon
    · exact h.le
  linarith

end Seq

end Icpt

end ThreeSpin

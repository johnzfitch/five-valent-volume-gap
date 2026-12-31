/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 2, (3): the transfer represents the orthonormal
polynomials of `W ν` for every even positive weight `ν`. As in `SharpSlope/ExtTransfer.lean`.
-/
import LowerDegrees.EndsWeight

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope

variable {ν : ℤ → ℚ} {a b m : ℕ}

theorem betaV_eq' (ν : ℤ → ℚ) (b m a k i : ℕ) : betaV ν b m a (k + 1) i =
    ((rat (nodes a) (restWeightV ν b m (k + 1)) (b + 2 * (k + 1)) i / (b + 2 * (k + 1)) : ℚ) : ℝ) := by
  rw [betaV_eq]; unfold endsB; push_cast; rfl

theorem transferV_diag (hν : EvenW (nodes a) ν) (hab : a < b) (hpar : a % 2 = b % 2) {r : ℕ} (hr : r ≤ a) {y : ℤ}
    (hy : y ∈ nodes a) {k : ℕ} (hk : k < m) :
    ∑ i ∈ range (r + 1), transferV ν b m a r k i * onP (nodes b) (rayW b k) i y *
        onP (nodes a) (restWeightV ν b m k) (r - i) y =
      ∑ i ∈ range (r + 1), transferV ν b m a r (k + 1) i * onP (nodes b) (rayW b (k + 1)) i y *
        onP (nodes a) (restWeightV ν b m (k + 1)) (r - i) y := by
  have hb : 1 ≤ b := by omega
  have hA := quadStep_ray hb k
  have hB := quadStep_restV (m := m) hν hab hk
  rw [show (b : ℚ) + 2 * (k + 1 : ℕ) = b + 2 * (k + 1) by push_cast; ring] at hB
  have hyb := nodes_subset hab.le hpar hy
  have hs : (((b : ℚ) + 2 * (k + 1) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hA.spos.ne'
  have pA := fun i (hi : i ≤ r) => hA.pair (i := i) (by rw [card_nodes]; omega) hyb
    (stepA b (k + 1)) (stepA_eq b k)
  have pB := fun i (hi : i ≤ r) => hB.pair (i := i) (by rw [card_nodes]; omega) hy
    (betaV ν b m a (k + 1)) (betaV_eq' ν b m a k)
  have bb : ∀ i, 0 < betaV ν b m a (k + 1) i := fun i => by
    rw [betaV_eq]; exact (ends_ratio hν hab (k + 1) (k + 1)).pos i
  have hD : ∀ i, stepDV ν b m a r (k + 1) i = √(stepA b (k + 1) i) * √(betaV ν b m a (k + 1) (r + 1 - i)) :=
    fun i => Real.sqrt_mul (stepA_bounds hb k i).1.le _
  have hE : ∀ i, stepEV ν b m a r (k + 1) i =
      √(1 - stepA b (k + 1) i) * √(1 - betaV ν b m a (k + 1) (r + 1 - i)) :=
    fun i => Real.sqrt_mul (by linarith [(stepA_bounds hb k i).2]) _
  have hD0 : ∀ i, stepDV ν b m a r (k + 1) i ≠ 0 := fun i =>
    (Real.sqrt_pos.2 (mul_pos (stepA_bounds hb k i).1 (bb _))).ne'
  have ts : ∀ {i : ℕ}, i ≤ r → transferV ν b m a r (k + 1) i = stepDV ν b m a r (k + 1) (i + 1) *
      stepZ (stepDV ν b m a r (k + 1)) (stepEV ν b m a r (k + 1)) (transferV ν b m a r k) i -
      if i + 1 ≤ r then stepEV ν b m a r (k + 1) (i + 1) *
        stepZ (stepDV ν b m a r (k + 1)) (stepEV ν b m a r (k + 1)) (transferV ν b m a r k) (i + 1) else 0 :=
    fun hi => by rw [transferV]; exact ite_eq_left hi
  exact transfer_sum hs (fun i => √(stepA b (k + 1) i)) (fun i => √(1 - stepA b (k + 1) i))
    (fun i => √(betaV ν b m a (k + 1) i)) (fun i => √(1 - betaV ν b m a (k + 1) i))
    (fun i => onP (nodes b) (rayW b k) i y) (fun i => onS (nodes b) (rayW b (k + 1)) i y)
    (fun i => onP (nodes a) (restWeightV ν b m (k + 1)) i y)
    (fun i => onS (nodes a) (restWeightV ν b m k) i y)
    (stepZ (stepDV ν b m a r (k + 1)) (stepEV ν b m a r (k + 1)) (transferV ν b m a r k)) rfl rfl
    (fun i hi => (pA i hi).1) (fun i hi => (pA i hi).2) (fun i hi => (pB i hi).1)
    (fun i hi => (pB i hi).2) (transferV ν b m a r k) (transferV ν b m a r (k + 1))
    (by rw [stepZ_eq_zero (E := stepEV ν b m a r (k + 1)) (o := transferV ν b m a r k) hD0, hD]; simp)
    (fun i hi => by
      rw [stepZ_eq (E := stepEV ν b m a r (k + 1)) (o := transferV ν b m a r k) hD0, hD, hE,
        show r + 1 - (i + 1) = r - i by omega])
    (fun i hi => by
      rw [ts hi.le, ite_eq_left (by omega), hD, hE, show r + 1 - (i + 1) = r - i by omega])
    (by rw [ts le_rfl, ite_eq_right (by omega), hD, Nat.sub_self]; ring)

theorem ends_represents (hν : EvenW (nodes a) ν) (hab : a < b) (hpar : a % 2 = b % 2) (m : ℕ) :
    ∀ r ≤ a, ∀ y ∈ nodes a, orthoOP (nodes a) (fun s => rayW b m s * ν s) r y =
    ∑ i ∈ range (r + 1), √((b : ℝ) + 1) * transferV ν b m a r m i * orthoOP (nodes b) (rayW b m) i y *
      orthoOP (nodes a) ν (r - i) y := by
  intro r hr y hy
  have h : ∀ k ≤ m, ∑ i ∈ range (r + 1), transferV ν b m a r 0 i * onP (nodes b) (rayW b 0) i y *
        onP (nodes a) (restWeightV ν b m 0) (r - i) y =
      ∑ i ∈ range (r + 1), transferV ν b m a r k i * onP (nodes b) (rayW b k) i y *
        onP (nodes a) (restWeightV ν b m k) (r - i) y := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [ih (by omega), transferV_diag hν hab hpar hr hy hk]
  have h0 : ∑ i ∈ range (r + 1), transferV ν b m a r 0 i * onP (nodes b) (rayW b 0) i y *
      onP (nodes a) (restWeightV ν b m 0) (r - i) y =
      1 / √((b : ℝ) + 1) * onP (nodes a) (fun x => rayW b m x * ν x) r y := by
    rw [sum_eq_single 0]
    · rw [opPoly_congr (W := restWeightV ν b m 0) (W' := fun x => rayW b m x * ν x)
        (fun x _ => by
          unfold restWeightV rayW
          rw [mul_comm, show Ioc 0 m = Icc 1 m by ext; simp [Nat.lt_iff_add_one_le]])]
      have : normOP (nodes b) (rayW b 0) 0 = b + 1 := by
        simp [normOP, monicOP, rayW, card_nodes]
      rw [Nat.sub_zero, onP.eq_def (nodes b), this]
      simp [transferV, monicOP]
    · intro i _ hi; simp [transferV, hi]
    · intro h; simp at h
  have h1 := h m le_rfl
  rw [h0] at h1
  have hq : (0 : ℝ) < √((b : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h2 : onP (nodes a) (fun x => rayW b m x * ν x) r y = √((b : ℝ) + 1) *
      ∑ i ∈ range (r + 1), transferV ν b m a r m i * onP (nodes b) (rayW b m) i y *
        onP (nodes a) (restWeightV ν b m m) (r - i) y := by
    rw [← h1]; field_simp
  change onP (nodes a) (fun x => rayW b m x * ν x) r y = _
  rw [h2, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [opPoly_congr (N := nodes a) (W := restWeightV ν b m m) (W' := ν) (fun x _ => restWeightV_self x) y (r - i)]
  change _ = √((b : ℝ) + 1) * transferV ν b m a r m i * onP (nodes b) (rayW b m) i y * onP (nodes a) ν (r - i) y
  ring

end LowerDegrees

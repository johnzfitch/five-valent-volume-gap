/-
The transform, part 4: the orbits `z k s = ∑ sⁿ/n! u (k + n)` of a chain of the skew operator `S`: `d/ds z k = z (k + 1) = S (z k)`, and the norm does not change.
-/
import WaveTransform.TransformOmega

namespace WaveTransform.Omega

open Set Filter Topology

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {G : Submodule ℝ (X × Y)}
  {N : Submodule ℝ (WithLp 2 (X × Y))} {D b : ℝ} {u : ℤ → WithLp 2 (X × Y)}

theorem sk_iff {h k : WithLp 2 (X × Y)} : Sk G h k ↔ (h, flip k) ∈ graphOm G := Iff.rfl

theorem cont_flip : Continuous (flip : WithLp 2 (X × Y) → WithLp 2 (X × Y)) := by
  have : LipschitzWith 1 (flip : WithLp 2 (X × Y) → WithLp 2 (X × Y)) := by
    refine LipschitzWith.of_dist_le_mul fun a c => ?_
    have : flip a - flip c = flip (a - c) := by
      unfold flip
      rw [← WithLp.toLp_sub]
      congr 1
      exact Prod.ext rfl (by simp; abel)
    rw [dist_eq_norm, dist_eq_norm, this, norm_flip]; simp
  exact this.continuous

theorem Sk.lim (hG : IsClosed (G : Set (X × Y))) {h k : ℕ → WithLp 2 (X × Y)} {h₀ k₀ : WithLp 2 (X × Y)} (a : ∀ n, Sk G (h n) (k n))
    (hh : Tendsto h atTop (𝓝 h₀)) (hk : Tendsto k atTop (𝓝 k₀)) : Sk G h₀ k₀ :=
  sk_iff.2 ((isClosed_graphOm hG).mem_of_tendsto (hh.prodMk_nhds ((cont_flip.tendsto _).comp hk)) (.of_forall fun n => sk_iff.1 (a n)))

theorem Sk.zero : Sk G 0 0 := ⟨by simpa using (Prod.mk_zero_zero (M := X) (N := Y)) ▸ G.zero_mem, fun x _ => by simp⟩

noncomputable def orb (u : ℤ → WithLp 2 (X × Y)) (k : ℤ) (s : ℝ) : WithLp 2 (X × Y) := ∑' n : ℕ, (s ^ n / n.factorial) • u (k + n)

theorem Chain.term (H : Chain G N D b u) (k : ℤ) (n : ℕ) : ‖u (k + n)‖ ≤ D * b ^ k.natAbs * b ^ n := by
  refine (H.le _).trans ?_
  rw [mul_assoc, ← pow_add]
  have := H.D0
  have := H.b1
  gcongr
  omega

theorem Chain.bd (H : Chain G N D b u) (k : ℤ) (s : ℝ) (n : ℕ) : ‖(s ^ n / n.factorial) • u (k + n)‖ ≤ D * b ^ k.natAbs * ((|s| * b) ^ n / n.factorial) := by
  rw [norm_smul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_natCast]
  calc _ ≤ |s| ^ n / n.factorial * (D * b ^ k.natAbs * b ^ n) := by gcongr; exact H.term k n
    _ = _ := by rw [mul_pow]; ring

theorem Chain.summable [CompleteSpace X] [CompleteSpace Y] (H : Chain G N D b u) (k : ℤ) (s : ℝ) : Summable fun n : ℕ => (s ^ n / n.factorial) • u (k + n) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left _) (H.bd k s)

section
variable [CompleteSpace X] [CompleteSpace Y]

theorem Chain.orb_zero (_ : Chain G N D b u) (k : ℤ) : orb u k 0 = u k := by
  unfold orb
  rw [tsum_eq_single 0 fun n hn => by simp [hn]]
  simp

theorem Chain.orb_mem (H : Chain G N D b u) (hN : IsClosed (N : Set (WithLp 2 (X × Y)))) (k : ℤ) (s : ℝ) : orb u k s ∈ N :=
  hN.mem_of_tendsto (H.summable k s).hasSum.tendsto_sum_nat (.of_forall fun n => N.sum_mem fun i _ => N.smul_mem _ (H.mem _))

theorem Chain.orb_sk (H : Chain G N D b u) (hG : IsClosed (G : Set (X × Y))) (k : ℤ) (s : ℝ) : Sk G (orb u k s) (orb u (k + 1) s) := by
  refine Sk.lim hG (fun n => ?_) (H.summable k s).hasSum.tendsto_sum_nat (H.summable (k + 1) s).hasSum.tendsto_sum_nat
  induction n with
  | zero => simpa using Sk.zero
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine ih.add ?_
    have := (H.sk (k + n)).smul (s ^ n / n.factorial)
    rwa [show k + n + 1 = k + 1 + (n : ℤ) by ring] at this

theorem Chain.orb_deriv (H : Chain G N D b u) (k : ℤ) (s : ℝ) : HasDerivAt (orb u k) (orb u (k + 1) s) s := by
  set M := |s| + 1
  have hM : 0 ≤ M := by positivity
  have hD := H.D0
  have hb := H.b1
  have e : ∀ (n : ℕ) (y : ℝ), HasDerivAt (fun s : ℝ => (s ^ n / n.factorial) • u (k + n)) ((n * y ^ (n - 1) / n.factorial) • u (k + n)) y := fun n y =>
    ((hasDerivAt_pow n y).div_const _).smul_const _
  have b1 : ∀ (n : ℕ) (y : ℝ), ((((n + 1 : ℕ) : ℝ) * y ^ (n + 1 - 1) / (n + 1).factorial) • u (k + (n + 1 : ℕ))) = (y ^ n / n.factorial) • u (k + 1 + n) := by
    intro n y
    have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_div_mul_left _ _ h1]
    congr 2
    push_cast; ring
  let B : ℕ → ℝ := fun n => Nat.casesOn n 0 fun n => D * b ^ (k + 1).natAbs * ((M * b) ^ n / n.factorial)
  have hB : Summable B := (summable_nat_add_iff 1).1 ((Real.summable_pow_div_factorial _).mul_left _)
  have key := hasDerivAt_tsum_of_isPreconnected hB Metric.isOpen_ball (convex_ball (0 : ℝ) M).isPreconnected (fun n y _ => e n y) (fun n y hy => ?_)
    (show (0 : ℝ) ∈ Metric.ball (0 : ℝ) M from Metric.mem_ball_self (by positivity)) (H.summable k 0) (show s ∈ Metric.ball (0 : ℝ) M by simp [M])
  · have hs : Summable fun n : ℕ => (n * s ^ (n - 1) / n.factorial) • u (k + n) := by
      refine (summable_nat_add_iff 1).1 ?_
      simp only [b1]
      exact H.summable (k + 1) s
    rw [hs.tsum_eq_zero_add] at key
    simp only [b1] at key
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_smul, zero_add] at key
    exact key
  · cases n with
    | zero => simp [B]
    | succ n =>
      rw [b1]
      refine (H.bd (k + 1) y n).trans ?_
      have : |y| ≤ M := by simpa using (mem_ball_zero_iff.1 hy).le
      dsimp only [B]
      gcongr

theorem Chain.orb_norm (H : Chain G N D b u) (hG : IsClosed (G : Set (X × Y))) (k : ℤ) (s : ℝ) : ‖orb u k s‖ ≤ D * b ^ k.natAbs := by
  have hd : ∀ s, HasDerivAt (fun s => ‖orb u k s‖ ^ 2) 0 s := fun s => by
    have := (H.orb_deriv k s).norm_sq
    have e := (H.orb_sk hG k s).skew (H.orb_sk hG k s)
    rw [real_inner_comm] at e
    rwa [show inner ℝ (orb u k s) (orb u (k + 1) s) = 0 by linarith, mul_zero] at this
  have c := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
  simp only [H.orb_zero] at c
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 c]
  exact H.le k

end

end WaveTransform.Omega

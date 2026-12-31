/-
"A Uniform Volume Gap at Equal Weights", Lemma 2.2: the sum of `(h² - d²)^{-1/2}` over the levels of `d`
is at most `π`, and the potential on the levels with increments `1 / g₀`.
-/
import UniformGap.MultiplierLattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace UniformGap

open Finset

/-- One unit interval: `(h² - d²)^{-1/2} ≤ arcsin ((d + 1/2)/h) - arcsin ((d - 1/2)/h)`, in the form
used below. -/
lemma inv_le_arcsin_sub {h d g : ℝ} (hh : 0 < h) (h1 : -h ≤ d - 1 / 2) (h2 : d + 1 / 2 ≤ h)
    (hg : 0 < g) (hgd : h ^ 2 - d ^ 2 ≤ g ^ 2) :
    1 / g ≤ Real.arcsin ((d + 1 / 2) / h) - Real.arcsin ((d - 1 / 2) / h) := by
  set θ := Real.arcsin ((d + 1 / 2) / h)
  set φ := Real.arcsin ((d - 1 / 2) / h)
  have s1 : Real.sin θ = (d + 1 / 2) / h :=
    Real.sin_arcsin (by rw [le_div_iff₀ hh]; linarith) (by rw [div_le_iff₀ hh]; linarith)
  have s2 : Real.sin φ = (d - 1 / 2) / h :=
    Real.sin_arcsin (by rw [le_div_iff₀ hh]; linarith) (by rw [div_le_iff₀ hh]; linarith)
  have hle : φ ≤ θ := Real.monotone_arcsin (by gcongr; linarith)
  have b1 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have b2 : -(Real.pi / 2) ≤ φ := Real.neg_pi_div_two_le_arcsin _
  have b3 : φ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have b4 : -(Real.pi / 2) ≤ θ := Real.neg_pi_div_two_le_arcsin _
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (θ + φ) / 2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (θ - φ) / 2 := ⟨_, rfl⟩
  have t1 : θ = μ + δ := by linarith
  have t2 : φ = μ - δ := by linarith
  have hδ0 : 0 ≤ δ := by linarith
  have hsin : Real.sin δ ≤ δ := Real.sin_le hδ0
  have hcos : 0 ≤ Real.cos μ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [t1, Real.sin_add] at s1
  rw [t2, Real.sin_sub] at s2
  rw [eq_div_iff hh.ne'] at s1 s2
  have p1 : 2 * h * (Real.cos μ * Real.sin δ) = 1 := by linear_combination s1 - s2
  have p2 : h * (Real.sin μ * Real.cos δ) = d := by linear_combination (s1 + s2) / 2
  have q1 := Real.sin_sq_add_cos_sq μ
  have q2 := Real.sin_sq_add_cos_sq δ
  have hb : (h * Real.cos μ) ^ 2 ≤ g ^ 2 := by
    refine le_trans ?_ hgd
    have : h ^ 2 - d ^ 2 - (h * Real.cos μ) ^ 2 = h ^ 2 * (Real.sin μ * Real.sin δ) ^ 2 := by
      rw [← p2]
      linear_combination (-h ^ 2) * q1 - h ^ 2 * Real.sin μ ^ 2 * q2
    nlinarith [mul_nonneg (sq_nonneg h) (sq_nonneg (Real.sin μ * Real.sin δ))]
  have hb' : h * Real.cos μ ≤ g := le_of_sq_le_sq hb hg.le
  have hsin0 : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
  rw [div_le_iff₀ hg]
  calc (1 : ℝ) = 2 * Real.sin δ * (h * Real.cos μ) := by linarith
    _ ≤ 2 * δ * g := by gcongr
    _ = _ := by rw [t1, t2]; ring

variable (c : Spins)

/-- The increment `1 / g₀(d)` at the level `d = n - J`. -/
noncomputable def lev (n : ℕ) : ℝ := 1 / c.gD (n - c.J)

lemma J_nonneg : 0 ≤ c.J := by unfold Spins.J; positivity

lemma lev_nonneg {n : ℕ} (hn : n ≤ c.S) : 0 ≤ lev c n := by
  have h : (n : ℝ) ≤ c.S := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact (one_div_pos.2 (gD_pos (by linarith) (by unfold Spins.J; linarith))).le

lemma sum_lev_le : ∑ n ∈ range (c.S + 1), lev c n ≤ Real.pi := by
  have hJ := J_nonneg c
  have hh : 0 < c.h := by unfold Spins.h; linarith
  have hS : (c.S : ℝ) = 2 * c.J := by unfold Spins.J; ring
  have key : ∀ n ∈ range (c.S + 1), lev c n ≤
      Real.arcsin (((n + 1 : ℕ) - c.h) / c.h) - Real.arcsin (((n : ℕ) - c.h) / c.h) := by
    intro n hn
    have h : (n : ℝ) ≤ c.S := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hn)
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have := inv_le_arcsin_sub (h := c.h) (d := n - c.J) (g := c.gD (n - c.J)) hh
      (by unfold Spins.h; linarith) (by unfold Spins.h; linarith)
      (gD_pos (by linarith) (by linarith)) (gD_sq_ge (by linarith) (by linarith))
    unfold lev
    convert this using 4 <;> · unfold Spins.h; push_cast; ring
  refine (sum_le_sum key).trans ?_
  rw [sum_range_sub (fun n : ℕ => Real.arcsin (((n : ℕ) - c.h) / c.h))]
  have e1 : (((c.S + 1 : ℕ) : ℝ) - c.h) / c.h = 1 := by
    rw [div_eq_one_iff_eq hh.ne']; push_cast; rw [hS]; unfold Spins.h; ring
  have e2 : (((0 : ℕ) : ℝ) - c.h) / c.h = -1 := by
    rw [Nat.cast_zero, zero_sub, neg_div, div_self hh.ne']
  rw [e1, e2, Real.arcsin_one, Real.arcsin_neg_one]
  linarith

/-- **The potential of Lemma 2.2** on the levels `n = d + J = 0, …, 2J`, centred: the increment across a
step whose output level `n` has the parity `ε` is `1 / g₀(d)`. -/
lemma exists_potential (ε : ℕ) : ∃ g : ℕ → ℝ, (∀ n ≤ c.S, |g n| ≤ Real.pi) ∧
    ∀ n, n % 2 = ε → g (n + 1) - g n = lev c n ∧ ∀ m, n = m + 1 → g n - g m = lev c n := by
  set ω : ℕ → ℝ := fun j => if j % 2 = ε then lev c j else lev c (j + 1)
  have h0 : ∀ j ∈ range c.S, 0 ≤ ω j := fun j hj => by
    have := mem_range.1 hj
    dsimp only [ω]; split_ifs <;> exact lev_nonneg c (by omega)
  have h1 : ∀ j ∈ range c.S, ω j ≤ lev c j + lev c (j + 1) := fun j hj => by
    have := mem_range.1 hj
    have := lev_nonneg c (n := j) (by omega)
    have := lev_nonneg c (n := j + 1) (by omega)
    dsimp only [ω]; split_ifs <;> linarith
  have h2 : ∑ j ∈ range c.S, ω j ≤ 2 * Real.pi := by
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib]
    have e1 := sum_range_succ (lev c) c.S
    have e2 := sum_range_succ' (lev c) c.S
    have := sum_lev_le c
    have := lev_nonneg c (n := 0) (by omega)
    have := lev_nonneg c (n := c.S) le_rfl
    linarith
  refine ⟨fun n => ∑ j ∈ range n, ω j - Real.pi, fun n hn => ?_, fun n hn => ⟨?_, ?_⟩⟩
  · have hs : range n ⊆ range c.S := range_subset_range.2 hn
    have a1 : 0 ≤ ∑ j ∈ range n, ω j := sum_nonneg fun j hj => h0 j (hs hj)
    have a2 : ∑ j ∈ range n, ω j ≤ ∑ j ∈ range c.S, ω j :=
      sum_le_sum_of_subset_of_nonneg hs fun j hj _ => h0 j hj
    rw [abs_le]; constructor <;> linarith
  · have : ω n = lev c n := ite_eq_left hn
    dsimp only; rw [sum_range_succ, this]; ring
  · rintro m rfl
    have : ω m = lev c (m + 1) := ite_eq_right (by omega)
    dsimp only; rw [sum_range_succ, this]; ring

end UniformGap

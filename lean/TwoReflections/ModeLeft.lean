/-
"Two Reflections at Fixed Common Spin", the quasi-mode on the left: the joint eigenfunction of the left problem satisfies the equation of the grid for an
infinite length.
-/
import TwoReflections.ModeSize
import TwoReflections.ModeGrid

namespace TwoReflections.Mode

open Real

/-- The second label `t`. -/
noncomputable def tv (S : ℕ) (k : ℤ) : ℝ := k + ((S % 2 : ℕ) : ℝ) / 2

/-- The left solution in the gauge of the grid, as a function of the site `(i, k)`. -/
noncomputable def lat (S a dn : ℕ) (g : Left.Fun) (i k : ℤ) : ℂ := (√(gsq S a dn i (tv S k)) : ℝ) * g i k

/-- The amplitudes of the left end; the index is the diagonal plus one. -/
noncomputable def leftAmp (S a dn : ℕ) (g : Left.Fun) (j : ℕ) (N : ℝ) : ℂ :=
  if j = 0 ∨ j = S + 2 then 0 else lat S a dn g (round (N - 1 / 2 + ((j : ℝ) - 1 - S / 2) / 2)) (round (N - 1 / 2 - ((j : ℝ) - 1 - S / 2) / 2 - ((S % 2 : ℕ) : ℝ) / 2))

section

variable {S a dn R : ℕ} {g : Left.Fun} {i k : ℤ} {x : ℂ}

lemma leftAmp_zero (N : ℝ) : leftAmp S a dn g 0 N = 0 := by simp [leftAmp]
lemma leftAmp_top (N : ℝ) : leftAmp S a dn g (S + 2) N = 0 := by simp [leftAmp]

/-- The value at a site. -/
lemma leftAmp_eq {j : ℕ} {N : ℝ} (h1 : (i : ℝ) = N - 1 / 2 + ((j : ℝ) - 1 - S / 2) / 2) (h2 : tv S k = N - 1 / 2 - ((j : ℝ) - 1 - S / 2) / 2)
    (h : j = 0 ∨ j = S + 2 → g i k = 0) : leftAmp S a dn g j N = lat S a dn g i k := by
  unfold leftAmp
  split_ifs with hj
  · rw [lat, h hj, mul_zero]
  · rw [← h1, round_intCast, show N - 1 / 2 - ((j : ℝ) - 1 - S / 2) / 2 - ((S % 2 : ℕ) : ℝ) / 2 = k by rw [← h2, tv]; ring, round_intCast]

lemma onGrid_real (h : Left.OnGrid S (-a) dn i k) : (a : ℝ) ≤ i ∧ (dn : ℝ) / 2 ≤ tv S k ∧ (S : ℝ) / 2 ≤ i + tv S k ∧ |(i : ℝ) - tv S k| ≤ S / 2 := by
  unfold tv
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [abs_neg, Nat.abs_cast] at h1
  rw [Nat.abs_cast] at h2
  rw [abs_le] at h3
  obtain ⟨h3, h3'⟩ := h3
  rw [show (S : ℤ) % 2 = ((S % 2 : ℕ) : ℤ) by push_cast; rfl] at h2 h3 h3' h4
  generalize S % 2 = e at *
  have e2 := (Int.cast_le (R := ℝ)).2 h2
  have e3 := (Int.cast_le (R := ℝ)).2 h3
  have e4 := (Int.cast_le (R := ℝ)).2 h3'
  have e5 := (Int.cast_le (R := ℝ)).2 h4
  push_cast at e2 e3 e4 e5
  refine ⟨by exact_mod_cast h1, ?_, ?_, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

/-- One link: `W = Γ' g'` at the neighbour. Either the neighbour is a site or both sides vanish. -/
lemma lat_up {c L U : ℝ} {G G' : ℝ} {g' : ℂ} (h : g' ≠ 0 → 1 ≤ L ∧ 0 < L - c ∧ 0 < L + c ∧ (S : ℝ) / 2 + 1 ≤ U ∧ G' = rho c L U (S / 2) * G ∧ 0 ≤ G) :
    ((U / 2 * om c L (S / 2) U : ℝ) : ℂ) * ((√G' : ℝ) * g') = (((L + c) * (U + S / 2 + 1) / (2 * L - 1) : ℝ) : ℂ) * ((√G : ℝ) * g') := by
  rcases eq_or_ne g' 0 with h0 | h0
  · simp [h0]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h h0
  have hG' : 0 ≤ G' := by
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    rw [h5]; refine mul_nonneg ?_ h6
    unfold rho
    have a1 : 0 < U := by linarith
    have a2 : 0 < U - S / 2 := by linarith
    have a3 : 0 < 2 * L - 1 := by linarith
    positivity
  have := (gauge_link (G := √G) (G' := √G') h1 h2 h3 (by positivity) h4 (sqrt_nonneg _) (sqrt_nonneg _) (by rw [sq_sqrt hG', sq_sqrt h6, h5])).1
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, this]

lemma lat_down {c L U : ℝ} {G G' : ℝ} {g' : ℂ} (h : g' ≠ 0 → 1 ≤ L ∧ 0 < L - c ∧ 0 < L + c ∧ (S : ℝ) / 2 + 1 ≤ U ∧ G = rho c L U (S / 2) * G' ∧ 0 ≤ G') :
    (((U + 1) / 2 * om c L (S / 2) U : ℝ) : ℂ) * ((√G' : ℝ) * g') = (((L - c) * (U - S / 2) / (2 * L + 1) : ℝ) : ℂ) * ((√G : ℝ) * g') := by
  rcases eq_or_ne g' 0 with h0 | h0
  · simp [h0]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h h0
  have hG : 0 ≤ G := by
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    rw [h5]; refine mul_nonneg ?_ h6
    unfold rho
    have a1 : 0 < U := by linarith
    have a2 : 0 < U - S / 2 := by linarith
    have a3 : 0 < 2 * L - 1 := by linarith
    positivity
  have := (gauge_link (G := √G') (G' := √G) h1 h2 h3 (by positivity) h4 (sqrt_nonneg _) (sqrt_nonneg _) (by rw [sq_sqrt hG, sq_sqrt h6, h5])).2
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, this]

lemma tv_up (S : ℕ) (k : ℤ) : tv S (k + 1) = tv S k + 1 := by unfold tv; push_cast; ring
lemma tv_down (S : ℕ) (k : ℤ) : tv S (k - 1) = tv S k - 1 := by unfold tv; push_cast; ring

/-- **The left equation.** -/
theorem left_eq (h : Left.IsLeft S (-a) dn R x g) (hon : Left.OnGrid S (-a) dn i k) {n : ℕ} {N : ℝ} (hN : N = ((i : ℝ) + tv S k + 1) / 2)
    (hn : (n : ℝ) = S / 2 + (i - tv S k)) :
    ((n : ℂ) + 1) * (((N * om (-a) (i + 1) (S / 2) (2 * N) : ℝ) : ℂ) * lat S a dn g (i + 1) k -
        ((N * om (dn / 2) (tv S k) (S / 2) (2 * N - 1) : ℝ) : ℂ) * lat S a dn g i (k - 1)) -
      ((S : ℂ) - n + 1) * (((N * om (-a) i (S / 2) (2 * N - 1) : ℝ) : ℂ) * lat S a dn g (i - 1) k -
        ((N * om (dn / 2) (tv S k + 1) (S / 2) (2 * N) : ℝ) : ℂ) * lat S a dn g i (k + 1)) = -(R * x * lat S a dn g i k) := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  obtain ⟨o1, o2, o3, o4⟩ := onGrid_real hon
  have hsupp : ∀ i k, g i k ≠ 0 → Left.OnGrid S (-a) dn i k := fun i k hg => by
    by_contra h1; exact hg (h.support i k h1)
  have E := lat_up (S := S) (c := -a) (L := i + 1) (U := 2 * N) (G := gsq S a dn i (tv S k)) (G' := gsq S a dn (i + 1) (tv S k)) (g' := g (i + 1) k)
    fun _ => ⟨by linarith, by linarith, by linarith, by linarith, by rw [gsq_left o1 o2 o3, hN]; congr 2; ring, (gsq_pos o1 o2 o3).le⟩
  have No := lat_up (S := S) (c := dn / 2) (L := tv S k + 1) (U := 2 * N) (G := gsq S a dn i (tv S k)) (G' := gsq S a dn i (tv S k + 1)) (g' := g i (k + 1))
    fun _ => ⟨by linarith, by linarith, by linarith, by linarith, by rw [gsq_right o1 o2 o3, hN]; congr 2; ring, (gsq_pos o1 o2 o3).le⟩
  have W := lat_down (S := S) (c := -a) (L := i) (U := 2 * N - 1) (G := gsq S a dn i (tv S k)) (G' := gsq S a dn (i - 1) (tv S k)) (g' := g (i - 1) k)
    fun hg => by
      obtain ⟨p1, p2, p3, p4⟩ := onGrid_real (hsupp _ _ hg)
      push_cast at p1 p2 p3 p4
      have := gsq_left p1 p2 p3
      rw [sub_add_cancel] at this
      exact ⟨by linarith, by linarith, by linarith, by linarith, by rw [this, hN]; congr 2; ring, (gsq_pos p1 p2 p3).le⟩
  have So := lat_down (S := S) (c := dn / 2) (L := tv S k) (U := 2 * N - 1) (G := gsq S a dn i (tv S k)) (G' := gsq S a dn i (tv S k - 1)) (g' := g i (k - 1))
    fun hg => by
      obtain ⟨p1, p2, p3, p4⟩ := onGrid_real (hsupp _ _ hg)
      rw [tv_down] at p2 p3 p4
      have := gsq_right p1 p2 p3
      rw [sub_add_cancel] at this
      exact ⟨by linarith, by linarith, by linarith, by linarith, by rw [this, hN]; congr 2; ring, (gsq_pos p1 p2 p3).le⟩
  have M := h.eqM i k hon
  unfold Left.opM Left.mW Left.mE Left.mS Left.mN at M
  have ht : Left.off S + (k : ℂ) = (tv S k : ℂ) := by unfold Left.off tv; push_cast; ring
  rw [ht] at M
  have hnC : (n : ℂ) = S / 2 + (i - (tv S k : ℂ)) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hn
    push_cast at this; exact this
  have hNC : (N : ℂ) = ((i : ℂ) + tv S k + 1) / 2 := by rw [hN]; push_cast; ring
  unfold lat
  rw [tv_up, tv_down]
  rw [show (((i + 1 : ℤ)) : ℝ) = i + 1 by push_cast; ring, show (((i - 1 : ℤ)) : ℝ) = i - 1 by push_cast; ring]
  rw [show 2 * N / 2 = N by ring] at E No
  rw [show (2 * N - 1 + 1) / 2 = N by ring] at W So
  rw [E, No, W, So]
  have q1 : (2 : ℂ) * i + 1 ≠ 0 := by
    have : (2 : ℝ) * i + 1 ≠ 0 := by linarith
    exact_mod_cast this
  have q2 : (2 : ℂ) * tv S k + 1 ≠ 0 := by
    have : (2 : ℝ) * tv S k + 1 ≠ 0 := by linarith
    exact_mod_cast this
  have q3 : (2 : ℂ) * (i + 1) - 1 ≠ 0 := by convert q1 using 1; ring
  have q4 : (2 : ℂ) * (tv S k + 1) - 1 ≠ 0 := by convert q2 using 1; ring
  rw [hnC]
  push_cast at M ⊢
  rw [hNC]
  generalize (√(gsq S a dn i (tv S k)) : ℂ) = Γ at *
  generalize (tv S k : ℂ) = t at *
  rw [show (2 : ℂ) * (i + 1) - 1 = 2 * i + 1 by ring, show (2 : ℂ) * (t + 1) - 1 = 2 * t + 1 by ring]
  rw [show (2 : ℂ) * (((i : ℂ) + t + 1) / 2) = i + t + 1 by ring]
  linear_combination (-Γ) * M

end

end TwoReflections.Mode

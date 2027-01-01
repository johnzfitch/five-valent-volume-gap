/-
"Two Reflections at Fixed Common Spin", the high end, `J = r`: the waves of the explicit solution, uniformly in `0 < p ≤ 1` and with all derivatives (`CAP.md`, Sections 3 and 4).
-/
import TwoReflections.RightClass
import TwoReflections.RightExpand
import TwoReflections.RightBase

namespace TwoReflections.Right.Ode

open Complex Set Filter Topology Sph

variable {S : ℕ} {k : ℝ}

theorem baseSol (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ S = 1) (p : ℝ) :
    BaseSol S k p (fun j => mono k p j (S - j)) (fun j => monoT k p j (S - j)) := by
  refine ⟨fun j _ t _ => hasDerivAt_mono k p j _ t, fun j i hj t ht => ?_, fun j i hj t ht => ?_⟩
  · have h := mono_first (k := k) p (j := j) (i := i) (by rw [hj]; exact hk) ht
    rw [show S - (j + 1) = i by omega, show S - j = i + 1 by omega, h]
    rcases j with _ | j
    · simp
    · rw [show S - (j + 1 - 1) = i + 2 by omega]
  · have h := mono_second (k := k) p (j := j) (i := i) (by rw [hj]; exact hk) ht
    rw [show S - (j + 1) = i by omega, show S - j = i + 1 by omega, h]
    rcases i with _ | i
    · simp
    · rw [show S - (j + 2) = i + 1 - 1 by omega]

/-- The wave in the component `j`. -/
noncomputable def wv (S : ℕ) (α β : ℝ → ℂ) (j : ℕ) (p t : ℝ) : ℂ :=
  if j = 0 then α p * cexp ((-1 : ℝ) * (I * p * t)) else if j = S then β p * cexp ((1 : ℝ) * (I * p * t)) else 0

theorem hasDerivAt_exp_wave (e p t : ℝ) : HasDerivAt (fun t : ℝ => cexp (e * (I * p * t))) (e * (I * p) * cexp (e * (I * p * t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => (e * (I * p * t) : ℂ)) (e * (I * p)) t := by simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (I * p : ℂ)).const_mul (e : ℂ)
  exact h1.cexp.congr_deriv (mul_comm _ _)

theorem base_first (hS : 1 ≤ S) (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ S = 1) :
    ∃ α β : ℝ → ℂ, ∃ K, (∀ p ∈ Ioc (0 : ℝ) 1, ‖α p‖ ≤ K) ∧ (∀ p ∈ Ioc (0 : ℝ) 1, ‖β p‖ ≤ K) ∧ ∀ j ≤ S, Cl (1 / 2) 0 (fun p t => mono k p j (S - j) t - wv S α β j p t) := by
  choose B hB0 hB using fun j => mono_bound k 1 j (S - j)
  set M := ∑ j ∈ Finset.range (S + 1), B j
  have hM : ∀ p : ℝ, ∀ j ≤ S, ‖mono k p j (S - j) 1‖ ≤ M := fun p j hj =>
    (hB j p 1 (by simp)).trans (Finset.single_le_sum (fun j _ => hB0 j) (Finset.mem_range.2 (by omega)))
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => hB0 j
  have hex := fun p : ℝ => (baseSol hk p).expand hS (hM p)
  choose α β h1 h2 h3 using hex
  have c1 := cc_pos S k
  have c2 := kk_pos S k
  have en : ∀ e p t : ℝ, ‖cexp (e * (I * p * t))‖ = 1 := fun e p t => by
    rw [show (e * (I * p * t) : ℂ) = ((e * (p * t) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have e1 : ∀ p t : ℝ, cexp (-(I * p * t)) = cexp ((-1 : ℝ) * (I * p * t)) := fun p t => by push_cast; ring_nf
  have e2 : ∀ p t : ℝ, cexp (I * p * t) = cexp ((1 : ℝ) * (I * p * t)) := fun p t => by push_cast; ring_nf
  simp only [e1] at h1
  simp only [e2] at h2
  have hexp : ∀ t : ℝ, 1 ≤ t → Real.exp (-t) ≤ 1 := fun t ht => Real.exp_le_one_iff.2 (by linarith)
  refine ⟨α, β, M + cc S k * kk S k * M, fun p _ => ?_, fun p _ => ?_, fun j hj => ?_⟩
  · have a1 := h1 p 1 le_rfl
    have a2 := norm_sub_norm_le (α p * cexp ((-1 : ℝ) * (I * p * (1 : ℝ)))) (mono k p 0 (S - 0) 1)
    rw [norm_sub_rev, norm_mul, en, mul_one] at a2
    have a3 := mul_le_mul_of_nonneg_left (hexp 1 le_rfl) (show 0 ≤ cc S k * kk S k * M by positivity)
    have a4 := hM p 0 (Nat.zero_le _)
    linarith
  · have a1 := h2 p 1 le_rfl
    have a2 := norm_sub_norm_le (β p * cexp ((1 : ℝ) * (I * p * (1 : ℝ)))) (mono k p S (S - S) 1)
    rw [norm_sub_rev, norm_mul, en, mul_one] at a2
    have a3 := mul_le_mul_of_nonneg_left (hexp 1 le_rfl) (show 0 ≤ cc S k * kk S k * M by positivity)
    have a4 := hM p S le_rfl
    linarith
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨cc S k * kk S k * M, fun p _ t ht => ?_⟩
      dsimp only
      rw [wv, ite_eq_left rfl]
      exact (h1 p t ht).trans (mul_le_mul_of_nonneg_left (exp_half ht) (by positivity))
    rcases hj.lt_or_eq with hlt | rfl
    · refine ⟨(2 * cc S k + 2) * kk S k * M, fun p _ t ht => ?_⟩
      dsimp only
      rw [wv, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, show 1 / 2 * t = t / 2 by ring]
      exact h3 p j hj0 hlt t ht
    · refine ⟨cc j k * kk j k * M, fun p _ t ht => ?_⟩
      dsimp only
      rw [wv, ite_eq_right (by omega), ite_eq_left rfl]
      exact (h2 p t ht).trans (mul_le_mul_of_nonneg_left (exp_half ht) (by positivity))

theorem cl_wv {α β : ℝ → ℂ} {K : ℝ} (hα : ∀ p ∈ Ioc (0 : ℝ) 1, ‖α p‖ ≤ K) (hβ : ∀ p ∈ Ioc (0 : ℝ) 1, ‖β p‖ ≤ K) (j n : ℕ) : Cl 0 n (wv S α β j) := by
  unfold wv
  split_ifs
  · exact (cl_wave (-1) (by simp) n).const_mul hα
  · exact (cl_wave 1 (by simp) n).const_mul hβ
  · exact cl_zero 0 n

/-- All derivatives. -/
theorem base_all (hS : 1 ≤ S) (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ S = 1) {α β : ℝ → ℂ} {K : ℝ}
    (hα : ∀ p ∈ Ioc (0 : ℝ) 1, ‖α p‖ ≤ K) (hβ : ∀ p ∈ Ioc (0 : ℝ) 1, ‖β p‖ ≤ K)
    (h0 : ∀ j ≤ S, Cl (1 / 2) 0 (fun p t => mono k p j (S - j) t - wv S α β j p t)) (n : ℕ) :
    ∀ j ≤ S, Cl (1 / 2) n (fun p t => mono k p j (S - j) t - wv S α β j p t) := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro j hj
    have hm : ∀ j ≤ S, Cl 0 n (fun p t => mono k p j (S - j) t) := fun j hj =>
      (((ih j hj).weak (by norm_num : (0 : ℝ) ≤ 1 / 2)).add (cl_wv hα hβ j n)).congr fun p _ t _ => by ring
    obtain ⟨T1, T2, T3⟩ := cl_hyp n
    have hp : ∀ e : ℝ, |e| ≤ 1 → Cl (1 / 2) n (fun p t => (e * (I * p) : ℂ) * (mono k p j (S - j) t - wv S α β j p t)) := fun e he => by
      refine (ih j hj).const_mul (c := fun p => (e * (I * p) : ℂ)) (K := 1) fun p hp => ?_
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp.1]
      exact (mul_le_mul he hp.2 hp.1.le zero_le_one).trans_eq (one_mul 1)
    have half : ∀ {f g : ℝ → ℝ → ℂ}, Cl (1 / 2) n f → Cl 0 n g → Cl (1 / 2) n fun p t => f p t * g p t := fun hf hg => by
      have := hf.mul hg; rwa [add_zero] at this
    refine ⟨h0 j hj, ?_⟩
    rcases j with _ | j
    · refine ⟨fun p t => (((Real.tanh t : ℂ) - 1) - (((Real.tanh t)⁻¹ : ℝ) - (1 : ℂ))) * (1 / 2 * mono k p 0 (S - 0) t) + ((-1 : ℝ) * (I * p) : ℂ) * (mono k p 0 (S - 0) t - wv S α β 0 p t) +
        (((Real.tanh t : ℂ) - 1) - (((Real.tanh t)⁻¹ : ℝ) - (1 : ℂ))) * (1 / 2 * (((S - 1 : ℕ) : ℂ) * mono k p 2 (S - 2) t)) + ((Real.sinh t)⁻¹ : ℝ) * (k * mono k p 1 (S - 1) t),
        fun p _ t ht => ?_, (((half (T1.sub T2) ((hm 0 (by omega)).num_mul _)).add (hp (-1) (by simp))).add (half (T1.sub T2) (Cl.num_mul _ ?_))).add (half T3 ((hm 1 hS).num_mul _))⟩
      · have d1 := (baseSol hk p).der 0 (Nat.zero_le _) t ht
        have d2 : HasDerivAt (wv S α β 0 p) (α p * ((-1 : ℝ) * (I * p) * cexp ((-1 : ℝ) * (I * p * t)))) t := (hasDerivAt_exp_wave (-1) p t).const_mul (α p)
        refine (d1.fun_sub d2).congr_deriv ?_
        rw [(baseSol hk p).second 0 (S - 1) (by omega) t ht]
        simp only [wv, ite_true]
        push_cast; ring_nf
      · rcases Nat.lt_or_ge S 2 with h | h
        · rw [show S - 1 = 0 by omega]; simpa using cl_zero 0 n
        · exact (hm 2 h).num_mul _
    · refine ⟨fun p t => (((Real.tanh t : ℂ) - 1) - (((Real.tanh t)⁻¹ : ℝ) - (1 : ℂ))) * (1 / 2 * mono k p (j + 1) (S - (j + 1)) t) +
        ((1 : ℝ) * (I * p) : ℂ) * (mono k p (j + 1) (S - (j + 1)) t - wv S α β (j + 1) p t) -
        (((Real.tanh t : ℂ) - 1) + (((Real.tanh t)⁻¹ : ℝ) - (1 : ℂ)) + 2) * (1 / 2 * (((S - (j + 1) : ℕ) : ℂ) * mono k p (j + 1) (S - (j + 1)) t)) +
        (((Real.tanh t : ℂ) - 1) - (((Real.tanh t)⁻¹ : ℝ) - (1 : ℂ))) * (1 / 2 * ((j : ℂ) * mono k p (j - 1) (S - (j - 1)) t)) + ((Real.sinh t)⁻¹ : ℝ) * (k * mono k p j (S - j) t),
        fun p _ t ht => ?_, (((((half (T1.sub T2) ((hm (j + 1) hj).num_mul _)).add (hp 1 (by simp))).sub ?_).add (half (T1.sub T2) (((hm (j - 1) (by omega)).num_mul _).num_mul _))).add
          (half T3 ((hm j (by omega)).num_mul _)))⟩
      · have d1 := (baseSol hk p).der (j + 1) hj t ht
        have d2 : HasDerivAt (wv S α β (j + 1) p) ((I * p) * wv S α β (j + 1) p t) t := by
          unfold wv
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
          split_ifs
          · refine ((hasDerivAt_exp_wave 1 p t).const_mul (β p)).congr_deriv ?_
            push_cast; ring
          · simpa using hasDerivAt_const t (0 : ℂ)
        refine (d1.fun_sub d2).congr_deriv ?_
        rw [(baseSol hk p).first j (S - (j + 1)) (by omega) t ht]
        push_cast; ring_nf
      · have q1 : Cl 0 n (fun _ t => ((Real.tanh t : ℂ) - 1) + (((Real.tanh t)⁻¹ : ℝ) - (1 : ℂ)) + 2) :=
          ((T1.add T2).weak (by norm_num : (0 : ℝ) ≤ 1 / 2)).add (cl_num 2 n)
        have q2 : Cl (1 / 2) n (fun p t => 1 / 2 * (((S - (j + 1) : ℕ) : ℂ) * mono k p (j + 1) (S - (j + 1)) t)) := by
          refine Cl.num_mul _ ?_
          rcases Nat.eq_zero_or_pos (S - (j + 1)) with h | h
          · rw [h]; simpa using cl_zero (1 / 2) n
          · refine ((ih (j + 1) hj).num_mul ((S - (j + 1) : ℕ) : ℂ)).congr fun p _ t _ => ?_
            rw [wv, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
        have := q1.mul q2; rwa [zero_add] at this

end TwoReflections.Right.Ode

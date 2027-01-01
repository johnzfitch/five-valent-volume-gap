/-
The approximation of a vector by a step function: the number of scales gives a small factor.
-/
import PairingMeasurements.FrameBlock

namespace PairingMeasurements.Frame

open Finset Wave

/-- The scales larger than a distance. -/
lemma scales {ζ d : ℝ} (hζ : 0 < ζ) (hd : 0 < d) (K : ℕ) : ∑ k ∈ range K, (if d ≤ 2 ^ k * ζ then 1 / (2 ^ k * ζ) else 0) ≤ 2 / d := by
  have key : ∀ K : ℕ, ∑ k ∈ range K, (if d ≤ 2 ^ k * ζ then 1 / (2 ^ k * ζ) else 0) ≤ 2 / d - (if d ≤ 2 ^ K * ζ then 2 / (2 ^ K * ζ) else 0) := fun K => by
    have fin : ∀ K : ℕ, 0 ≤ 2 / d - (if d ≤ 2 ^ K * ζ then 2 / (2 ^ K * ζ) else 0) := fun K => by
      split_ifs with h
      · exact sub_nonneg.2 (div_le_div_of_nonneg_left (by norm_num) hd h)
      · rw [sub_zero]; positivity
    induction K with
    | zero => simpa using fin 0
    | succ K ih =>
      by_cases h : d ≤ 2 ^ K * ζ
      · have h2 : (0 : ℝ) < 2 ^ K * ζ := by positivity
        have e : (2 : ℝ) ^ (K + 1) * ζ = 2 * (2 ^ K * ζ) := by ring
        rw [sum_range_succ]
        rw [ite_eq_left h] at ih ⊢
        rw [ite_eq_left (by rw [e]; linarith), e]
        have h3 : 2 / (2 * (2 ^ K * ζ)) = 1 / (2 ^ K * ζ) := by field_simp
        have h4 : 2 / (2 ^ K * ζ) = 2 * (1 / (2 ^ K * ζ)) := by ring
        rw [h3]; linarith
      · rw [sum_eq_zero fun k hk => ite_eq_right fun h' => h (h'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 (mem_range.1 hk))) hζ.le))]
        exact fin (K + 1)
  refine (key K).trans (sub_le_self _ ?_)
  split_ifs <;> positivity

/-- One pair, all scales. -/
lemma one_pair {ζ : ℝ} (hζ : 0 < ζ) {K : ℕ} {i j : ℕ} (hij : near i j) :
    ee i ^ 2 * ee j ^ 2 * ∑ k ∈ range K, (if blk (2 ^ k * ζ) j = blk (2 ^ k * ζ) i then 2 / (2 ^ k * ζ) else 0) ≤ 8 * (ee i * ee j / ((i : ℝ) - j)) := by
  have h3 := near_le hij
  have hji : (j : ℝ) < i := by exact_mod_cast hij.1
  have hd : (0 : ℝ) < i - j := by linarith
  have hj : (0 : ℝ) < 1 + j := by positivity
  have hi : (0 : ℝ) < 1 + i := by positivity
  have hx : ((i : ℝ) - j) / (1 + i) ≤ Real.log (1 + i) - Real.log (1 + j) := by
    have := Real.log_le_sub_one_of_pos (div_pos hj hi)
    rw [Real.log_div hj.ne' hi.ne', div_sub_one hi.ne'] at this
    have e : (1 + (j : ℝ) - (1 + i)) / (1 + i) = -(((i : ℝ) - j) / (1 + i)) := by ring
    linarith
  have hx0 : 0 < ((i : ℝ) - j) / (1 + i) := by positivity
  have h1 : ∑ k ∈ range K, (if blk (2 ^ k * ζ) j = blk (2 ^ k * ζ) i then 2 / (2 ^ k * ζ) else 0) ≤ 4 * ((1 + i) / (i - j)) := by
    have a1 := scales hζ hx0 K
    have a2 : ∀ k ∈ range K, (if blk (2 ^ k * ζ) j = blk (2 ^ k * ζ) i then 2 / (2 ^ k * ζ) else 0) ≤ 2 * (if ((i : ℝ) - j) / (1 + i) ≤ 2 ^ k * ζ then 1 / (2 ^ k * ζ) else 0) := fun k _ => by
      have hk : (0 : ℝ) < 2 ^ k * ζ := by positivity
      split_ifs with b1 b2
      · exact le_of_eq (by ring)
      · exfalso
        have c1 := (blk_iff hk j _).1 b1
        have c2 := (blk_iff hk i _).1 rfl
        exact b2 (hx.trans (by linarith [c1.1, c2.2]))
      · positivity
      · simp
    refine (sum_le_sum a2).trans ?_
    rw [← mul_sum]
    calc _ ≤ 2 * (2 / (((i : ℝ) - j) / (1 + i))) := by linarith
      _ = _ := by field_simp; ring
  have h2 : ee i * ee j * (1 + i) ≤ 2 := by
    have e1 : ee i * ee j * (1 + i) = √(1 + i) / √(1 + j) := by
      unfold ee
      have := Real.sqrt_pos.2 hi
      have := Real.sqrt_pos.2 hj
      nth_rewrite 2 [← Real.sq_sqrt hi.le]
      field_simp
    rw [e1, div_le_iff₀ (Real.sqrt_pos.2 hj)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt hj.le]; linarith
  have hee := mul_pos (ee_pos i) (ee_pos j)
  calc _ ≤ ee i ^ 2 * ee j ^ 2 * (4 * ((1 + i) / (i - j))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 * (ee i * ee j / ((i : ℝ) - j)) * (ee i * ee j * (1 + i)) := by ring
    _ ≤ 4 * (ee i * ee j / ((i : ℝ) - j)) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

open Classical in
/-- **Step functions.** -/
theorem variance {m K : ℕ} (hK : 0 < K) {ζ : ℝ} (hζ : 0 < ζ) (hζK : 2 ^ K * ζ ≤ 1) {I : Finset ℕ} (hI : ∀ i ∈ I, 4 * Real.exp 1 / ζ ≤ 1 + i ∧ Real.log (1 + (i : ℝ)) + 1 ≤ Real.log (1 + (m : ℝ))) (v : ℕ → ℂ) :
    ∃ g : ℕ → ℂ, ∑ i ∈ I, ‖v i - g (blk ζ i) * ee i‖ ^ 2 ≤ 16 / K * J m v := by
  let f : ℕ → ℂ := fun i => v i / ee i
  have he : ∀ i, (ee i : ℂ) ≠ 0 := fun i => by exact_mod_cast (ee_pos i).ne'
  let E : ℕ → ℕ → ℝ := fun k r => ∑ j ∈ range m with blk (2 ^ k * ζ) j = r, 1 / (1 + (j : ℝ))
  let G : ℕ → ℕ → ℂ := fun k r => (∑ j ∈ range m with blk (2 ^ k * ζ) j = r, ((1 / (1 + (j : ℝ)) : ℝ) : ℂ) * f j) / ((E k r : ℝ) : ℂ)
  let V : ℕ → ℝ := fun k => ∑ i ∈ I, ‖v i - G k (blk (2 ^ k * ζ) i) * ee i‖ ^ 2
  have hE : ∀ k < K, ∀ i ∈ I, 2 ^ k * ζ / 2 ≤ E k (blk (2 ^ k * ζ) i) := fun k hk i hi => by
    obtain ⟨a1, a2⟩ := hI i hi
    have h2k : (0 : ℝ) < 2 ^ k * ζ := by positivity
    have h1k : 2 ^ k * ζ ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk.le) hζ.le).trans hζK
    have hζk : ζ ≤ 2 ^ k * ζ := le_mul_of_one_le_left hζ.le (one_le_pow₀ (by norm_num))
    obtain ⟨b1, b2⟩ := (blk_iff h2k i _).1 rfl
    have b3 := (abs_le.1 (block_sum h2k (m := m) (r := blk (2 ^ k * ζ) i) (by linarith))).1
    have b4 : Real.exp (-(blk (2 ^ k * ζ) i * (2 ^ k * ζ))) ≤ 2 ^ k * ζ / 4 := by
      have hi0 : (0 : ℝ) < 1 + i := by positivity
      have c1 : Real.exp (-(blk (2 ^ k * ζ) i * (2 ^ k * ζ))) ≤ Real.exp (1 - Real.log (1 + i)) := Real.exp_le_exp.2 (by linarith)
      rw [Real.exp_sub, Real.exp_log hi0] at c1
      refine c1.trans ?_
      rw [div_le_iff₀ hζ] at a1
      rw [div_le_div_iff₀ hi0 (by norm_num)]
      nlinarith
    linarith
  have hsum : ∑ k ∈ range K, V k ≤ ∑ k ∈ range K, 16 / K * J m v := by
    have a0 : ∀ i ∈ I, i < m := fun i hi => by
      have := (hI i hi).2
      have h1 : Real.log (1 + (i : ℝ)) < Real.log (1 + (m : ℝ)) := by linarith
      have h2 := (Real.log_lt_log_iff (by positivity) (by positivity)).1 h1
      exact_mod_cast (by linarith : (i : ℝ) < m)
    let T : ℕ → ℕ → ℝ := fun i j => ee i ^ 2 * ee j ^ 2 * ∑ k ∈ range K, (if blk (2 ^ k * ζ) j = blk (2 ^ k * ζ) i then 2 / (2 ^ k * ζ) else 0)
    have hT : ∀ i j, 0 ≤ T i j := fun i j => mul_nonneg (by positivity) (sum_nonneg fun k _ => by split_ifs <;> positivity)
    have a1 : ∑ k ∈ range K, V k ≤ ∑ i ∈ I, ∑ j ∈ range m, T i j * ‖f i - f j‖ ^ 2 := by
      simp only [V]
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      have b1 : ∀ k ∈ range K, ‖v i - G k (blk (2 ^ k * ζ) i) * ee i‖ ^ 2 ≤ ∑ j ∈ range m, ee i ^ 2 * ee j ^ 2 * (if blk (2 ^ k * ζ) j = blk (2 ^ k * ζ) i then 2 / (2 ^ k * ζ) else 0) * ‖f i - f j‖ ^ 2 := fun k hk => by
        have h2k : (0 : ℝ) < 2 ^ k * ζ := by positivity
        have c0 := hE k (mem_range.1 hk) i hi
        have c1 := jensen (filter (fun j => blk (2 ^ k * ζ) j = blk (2 ^ k * ζ) i) (range m)) (fun j => 1 / (1 + (j : ℝ))) (fun j => by positivity) f (lt_of_lt_of_le (by positivity) c0) (f i)
        have c2 : v i - G k (blk (2 ^ k * ζ) i) * ee i = ee i * (f i - G k (blk (2 ^ k * ζ) i)) := by
          rw [mul_sub, show (ee i : ℂ) * f i = v i from mul_div_cancel₀ _ (he i)]; ring
        rw [c2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have c3 : ∑ j ∈ range m, ee i ^ 2 * ee j ^ 2 * (if blk (2 ^ k * ζ) j = blk (2 ^ k * ζ) i then 2 / (2 ^ k * ζ) else 0) * ‖f i - f j‖ ^ 2 =
            ee i ^ 2 * ((∑ j ∈ range m with blk (2 ^ k * ζ) j = blk (2 ^ k * ζ) i, 1 / (1 + (j : ℝ)) * ‖f i - f j‖ ^ 2) * (2 / (2 ^ k * ζ))) := by
          rw [sum_filter, sum_mul, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [← ee_sq]; split_ifs <;> ring
        rw [c3]
        refine mul_le_mul_of_nonneg_left (c1.trans ?_) (sq_nonneg _)
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => by positivity)
        rw [show 2 / (2 ^ k * ζ) = (2 ^ k * ζ / 2)⁻¹ by rw [inv_div]]
        exact inv_anti₀ (by positivity) c0
      refine (sum_le_sum b1).trans (le_of_eq ?_)
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_mul, ← mul_sum]
    have a2 : ∑ i ∈ I, ∑ j ∈ range m, T i j * ‖f i - f j‖ ^ 2 ≤ ∑ i ∈ range m, ∑ j ∈ range m, T i j * ‖f i - f j‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.2 (a0 i hi)) fun i _ _ => sum_nonneg fun j _ => mul_nonneg (hT i j) (sq_nonneg _)
    let S : ℕ → ℕ → ℝ := fun i j => if near i j then ee i * ee j * ‖v i / ee i - v j / ee j‖ ^ 2 / ((i : ℝ) - j) else 0
    have pair : ∀ i j, near i j → T i j * ‖f i - f j‖ ^ 2 ≤ 8 * S i j := fun i j h => by
      simp only [S]
      rw [ite_eq_left h]
      calc _ ≤ 8 * (ee i * ee j / ((i : ℝ) - j)) * ‖f i - f j‖ ^ 2 := mul_le_mul_of_nonneg_right (one_pair hζ h) (sq_nonneg _)
        _ = _ := by simp only [f]; ring
    have hS : ∀ i j, 0 ≤ S i j := fun i j => by
      simp only [S]; split_ifs with h
      · have : (0 : ℝ) < i - j := sub_pos.2 (by exact_mod_cast h.1)
        have := ee_pos i; have := ee_pos j; positivity
      · exact le_rfl
    have hTs : ∀ i j, T i j = T j i := fun i j => by
      simp only [T]; rw [mul_comm (ee i ^ 2)]; congr 1
      exact sum_congr rfl fun k _ => by simp only [eq_comm]
    have a3 : ∀ i j, T i j * ‖f i - f j‖ ^ 2 ≤ 8 * S i j + 8 * S j i := fun i j => by
      by_cases h1 : near i j
      · linarith [pair i j h1, hS j i]
      by_cases h2 : near j i
      · rw [hTs, norm_sub_rev]; linarith [pair j i h2, hS i j]
      by_cases h3 : i = j
      · subst h3; simp only [sub_self, norm_zero]; linarith [hS i i]
      have : T i j = 0 := by
        simp only [T]
        rw [sum_eq_zero, mul_zero]
        intro k hk
        refine ite_eq_right fun h => ?_
        have h2k : (0 : ℝ) < 2 ^ k * ζ := by positivity
        have h1k : 2 ^ k * ζ ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (mem_range.1 hk).le) hζ.le).trans hζK
        have c1 := (blk_iff h2k j _).1 h
        have c2 := (blk_iff h2k i _).1 rfl
        rcases lt_or_gt_of_ne h3 with h4 | h4
        · exact h2 ⟨h4, by linarith [c1.1, c1.2, c2.1, c2.2]⟩
        · exact h1 ⟨h4, by linarith [c1.1, c1.2, c2.1, c2.2]⟩
      rw [this, zero_mul]; linarith [hS i j, hS j i]
    have a4 : ∑ i ∈ range m, ∑ j ∈ range m, T i j * ‖f i - f j‖ ^ 2 ≤ 16 * J m v := by
      refine (sum_le_sum fun i _ => sum_le_sum fun j _ => a3 i j).trans ?_
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => 8 * S j i)]
      simp only [← mul_sum]
      change 8 * J m v + 8 * J m v ≤ _
      linarith
    refine (a1.trans (a2.trans a4)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp
  obtain ⟨k, -, hk⟩ := exists_le_of_sum_le ⟨0, mem_range.2 hK⟩ hsum
  refine ⟨fun r => G k (r / 2 ^ k), le_trans (le_of_eq ?_) hk⟩
  simp only [V, blk_div]

end PairingMeasurements.Frame

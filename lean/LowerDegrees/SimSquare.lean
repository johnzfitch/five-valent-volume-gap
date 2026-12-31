/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 4.2: the leading part of the simultaneous
extension. The square function of a family of kernels of mean zero is bounded on `ℓ²`. Instead of
Plancherel the proof uses the `T T*` argument: two kernels at the scales `n ≤ k` are almost orthogonal,
with the factor `n / k`.
-/
import Mathlib

namespace LowerDegrees

open Finset

theorem sim_abel (ψ σ : ℕ → ℝ) (k : ℕ) : ∑ j ∈ range (k + 1), ψ j * (σ j - σ (j + 1)) =
    ψ 0 * σ 0 + ∑ j ∈ range k, (ψ (j + 1) - ψ j) * σ (j + 1) - ψ k * σ (k + 1) := by
  induction k with
  | zero => simp; ring
  | succ k ih => rw [sum_range_succ, ih, sum_range_succ _ k]; ring

theorem sim_abel_bound {ψ σ : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) {C B : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ l < n, |ψ l| ≤ C / n) (h2 : ∀ l, l + 1 < n → |ψ (l + 1) - ψ l| ≤ C / n ^ 2)
    (hσ : ∀ j, |σ j| ≤ B) :
    |∑ j ∈ range n, ψ j * (σ j - σ (j + 1))| ≤ 3 * C * B / n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hσ 0)
  have n0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [sim_abel]
  have a1 : |ψ 0 * σ 0| ≤ C / (k + 1 : ℕ) * B := by
    rw [abs_mul]; exact mul_le_mul (h1 0 (by omega)) (hσ 0) (abs_nonneg _) (by positivity)
  have a3 : |ψ k * σ (k + 1)| ≤ C / (k + 1 : ℕ) * B := by
    rw [abs_mul]; exact mul_le_mul (h1 k (by omega)) (hσ _) (abs_nonneg _) (by positivity)
  have a2 : |∑ j ∈ range k, (ψ (j + 1) - ψ j) * σ (j + 1)| ≤ C / (k + 1 : ℕ) * B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (C / (k + 1 : ℕ) ^ 2 * B) fun j hj => ?_).trans ?_
    · rw [abs_mul]
      exact mul_le_mul (h2 j (by have := mem_range.1 hj; omega)) (hσ _) (abs_nonneg _) (by positivity)
    · rw [card_range, nsmul_eq_mul]
      have : (k : ℝ) * (C / (k + 1 : ℕ) ^ 2 * B) ≤ ((k + 1 : ℕ) : ℝ) * (C / (k + 1 : ℕ) ^ 2 * B) :=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)
      refine this.trans (le_of_eq ?_)
      field_simp
  have e : 3 * C * B / (k + 1 : ℕ) = C / (k + 1 : ℕ) * B + C / (k + 1 : ℕ) * B + C / (k + 1 : ℕ) * B := by
    ring
  rw [e]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 a2)) a3)

/-- A family of kernels: size, first difference and mean zero at each scale. -/
structure SimKernel (C : ℝ) (ψ : ℕ → ℕ → ℝ) : Prop where
  pos : 0 < C
  size : ∀ n, 1 ≤ n → ∀ l < n, |ψ n l| ≤ C / n
  diff : ∀ n, 1 ≤ n → ∀ l, l + 1 < n → |ψ n (l + 1) - ψ n l| ≤ C / n ^ 2
  mean : ∀ n, ∑ l ∈ range n, ψ n l = 0

section
variable {G : Type*} [AddCommGroup G] [Fintype G] (g : G)

/-- The correlation of `y` and `z` along the direction `g`. -/
def simRho (y z : G → ℝ) (l l' : ℕ) : ℝ := ∑ r, y (r - l • g) * z (r - l' • g)

theorem simRho_succ (y z : G → ℝ) (l l' : ℕ) : simRho g y z (l + 1) (l' + 1) = simRho g y z l l' := by
  unfold simRho
  refine Fintype.sum_equiv (Equiv.subRight g) _ _ fun r => ?_
  simp only [Equiv.subRight_apply, succ_nsmul]
  congr 2 <;> abel

theorem simRho_bound (y z : G → ℝ) (l l' : ℕ) :
    |simRho g y z l l'| ≤ (∑ r, y r ^ 2 + ∑ r, z r ^ 2) / 2 := by
  have e1 : ∑ r, y r ^ 2 = ∑ r, y (r - l • g) ^ 2 :=
    (Fintype.sum_equiv (Equiv.subRight (l • g)) _ _ fun r => rfl).symm
  have e2 : ∑ r, z r ^ 2 = ∑ r, z (r - l' • g) ^ 2 :=
    (Fintype.sum_equiv (Equiv.subRight (l' • g)) _ _ fun r => rfl).symm
  rw [e1, e2, ← sum_add_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (y (r - l • g) + z (r - l' • g)),
    sq_nonneg (y (r - l • g) - z (r - l' • g))]

/-- Almost orthogonality of the adjoints at the scales `n ≤ k`. -/
theorem sim_pair {C : ℝ} {ψ : ℕ → ℕ → ℝ} (h : SimKernel C ψ) (y z : G → ℝ) {n k : ℕ} (hn : 1 ≤ n)
    (hnk : n ≤ k) :
    |∑ l ∈ range n, ψ n l * ∑ l' ∈ range k, ψ k l' * simRho g y z l l'| ≤
      3 * C ^ 2 * ((∑ r, y r ^ 2 + ∑ r, z r ^ 2) / 2) * n / k := by
  set B := (∑ r, y r ^ 2 + ∑ r, z r ^ 2) / 2
  have hB : 0 ≤ B := by positivity
  have hC := h.pos
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have k0 : (0 : ℝ) < k := by exact_mod_cast hn.trans hnk
  set T : ℕ → ℝ := fun l => ∑ l' ∈ range k, ψ k l' * simRho g y z l l'
  have step : ∀ l, |T (l + 1) - T l| ≤ 3 * C * B / k := by
    intro l
    have := sim_abel_bound (ψ := ψ k) (σ := fun j => simRho g y z (l + 1) j) (hn.trans hnk) hC.le
      (h.size k (hn.trans hnk)) (h.diff k (hn.trans hnk)) (fun j => simRho_bound g y z _ _)
    convert this using 2
    simp only [T]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by rw [simRho_succ]; ring
  have far : ∀ l, |T l - T 0| ≤ l * (3 * C * B / k) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      have := abs_add_le (T (l + 1) - T l) (T l - T 0)
      rw [sub_add_sub_cancel] at this
      push_cast; linarith [step l]
  have e : ∑ l ∈ range n, ψ n l * T l = ∑ l ∈ range n, ψ n l * (T l - T 0) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h.mean n]; ring
  change |∑ l ∈ range n, ψ n l * T l| ≤ _
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (C / n * (n * (3 * C * B / k))) fun l hl => ?_).trans ?_
  · rw [abs_mul]
    have hl := mem_range.1 hl
    refine mul_le_mul (h.size n hn l hl) ((far l).trans ?_) (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le) (by positivity)
  · rw [card_range, nsmul_eq_mul]
    apply le_of_eq; field_simp

theorem sim_row (M : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 M, 1 / ((max n k : ℕ) : ℝ) ^ 2 ≤ 3 / (n : ℝ) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ M, ∑ k ∈ Icc 1 M, 1 / ((max n k : ℕ) : ℝ) ^ 2 ≤
      if M ≤ n then (M : ℝ) / n ^ 2 else 3 / n - 1 / M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_Icc_succ_top (by omega)]
      rcases lt_trichotomy M n with hM | hM | hM
      · rw [ite_eq_left hM.le] at ih
        rw [ite_eq_left (by omega), max_eq_left (by omega)]
        have : ((M + 1 : ℕ) : ℝ) / n ^ 2 = M / n ^ 2 + 1 / n ^ 2 := by push_cast; ring
        rw [this]; linarith
      · subst hM
        rw [ite_eq_left le_rfl] at ih
        rw [ite_eq_right (by omega), max_eq_right (by omega)]
        have : (M : ℝ) / M ^ 2 = 1 / M := by field_simp
        rw [this] at ih
        have h1 : 1 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / M - 1 / (M + 1 : ℕ) := by
          push_cast
          rw [div_sub_div _ _ n0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h2 : (3 : ℝ) / M = 1 / M + 1 / M + 1 / M := by ring
        have h3 : 0 < 1 / (M : ℝ) := by positivity
        rw [h2]; linarith
      · rw [ite_eq_right (by omega)] at ih
        rw [ite_eq_right (by omega), max_eq_right (by omega)]
        have M0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        have h1 : 1 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / M - 1 / (M + 1 : ℕ) := by
          push_cast
          rw [div_sub_div _ _ M0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
  refine (key M).trans ?_
  split_ifs with hM
  · rw [div_le_div_iff₀ (by positivity) n0]
    have : (M : ℝ) ≤ n := by exact_mod_cast hM
    nlinarith [mul_pos n0 n0]
  · have : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith

/-- **The square function bound.** -/
theorem sim_square {C : ℝ} {ψ : ℕ → ℕ → ℝ} (h : SimKernel C ψ) (M : ℕ) (x : G → ℝ) :
    ∑ n ∈ Icc 1 M, 1 / (n : ℝ) * ∑ d, (∑ l ∈ range n, ψ n l * x (d + l • g)) ^ 2 ≤
      9 * C ^ 2 * ∑ d, x d ^ 2 := by
  have hC := h.pos
  set y : ℕ → G → ℝ := fun n d => ∑ l ∈ range n, ψ n l * x (d + l • g) with hy
  set Y : ℕ → ℝ := fun n => ∑ d, y n d ^ 2 with hY
  set S := ∑ n ∈ Icc 1 M, 1 / (n : ℝ) * Y n with hS
  set v : ℕ → G → ℝ := fun n r => ∑ l ∈ range n, ψ n l * y n (r - l • g) with hv
  set V : G → ℝ := fun r => ∑ n ∈ Icc 1 M, 1 / (n : ℝ) * v n r with hV
  have Y0 : ∀ n, 0 ≤ Y n := fun n => sum_nonneg fun _ _ => sq_nonneg _
  have e1 : S = ∑ r, x r * V r := by
    have : ∀ n, Y n = ∑ r, x r * v n r := by
      intro n
      calc Y n = ∑ d, ∑ l ∈ range n, y n d * (ψ n l * x (d + l • g)) :=
            sum_congr rfl fun d _ => by rw [← mul_sum, sq]
        _ = ∑ l ∈ range n, ∑ d, y n d * (ψ n l * x (d + l • g)) := sum_comm
        _ = ∑ l ∈ range n, ∑ r, x r * (ψ n l * y n (r - l • g)) := by
            refine sum_congr rfl fun l _ => ?_
            refine Fintype.sum_equiv (Equiv.addRight (l • g)) _ _ fun r => ?_
            simp only [Equiv.coe_addRight, add_sub_cancel_right]; ring
        _ = ∑ r, x r * v n r := by
            rw [sum_comm]; exact sum_congr rfl fun r _ => by rw [← mul_sum]
    simp only [hS, this, hV, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun n _ => by ring
  have e2 : ∀ n k, ∑ r, v n r * v k r =
      ∑ l ∈ range n, ψ n l * ∑ l' ∈ range k, ψ k l' * simRho g (y n) (y k) l l' := by
    intro n k
    calc ∑ r, v n r * v k r = ∑ r, ∑ l ∈ range n, ∑ l' ∈ range k,
          ψ n l * (ψ k l' * (y n (r - l • g) * y k (r - l' • g))) := by
          refine sum_congr rfl fun r _ => ?_
          rw [hv]; simp only [sum_mul_sum]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun l _ => ?_
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun l' _ => ?_
          simp only [simRho, mul_sum]
  have pair : ∀ n ∈ Icc 1 M, ∀ k ∈ Icc 1 M, 1 / (n : ℝ) * (1 / (k : ℝ)) * ∑ r, v n r * v k r ≤
      3 * C ^ 2 * ((Y n + Y k) / 2) * (1 / ((max n k : ℕ) : ℝ) ^ 2) := by
    have main : ∀ n k : ℕ, 1 ≤ n → n ≤ k → 1 / (n : ℝ) * (1 / (k : ℝ)) * ∑ r, v n r * v k r ≤
        3 * C ^ 2 * ((Y n + Y k) / 2) * (1 / ((max n k : ℕ) : ℝ) ^ 2) := by
      intro n k hn hnk
      have n0 : (0 : ℝ) < n := by exact_mod_cast hn
      have k0 : (0 : ℝ) < k := by exact_mod_cast hn.trans hnk
      rw [max_eq_right hnk, e2]
      have := (le_abs_self _).trans (sim_pair g h (y n) (y k) hn hnk)
      calc _ ≤ 1 / (n : ℝ) * (1 / (k : ℝ)) * (3 * C ^ 2 * ((Y n + Y k) / 2) * n / k) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by field_simp
    intro n hn k hk
    rcases le_total n k with hnk | hnk
    · exact main n k (mem_Icc.1 hn).1 hnk
    · have := main k n (mem_Icc.1 hk).1 hnk
      rw [max_comm, add_comm (Y n)]
      convert this using 1
      rw [mul_comm (1 / (n : ℝ))]
      congr 1
      exact sum_congr rfl fun r _ => mul_comm _ _
  have hVV : ∑ r, V r ^ 2 ≤ 9 * C ^ 2 * S := by
    have e3 : ∑ r, V r ^ 2 =
        ∑ n ∈ Icc 1 M, ∑ k ∈ Icc 1 M, 1 / (n : ℝ) * (1 / (k : ℝ)) * ∑ r, v n r * v k r := by
      calc ∑ r, V r ^ 2 = ∑ r, ∑ n ∈ Icc 1 M, ∑ k ∈ Icc 1 M,
            1 / (n : ℝ) * (1 / (k : ℝ)) * (v n r * v k r) := by
            refine sum_congr rfl fun r _ => ?_
            rw [sq, hV]; simp only [sum_mul_sum]
            exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun n _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun k _ => by rw [mul_sum]
    rw [e3]
    refine (sum_le_sum fun n hn => sum_le_sum fun k hk => pair n hn k hk).trans ?_
    set m : ℕ → ℕ → ℝ := fun n k => 1 / ((max n k : ℕ) : ℝ) ^ 2
    have s1 : ∑ n ∈ Icc 1 M, ∑ k ∈ Icc 1 M, Y n * m n k ≤ 3 * S := by
      rw [hS, mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (sim_row M (mem_Icc.1 hn).1) (Y0 n)).trans (le_of_eq ?_)
      ring
    have s2 : ∑ n ∈ Icc 1 M, ∑ k ∈ Icc 1 M, Y k * m n k = ∑ n ∈ Icc 1 M, ∑ k ∈ Icc 1 M, Y n * m n k := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [m, max_comm]
    have s3 : ∑ n ∈ Icc 1 M, ∑ k ∈ Icc 1 M, 3 * C ^ 2 * ((Y n + Y k) / 2) * m n k =
        3 * C ^ 2 / 2 * (∑ n ∈ Icc 1 M, ∑ k ∈ Icc 1 M, Y n * m n k +
          ∑ n ∈ Icc 1 M, ∑ k ∈ Icc 1 M, Y k * m n k) := by
      simp only [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [s3, s2]
    nlinarith [sq_nonneg C, mul_le_mul_of_nonneg_left s1 (sq_nonneg C)]
  have fin : 2 * S ≤ 9 * C ^ 2 * ∑ r, x r ^ 2 + 1 / (9 * C ^ 2) * ∑ r, V r ^ 2 := by
    rw [e1, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun r _ => ?_
    have c0 : 0 < 9 * C ^ 2 := by positivity
    have : 9 * C ^ 2 * x r ^ 2 + 1 / (9 * C ^ 2) * V r ^ 2 - 2 * (x r * V r) =
        1 / (9 * C ^ 2) * (9 * C ^ 2 * x r - V r) ^ 2 := by field_simp; ring
    have : 0 ≤ 1 / (9 * C ^ 2) * (9 * C ^ 2 * x r - V r) ^ 2 := by positivity
    linarith
  have : 1 / (9 * C ^ 2) * ∑ r, V r ^ 2 ≤ S := by
    refine (mul_le_mul_of_nonneg_left hVV (by positivity)).trans (le_of_eq ?_)
    field_simp
  change S ≤ _
  linarith

end

/-- The square function bound on the integers `0, …, a`: the shifts are by `2 l`, the input is zero past
`a`, the output index `d` runs over `0, …, a`. -/
theorem sim_square_nat {C : ℝ} {ψ : ℕ → ℕ → ℝ} (h : SimKernel C ψ) (a : ℕ) (x : ℕ → ℝ)
    (hx : ∀ r, a < r → x r = 0) :
    ∑ n ∈ Icc 1 (a + 1), 1 / (n : ℝ) *
      ∑ d ∈ range (a + 1), (∑ l ∈ range n, ψ n l * x (d + 2 * l)) ^ 2 ≤
      9 * C ^ 2 * ∑ r ∈ range (a + 1), x r ^ 2 := by
  set p := 3 * a + 10 with hp
  have : NeZero p := ⟨by omega⟩
  set X : ZMod p → ℝ := fun z => x z.val with hX
  have key := sim_square (2 : ZMod p) h (a + 1) X
  have ix : ∀ f : ℕ → ℝ, ∑ z : ZMod p, f z.val = ∑ r ∈ range p, f r := by
    intro f
    refine sum_bij (fun z _ => z.val) (fun z _ => mem_range.2 (ZMod.val_lt z))
      (fun _ _ _ _ e => ZMod.val_injective p e)
      (fun r hr => ⟨(r : ZMod p), mem_univ _, ZMod.val_cast_of_lt (mem_range.1 hr)⟩) fun _ _ => rfl
  have e1 : ∑ z, X z ^ 2 = ∑ r ∈ range (a + 1), x r ^ 2 := by
    rw [ix fun r => x r ^ 2]
    refine (sum_subset (range_subset_range.2 (by omega)) fun r _ hr => ?_).symm
    rw [hx r (by simpa using hr)]; ring
  rw [e1] at key
  refine (sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ (by positivity)).trans key
  have e2 : ∑ d ∈ range (a + 1), (∑ l ∈ range n, ψ n l * x (d + 2 * l)) ^ 2 =
      ∑ d ∈ range (a + 1), (∑ l ∈ range n, ψ n l * X ((d : ZMod p) + l • 2)) ^ 2 := by
    refine sum_congr rfl fun d hd => ?_
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have h1 := mem_range.1 hd; have h2 := mem_range.1 hl; have h3 := (mem_Icc.1 hn).2
    have : (d : ZMod p) + l • 2 = ((d + 2 * l : ℕ) : ZMod p) := by push_cast; simp [mul_comm]
    rw [this, hX]
    simp only
    rw [ZMod.val_cast_of_lt (by omega)]
  rw [e2]
  have inj : Set.InjOn (fun d : ℕ => (d : ZMod p)) (range (a + 1) : Finset ℕ) := by
    intro d hd e he hde
    have h1 := mem_range.1 (mem_coe.1 hd); have h2 := mem_range.1 (mem_coe.1 he)
    have := congrArg ZMod.val hde
    simp only at this
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
  rw [← sum_image (s := range (a + 1)) (g := fun d : ℕ => (d : ZMod p))
    (f := fun z => (∑ l ∈ range n, ψ n l * X (z + l • 2)) ^ 2) inj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

end LowerDegrees

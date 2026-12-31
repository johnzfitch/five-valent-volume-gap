/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 2.2: even dimension, `a + M < b + c`.
Here `M = a + d`, the chain has `2 (a + 1)` sites, and `K = a + 1`.
-/
import SharpHalfGap.Chain

namespace SharpHalfGap

open Matrix Finset VolumeGap

/-! ### Sums of consecutive values -/

/-- `f(t) = 1 / (t (M + 1 - t))`. -/
noncomputable def ff (M : ℕ) (t : ℝ) : ℝ := 1 / (t * (M + 1 - t))

/-- `S(s) = f(s + 1) + … + f(s + l)`. -/
noncomputable def fS (M l s : ℕ) : ℝ := ∑ j ∈ range l, ff M (s + j + 1)

lemma fS_step {M l s : ℕ} (h : s + l + 1 ≤ M) (h2 : 2 * s + l + 1 ≤ M) :
    fS M l (s + 1) ≤ fS M l s := by
  have e1 : fS M (l + 1) s = fS M l s + ff M (s + l + 1) := sum_range_succ _ _
  have e2 : fS M (l + 1) s = fS M l (s + 1) + ff M (s + 1) := by
    rw [fS, sum_range_succ', fS]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      push_cast
      congr 1
      ring
    · simp
  have h3 : ff M (s + l + 1) ≤ ff M (s + 1) := by
    have a1 : (s : ℝ) + l + 1 ≤ M := by exact_mod_cast h
    have a2 : 2 * (s : ℝ) + l + 1 ≤ M := by exact_mod_cast h2
    have a3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have a4 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    refine one_div_le_one_div_of_le (mul_pos (by positivity) (by linarith)) ?_
    nlinarith
  linarith

lemma fS_reflect {M l s : ℕ} (h : s + l ≤ M) : fS M l (M - l - s) = fS M l s := by
  rw [fS, ← sum_range_reflect, fS]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have : ((M - l - s : ℕ) : ℝ) + ((l - 1 - j : ℕ) : ℝ) + 1 = M + 1 - (s + j + 1) := by
    have : M - l - s + (l - 1 - j) + 1 + (s + j) = M := by omega
    have := congrArg (Nat.cast (R := ℝ)) this
    push_cast at this
    linarith
  rw [this, ff, ff]
  congr 1
  ring

lemma fS_le_aux {M l : ℕ} : ∀ s, s + l ≤ M → 2 * s + l ≤ M + 1 → fS M l s ≤ fS M l 0
  | 0, _, _ => le_rfl
  | s + 1, h, h2 => (fS_step (by omega) (by omega)).trans (fS_le_aux s (by omega) (by omega))

/-- **The sum of `l` consecutive values of `f` is largest at the two ends.** -/
lemma fS_le {M l s : ℕ} (h : s + l ≤ M) : fS M l s ≤ fS M l 0 := by
  by_cases h2 : 2 * s + l ≤ M + 1
  · exact fS_le_aux s h h2
  · rw [← fS_reflect h]
    exact fS_le_aux _ (by omega) (by omega)

/-! ### Triangular kernels -/

/-- The kernel `1_{j ≤ i} / √(u_i v_j)`. -/
noncomputable def kG (u v : ℕ → ℝ) (i j : ℕ) : ℝ := if j ≤ i then 1 / √(u i * v j) else 0

lemma kG_nonneg (u v : ℕ → ℝ) (i j : ℕ) : 0 ≤ kG u v i j := by
  unfold kG; split_ifs <;> positivity

/-- The row Gram matrix of `kG`. -/
lemma gram_kG {u v : ℕ → ℝ} {i k n : ℕ} (hu : ∀ i, 0 < u i) (hv : ∀ j < n, 0 < v j)
    (hi : i < n) :
    ∑ j ∈ range n, kG u v i j * kG u v k j =
      1 / (√(u i) * √(u k)) * ∑ j ∈ range (min i k + 1), 1 / v j := by
  have hsub : range (min i k + 1) ⊆ range n := range_subset_range.2 (by omega)
  rw [← sum_subset hsub, mul_sum]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hvj := hv j (by omega)
    rw [kG, kG, ite_eq_left (by omega), ite_eq_left (by omega), Real.sqrt_mul (hu i).le,
      Real.sqrt_mul (hu k).le]
    have h1 := Real.sqrt_pos.2 (hu i)
    have h2 := Real.sqrt_pos.2 (hu k)
    have h3 := Real.sqrt_pos.2 hvj
    have h4 := Real.sq_sqrt hvj.le
    rw [div_mul_div_comm, div_mul_div_comm, one_mul]
    congr 1
    linear_combination (√(u i) * √(u k)) * h4
  · intro j _ hj
    rw [mem_range] at hj
    by_cases h : j ≤ i
    · rw [show kG u v k j = 0 from ite_eq_right (by omega), mul_zero]
    · rw [show kG u v i j = 0 from ite_eq_right h, zero_mul]

lemma kF_eq_kG (M : ℕ) : kF M = kG (uu M) (vv M) := rfl

/-- `v_{j+1} = (K - j)(M - K + 1 + j)`, with `K = a + 1`, `M = a + d`. -/
def vh (a d j : ℕ) : ℝ := ((d : ℝ) + j) * (a + 1 - j)

lemma vh_pos {a d j : ℕ} (hd : 1 ≤ d) (hj : j < a + 1) : 0 < vh a d j := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (j : ℝ) + 1 ≤ a + 1 := by exact_mod_cast hj
  exact mul_pos (by positivity) (by linarith)

/-- **The comparison of the row Gram matrices** in even dimension. -/
lemma even_gram {a d : ℕ} (hd : 1 ≤ d) {i k : ℕ} (hi : i < a + 1) (hk : k < a + 1) :
    ∑ j ∈ range (a + 1), kG (uu (a + d)) (vh a d) i j * kG (uu (a + d)) (vh a d) k j ≤
      ∑ j ∈ range (a + d), kF (a + d) i j * kF (a + d) k j := by
  rw [kF_eq_kG, gram_kG (uu_pos _) (fun j hj => vh_pos hd hj) hi,
    gram_kG (uu_pos _) (fun j hj => vv_pos hj) (by omega)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have h := fS_le (M := a + (d + 1)) (l := min i k + 1) (s := d) (by omega)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · refine sum_congr rfl fun j _ => ?_
    rw [vh, ff]; push_cast; congr 1; ring
  · refine sum_congr rfl fun j _ => ?_
    rw [vv, ff]; push_cast; congr 1; ring

/-! ### The inverse of the block -/

/-- `2 B⁻¹ ≤ 1_{j ≤ i} / √(u_i v_j)` when the diagonal links are at least those of the moved
interval. -/
lemma chainE_le {c u v : ℕ → ℝ} {K : ℕ} (hu : ∀ i, 0 < u i) (hv : ∀ j < K, 0 < v j)
    (h0 : ∀ i, i + 1 < K → c (2 * (i + 1)) = 2 * √(u i * v (i + 1)))
    (h1 : ∀ i < K, 2 * √(u i * v i) ≤ c (2 * i + 1)) {j : ℕ} :
    ∀ i, j ≤ i → i < K → chainE c i j ≤ 1 / 2 * kG u v i j := by
  intro i hij
  induction i, hij using Nat.le_induction with
  | base =>
    intro hj
    have := mul_pos (hu j) (hv j hj)
    rw [chainE_self, kG, ite_eq_left le_rfl, ← one_div]
    refine (one_div_le_one_div_of_le (by positivity) (h1 j hj)).trans (le_of_eq ?_)
    rw [one_div_mul_one_div]
  | succ i hij ih =>
    intro hi
    have ih := ih (by omega)
    have a1 := Real.sqrt_pos.2 (hu i)
    have a2 := Real.sqrt_pos.2 (hu (i + 1))
    have a3 := Real.sqrt_pos.2 (hv (i + 1) hi)
    have a4 := Real.sqrt_pos.2 (hv j (by omega))
    have b1 := h1 (i + 1) hi
    rw [Real.sqrt_mul (hu _).le] at b1
    rw [chainE_succ c hij, h0 i hi]
    rw [kG, ite_eq_left hij, Real.sqrt_mul (hu _).le] at ih
    rw [kG, ite_eq_left (by omega), Real.sqrt_mul (hu _).le]
    rw [Real.sqrt_mul (hu _).le]
    have b2 : 2 * (√(u i) * √(v (i + 1))) / c (2 * (i + 1) + 1) ≤ √(u i) / √(u (i + 1)) := by
      rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) b1) a2]
      nlinarith
    refine (mul_le_mul ih b2 (div_nonneg (by positivity)
      ((by positivity : (0 : ℝ) ≤ _).trans b1)) (by positivity)).trans (le_of_eq ?_)
    field_simp

/-- The same with equality. -/
lemma chainE_eq {c u v : ℕ → ℝ} {K : ℕ} (hu : ∀ i, 0 < u i) (hv : ∀ j < K, 0 < v j)
    (h0 : ∀ i, i + 1 < K → c (2 * (i + 1)) = 2 * √(u i * v (i + 1)))
    (h1 : ∀ i < K, c (2 * i + 1) = 2 * √(u i * v i)) {j : ℕ} :
    ∀ i, j ≤ i → i < K → chainE c i j = 1 / 2 * kG u v i j := by
  intro i hij
  induction i, hij using Nat.le_induction with
  | base =>
    intro hj
    rw [chainE_self, kG, ite_eq_left le_rfl, ← one_div, h1 j hj, one_div_mul_one_div]
  | succ i hij ih =>
    intro hi
    have a1 := Real.sqrt_pos.2 (hu i)
    have a2 := Real.sqrt_pos.2 (hu (i + 1))
    have a3 := Real.sqrt_pos.2 (hv (i + 1) hi)
    have a4 := Real.sqrt_pos.2 (hv j (by omega))
    rw [chainE_succ c hij, h0 i hi, h1 _ hi, ih (by omega), kG, ite_eq_left hij, kG,
      ite_eq_left (by omega), Real.sqrt_mul (hu _).le, Real.sqrt_mul (hu _).le,
      Real.sqrt_mul (hu _).le, Real.sqrt_mul (hu _).le]
    field_simp

/-- From `B z = r`: `|z| ≤ (2 B⁻¹)|r| / 2`, with the kernel of the moved interval. -/
lemma abs_le_kG {c u v z : ℕ → ℝ} {K : ℕ} (hu : ∀ i, 0 < u i) (hv : ∀ j < K, 0 < v j)
    (h0 : ∀ i, i + 1 < K → c (2 * (i + 1)) = 2 * √(u i * v (i + 1)))
    (h1 : ∀ i < K, 2 * √(u i * v i) ≤ c (2 * i + 1)) (hz : z 0 = 0) {i : ℕ} (hi : i < K) :
    |z (i + 1)| ≤ ∑ j ∈ range K, kG u v i j *
      (1 / 2 * |c (2 * j) * z j + c (2 * j + 1) * z (j + 1)|) := by
  have hc1 : ∀ i < K, 0 < c (2 * i + 1) := fun i hi => by
    have := mul_pos (hu i) (hv i hi)
    exact lt_of_lt_of_le (by positivity) (h1 i hi)
  have hc : ∀ k, 1 ≤ k → k < 2 * K → 0 < c k := by
    intro k hk hk'
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
      rw [h0 m (by omega)]
      have := mul_pos (hu m) (hv (m + 1) (by omega))
      positivity
    · exact hc1 m (by omega)
  rw [chain_forward (r := fun j => c (2 * j) * z j + c (2 * j + 1) * z (j + 1))
    (fun i hi => (hc1 i hi).ne') hz (fun _ _ => rfl) i hi]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => ?_).trans
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (show i + 1 ≤ K from hi)) fun j _ _ => ?_))
  · rw [mem_range] at hj
    have hE := chainE_pos hc (show j ≤ i by omega) hi
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hE, ← mul_assoc,
      mul_comm (kG u v i j)]
    exact mul_le_mul_of_nonneg_right (chainE_le hu hv h0 h1 i (by omega) hi) (abs_nonneg _)
  · exact mul_nonneg (kG_nonneg _ _ _ _) (by positivity)

/-! ### The bound -/

/-- The links of the pair `(a, M)` are the subdiagonal links of the moved interval. -/
lemma even_h0 (a b c d i : ℕ) : halfLink 2 2 a (a + d) b c (d + 2 * (i + 1)) =
    2 * √(uu (a + d) i * vh a d (i + 1)) := by
  rw [link_even, uu, vh]
  push_cast
  congr 2
  ring

/-- The links of the other pair are at least those of the moved interval. -/
lemma even_h1 {a b c d i : ℕ} (hd : 1 ≤ d) (hbc : b ≤ c) (h1 : a + (a + d) + 1 ≤ b + c)
    (h2 : c + 1 ≤ b + d) (hi : i < a + 1) :
    2 * √(uu (a + d) i * vh a d i) ≤ halfLink 2 2 a (a + d) b c (d + (2 * i + 1)) := by
  rw [link_odd, uu, vh]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  have r1 : (a : ℝ) + (a + d) + 1 ≤ b + c := by exact_mod_cast h1
  have r2 : (c : ℝ) + 1 ≤ b + d := by exact_mod_cast h2
  have r3 : (b : ℝ) ≤ c := by exact_mod_cast hbc
  have r4 : (i : ℝ) + 1 ≤ a + 1 := by exact_mod_cast hi
  have r5 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have r6 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have p1 : ((a : ℝ) + (a + d) + 3) ^ 2 - (d + (2 * i + 1)) ^ 2 ≤
      (b + c + 2) ^ 2 - (d + (2 * i + 1)) ^ 2 := by nlinarith
  have p2 : ((d : ℝ) + (2 * i + 1)) ^ 2 - (d - 1) ^ 2 ≤
      (d + (2 * i + 1)) ^ 2 - (b - c) ^ 2 := by nlinarith
  have q1 : ((a : ℝ) + (a + d) + 3) ^ 2 - (d + (2 * i + 1)) ^ 2 =
      4 * ((a + 1 - i) * (a + d + 1 + (i + 1))) := by ring
  have q2 : ((d : ℝ) + (2 * i + 1)) ^ 2 - (d - 1) ^ 2 = 4 * ((i + 1) * (d + i)) := by ring
  have s1 : 0 ≤ ((a : ℝ) + (a + d) + 3) ^ 2 - (d + (2 * i + 1)) ^ 2 := by
    rw [q1]; exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by positivity))
  have s2 : 0 ≤ ((d : ℝ) + (2 * i + 1)) ^ 2 - (d - 1) ^ 2 := by rw [q2]; positivity
  have := mul_le_mul p1 p2 s2 (s1.trans p1)
  rw [q1, q2] at this
  push_cast
  linarith

/-- Even dimension, with `M = a + d`: `Q_M ≤ q_min`, strictly if `d ≥ 2`. -/
theorem even_bound {a b c d : ℕ} (hd : 1 ≤ d) (hbc : b ≤ c) (h1 : a + (a + d) + 1 ≤ b + c)
    (h2 : c + 1 ≤ b + d)
    (hne : jacobi (2 * (a + 1)) (fun k => halfLink 2 2 a (a + d) b c (d + k)) ≠ 0) :
    4 ≤ nF (a + d) ^ 2 *
        qmin (jacobi (2 * (a + 1)) fun k => halfLink 2 2 a (a + d) b c (d + k)) ^ 2 ∧
      (2 ≤ d → 4 < nF (a + d) ^ 2 *
        qmin (jacobi (2 * (a + 1)) fun k => halfLink 2 2 a (a + d) b c (d + k)) ^ 2) := by
  set C : ℕ → ℝ := fun k => halfLink 2 2 a (a + d) b c (d + k) with hC
  set q := qmin (jacobi (2 * (a + 1)) C) with hq
  obtain ⟨z, hz0, -, hpos, heq⟩ := exists_odd_vector hne
  rw [show 2 * (a + 1) / 2 + 1 = a + 1 + 1 by omega, sum_range_succ', hz0, zero_pow two_ne_zero,
    add_zero] at hpos heq
  rw [show (2 * (a + 1) + 1) / 2 = a + 1 by omega, ← hq] at heq
  set w : ℕ → ℝ := fun i => if i < a + 1 then |z (i + 1)| else 0 with hw
  set r : ℕ → ℝ := fun j => 1 / 2 * |C (2 * j) * z j + C (2 * j + 1) * z (j + 1)| with hr
  have hw0 : ∀ i, 0 ≤ w i := fun i => by simp only [hw]; split_ifs <;> positivity
  have hwsq : ∑ i ∈ range (a + 1), w i ^ 2 = ∑ i ∈ range (a + 1), z (i + 1) ^ 2 :=
    sum_congr rfl fun i hi => by rw [hw]; simp only [ite_eq_left (mem_range.1 hi), sq_abs]
  have hrsq : ∑ j ∈ range (a + 1), r j ^ 2 =
      1 / 4 * (q ^ 2 * ∑ i ∈ range (a + 1), w i ^ 2) := by
    rw [hwsq, ← heq, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [hr, mul_pow, sq_abs]
    norm_num
  have hwr : ∀ i < a + 1, w i ≤
      ∑ j ∈ range (a + 1), kG (uu (a + d)) (vh a d) i j * r j := fun i hi => by
    simp only [hw, ite_eq_left hi]
    exact abs_le_kG (c := C) (uu_pos _) (fun j hj => vh_pos hd hj)
      (fun i _ => even_h0 a b c d i) (fun i hi => even_h1 hd hbc h1 h2 hi) hz0 hi
  have hgram := gram_compare_le (x := w) (fun i _ => hw0 i)
    fun i hi k hk => even_gram hd (a := a) hi hk
  have hext : ∀ j n, a + 1 ≤ n →
      ∑ i ∈ range (a + 1), kF (a + d) i j * w i = ∑ i ∈ range n, kF (a + d) i j * w i := by
    intro j n hn
    refine sum_subset (range_subset_range.2 hn) fun i _ hi => ?_
    rw [mem_range] at hi
    simp only [hw, ite_eq_right hi, mul_zero]
  have hext2 : ∀ n, a + 1 ≤ n → ∑ i ∈ range (a + 1), w i ^ 2 = ∑ i ∈ range n, w i ^ 2 := by
    intro n hn
    refine sum_subset (range_subset_range.2 hn) fun i _ hi => ?_
    rw [mem_range] at hi
    simp only [hw, ite_eq_right hi]
    norm_num
  rw [← hwsq] at hpos
  constructor
  · have hb := kF_bound' (a + d) w
    simp only [← hext _ (a + d) (by omega), ← hext2 (a + d) (by omega)] at hb
    have := dual_le (sq_nonneg _) (fun i _ => hw0 i) hwr (hgram.trans hb)
    rw [hrsq] at this
    refine le_of_mul_le_mul_right ?_ hpos
    linarith
  · intro hd2
    obtain ⟨n, hn⟩ : ∃ n, a + d = n + 1 := ⟨a + d - 1, by omega⟩
    have hN := nF_pos (show 0 < a + d by omega)
    have hlast : ∑ j ∈ range (a + d), (∑ i ∈ range n, kF (a + d) i j * w i) ^ 2 <
        nF (a + d) ^ 2 * ∑ i ∈ range n, w i ^ 2 := by
      refine not_top_of_last (by positivity) (fun y => ?_) ?_
      · have := kF_bound' (a + d) y
        rwa [show range (n + 1) = range (a + d) by rw [hn]]
      · refine sum_pos' (fun j _ => mul_nonneg (sum_nonneg fun i _ =>
          mul_nonneg (kF_nonneg _ _ _) (hw0 i)) (kF_nonneg _ _ _)) ⟨0, mem_range.2 (by omega), ?_⟩
        refine mul_pos ?_ (kF_pos n.zero_le (by omega))
        obtain ⟨i, hi, hwi⟩ : ∃ i ∈ range (a + 1), w i ^ 2 ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hpos.ne' (sum_eq_zero hcon)
        rw [mem_range] at hi
        refine sum_pos' (fun i _ => mul_nonneg (kF_nonneg _ _ _) (hw0 i))
          ⟨i, mem_range.2 (by omega), mul_pos (kF_pos i.zero_le (by omega)) ?_⟩
        exact (hw0 i).lt_of_ne fun h => hwi (by rw [← h]; norm_num)
    simp only [← hext _ n (by omega), ← hext2 n (by omega)] at hlast
    have := dual_lt (fun i _ => hw0 i) hwr (hgram.trans_lt hlast)
    rw [hrsq] at this
    refine lt_of_mul_lt_mul_right ?_ hpos.le
    linarith

/-- The case of equality: `a = M - 1`, `b = c = M`. -/
theorem even_equality (a : ℕ) :
    nF (a + 1) ^ 2 * qmin (jacobi (2 * (a + 1))
      fun k => halfLink 2 2 a (a + 1) (a + 1) (a + 1) (1 + k)) ^ 2 ≤ 4 := by
  set C : ℕ → ℝ := fun k => halfLink 2 2 a (a + 1) (a + 1) (a + 1) (1 + k) with hC
  have hv : ∀ j < a + 1, 0 < vv (a + 1) j := fun j hj => vv_pos hj
  have hvv : vh a 1 = vv (a + 1) := by
    funext j; unfold vh vv; push_cast; ring
  have h0 : ∀ i, i + 1 < a + 1 → C (2 * (i + 1)) = 2 * √(uu (a + 1) i * vv (a + 1) (i + 1)) :=
    fun i _ => by rw [← hvv]; exact even_h0 a (a + 1) (a + 1) 1 i
  have h1 : ∀ i < a + 1, C (2 * i + 1) = 2 * √(uu (a + 1) i * vv (a + 1) i) := fun i _ => by
    refine (link_odd a (a + 1) (a + 1) 1 i).trans ?_
    unfold uu vv
    push_cast
    congr 2
    ring
  have hc : ∀ k, 1 ≤ k → k < 2 * (a + 1) → 0 < C k := by
    intro k hk hk'
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
      rw [h0 m (by omega)]
      have := mul_pos (uu_pos (a + 1) m) (hv (m + 1) (by omega))
      positivity
    · rw [h1 m (by omega)]
      have := mul_pos (uu_pos (a + 1) m) (hv m (by omega))
      positivity
  set q := qmin (jacobi (2 * (a + 1)) C) with hq
  have hqpos : 0 < q := qmin_pos (jacobi_even_ne_zero (by omega) hc) (jacobi_isHermitian _ _)
  have hle : nF (a + 1) ≤ 2 / q := by
    refine nF_le (by positivity) fun x => ?_
    have h := qmin_sq_mul_chainSol_le hc fun j => (-1) ^ j * x j
    have e1 : ∀ i ∈ range (a + 1), chainSol C (fun j => (-1) ^ j * x j) (a + 1) (i + 1) ^ 2 =
        1 / 4 * (∑ j ∈ range (a + 1), kF (a + 1) i j * x j) ^ 2 := by
      intro i hi
      rw [mem_range] at hi
      have : chainSol C (fun j => (-1) ^ j * x j) (a + 1) (i + 1) =
          (-1) ^ i * (1 / 2 * ∑ j ∈ range (a + 1), kF (a + 1) i j * x j) := by
        rw [chainSol_succ _ _ hi, ← sum_subset (range_subset_range.2 (show i + 1 ≤ a + 1 from hi)),
          mul_sum, mul_sum]
        · refine sum_congr rfl fun j hj => ?_
          rw [mem_range] at hj
          rw [chainE_eq (uu_pos _) hv h0 h1 i (by omega) hi, ← kF_eq_kG, pow_add]
          have : ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
          linear_combination ((-1) ^ i * (1 / 2) * kF (a + 1) i j * x j) * this
        · intro j _ hj
          rw [show kF (a + 1) i j = 0 from ite_eq_right (by simpa using hj), zero_mul]
      rw [this, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
      norm_num [mul_pow]
    have e2 : ∑ j ∈ range (a + 1), ((-1) ^ j * x j) ^ 2 = ∑ j ∈ range (a + 1), x j ^ 2 :=
      sum_congr rfl fun j _ => by rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
    rw [sum_congr rfl e1, e2, ← mul_sum, ← hq] at h
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h3 : nF (a + 1) * q ≤ 2 := (le_div_iff₀ hqpos).1 hle
  have := pow_le_pow_left₀ (mul_nonneg (nF_nonneg _) hqpos.le) h3 2
  rw [mul_pow] at this
  linarith

end SharpHalfGap

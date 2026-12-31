/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 5: weighted arrays, and the lower half of the
transition, `liminf (E_L - a_L) ≥ ℰ_m`, `a_L = m² log(1 + N) / (2L)`.
-/
import LowerDegrees.LimitWeak
import LowerDegrees.FirstMain

namespace LowerDegrees

open Finset Filter Topology ThreeSpin

/-! ### Arrays weighted by `√ω_i` and extended by zero -/

theorem limit_region (r L : ℕ) (F : ℕ → ℕ → ℝ) :
    HasSum (fun p : ℕ × ℕ => if p.1 + 2 * p.2 ≤ r ∧ p.2 < L then F p.1 p.2 else 0)
      (∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1), F i l) := by
  have h := hasSum_sum_of_ne_finset_zero (s := range (r + 1) ×ˢ range L)
    (f := fun p : ℕ × ℕ => if p.1 + 2 * p.2 ≤ r ∧ p.2 < L then F p.1 p.2 else 0) (L := .unconditional _) fun p hp => by
      refine ite_eq_right fun h => hp (mem_product.2 ⟨mem_range.2 (by omega), mem_range.2 h.2⟩)
  convert h using 1
  rw [sum_product_right, sum_filter]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  split_ifs with h2
  · rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i; simp only [mem_filter, mem_range]; omega
  · exact (sum_eq_zero fun i _ => ite_eq_right (by omega)).symm

noncomputable def limitWt (m r L : ℕ) (x : ℕ → ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  if p.1 + 2 * p.2 ≤ r ∧ p.2 < L then √(omega m p.1) * x p.1 p.2 else 0

theorem limitWt_sq {m : ℕ} (hm : 1 ≤ m) (r L : ℕ) (x : ℕ → ℕ → ℝ) :
    HasSum (fun p => limitWt m r L x p ^ 2) (layerCost m r L x) := by
  have h : HasSum _ (layerCost m r L x) := limit_region r L (fun i l => omega m i * x i l ^ 2)
  convert h using 2 with p
  unfold limitWt
  split_ifs
  · rw [mul_pow, Real.sq_sqrt (Disk.omega_pos hm _).le]
  · ring

theorem limitWt_test {m : ℕ} (hm : 1 ≤ m) (b a r : ℕ → ℕ) (n L : ℕ) (s : ℝ) (x : ℕ → ℕ → ℝ) :
    HasSum (fun p => limitWt m (r n) L x p * limitTest m b a r n s p)
      (∑ l ∈ (range L).filter (fun l => 2 * l ≤ r n), ∑ i ∈ range (r n - 2 * l + 1),
        x i l * fstHl (b n) m (a n) (r n) s i l) := by
  convert limit_region (r n) L (fun i l => x i l * fstHl (b n) m (a n) (r n) s i l) using 2 with p
  unfold limitWt limitTest
  have := Real.sqrt_pos.2 (Disk.omega_pos hm p.1)
  split_ifs with h1 h2
  · field_simp
  · exact absurd h1.1 h2
  · ring
  · ring

/-- A feasible array passes the exterior test up to `o(1)`. -/
theorem limit_test_lim {m : ℕ} (hm : 1 ≤ m) {b a r L : ℕ → ℕ} (h : LimitSeq m b a r) (hL : ∀ n, 1 ≤ L n)
    {x : ℕ → ℕ → ℕ → ℝ} (hx : ∀ n, LayerFeasible (b n) m (a n) (r n) (L n) (x n)) {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    Tendsto (fun n => ∑' p, limitWt m (r n) (L n) (x n) p * limitTest m b a r n s p) atTop
      (𝓝 (2 ^ m * √(diskM m) / (1 - s ^ 2) ^ m)) :=
  (limit_rhs hm h h0 h1).congr fun n => by
    rw [(limitWt_test hm b a r n (L n) s (x n)).tsum_eq, fst_identity (h.hab n) (h.hpar n) (h.hr n) (hL n) (hx n)]

/-- The majorant `(i + 1)^{-3/2} z^l` for the vanishing tests. -/
noncomputable def limitB (z : ℝ) (p : ℕ × ℕ) : ℝ := firstP p.1 * (1 / ((p.1 : ℝ) + 1)) * z ^ p.2

theorem limitB_summable {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : Summable (limitB z) :=
  (summable_of_sum_range_le (c := 3) (fun k => by have := firstP_pos k; positivity) firstP_sum_three).mul_of_nonneg
    (summable_geometric_of_lt_one h0 h1) (fun k => by have := firstP_pos k; positivity) fun _ => by positivity

/-- Arrays of the size `√ω_i (i + 1)^{-3/2} / L` have a vanishing test. -/
theorem limit_test_zero {m : ℕ} (hm : 1 ≤ m) {b a r L : ℕ → ℕ} (h : LimitSeq m b a r)
    (hL : Tendsto L atTop atTop) {u : ℕ → ℕ × ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hu : ∀ᶠ n in atTop, ∀ p, |u n p| ≤ K / L n * (√(omega m p.1) * (firstP p.1 * (1 / ((p.1 : ℝ) + 1)))))
    {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    Tendsto (fun n => ∑' p, u n p * limitTest m b a r n s p) atTop (𝓝 0) := by
  obtain ⟨C, hC, HB⟩ := limit_H_bound hm h0 h1
  have S := limitB_summable (sq_nonneg s) (by nlinarith : s ^ 2 < 1)
  have inv : Tendsto (fun n => 1 / (L n : ℝ)) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hL)
    simp only [one_div]; exact this
  have up := inv.mul_const (K * C * ∑' p, limitB (s ^ 2) p)
  rw [zero_mul] at up
  refine squeeze_zero_norm' ?_ up
  filter_upwards [hu, h.ρ_lim.eventually_le_const (by nlinarith : (0 : ℝ) < 1 - s ^ 2)] with n hu hρ
  have t : ∀ p, ‖u n p * limitTest m b a r n s p‖ ≤ 1 / (L n : ℝ) * (K * C) * limitB (s ^ 2) p := by
    intro p
    have w := Real.sqrt_pos.2 (Disk.omega_pos hm p.1)
    have q := firstP_pos p.1
    rw [Real.norm_eq_abs, abs_mul]
    have T : |limitTest m b a r n s p| ≤ C * (s ^ 2) ^ p.2 / √(omega m p.1) := by
      unfold limitTest
      split_ifs with hp
      · have := HB b a r h n hρ p.1 p.2 hp
        rw [abs_of_nonneg (div_nonneg this.1 w.le)]
        exact div_le_div_of_nonneg_right this.2 w.le
      · rw [abs_zero]; positivity
    refine (mul_le_mul (hu p) T (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    unfold limitB; field_simp
  refine (tsum_of_norm_bounded (S.mul_left (1 / (L n : ℝ) * (K * C))).hasSum t).trans (le_of_eq ?_)
  rw [tsum_mul_left]; ring

/-! ### The lower bound -/

/-- **(3.8)** with the square completed: the test vector `v` for `L` layers. -/
theorem limit_complete {m : ℕ} (hm : 1 ≤ m) : ∃ K N₀ : ℝ, 0 ≤ K ∧ ∀ b a r L : ℕ, a + 2 ≤ b → a % 2 = b % 2 → r ≤ a →
    1 ≤ L → N₀ ≤ layerScale b m a r → ∃ v : ℕ → ℕ → ℝ,
      (∀ i l, i + 2 * l ≤ r → |v i l| ≤ K / L * (firstP i * (1 / ((i : ℝ) + 1)))) ∧
      ∀ x, LayerFeasible b m a r L x → layerCost m r L (fun i l => x i l - v i l) +
        (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r) - K / L ≤ layerCost m r L x := by
  obtain ⟨μ, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨C, K, hC, hK, terms⟩ := fst_terms μ
  obtain ⟨C', hC', size⟩ := fstT_size μ
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = ((μ + 1 : ℕ) : ℝ) / √2 := ⟨_, rfl⟩
  have γ0 : 0 ≤ γ := by rw [hγ]; positivity
  have γ2 : γ ^ 2 = ((μ + 1 : ℕ) : ℝ) ^ 2 / 2 := by rw [hγ, div_pow, Real.sq_sqrt (by norm_num)]
  have l2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨γ * (1 + 2 * C') + (γ ^ 2 * (1 + Real.log 2) + 8 * γ * K + 4 * γ ^ 2 * K), max (max C 2) C', by positivity,
    fun b a r L hab hpar hr hL hN₀ => ?_⟩
  have NC : C ≤ layerScale b (μ + 1) a r := (le_max_left _ _).trans ((le_max_left _ _).trans hN₀)
  have N2' : 2 ≤ layerScale b (μ + 1) a r := (le_max_right _ _).trans ((le_max_left _ _).trans hN₀)
  have NC' : C' ≤ layerScale b (μ + 1) a r := (le_max_right _ _).trans hN₀
  have L1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have L0 : (0 : ℝ) < L := by linarith
  have N0 := firstScale_pos (m := μ + 1) hab r
  have eρ : firstDen b (μ + 1) a r / b = 1 / layerScale b (μ + 1) a r := by rw [firstScale_eq, one_div_div]
  have hρ : firstDen b (μ + 1) a r / b ≤ 1 / 2 := by rw [eρ]; exact one_div_le_one_div_of_le (by norm_num) N2'
  have TB := fun {i l : ℕ} (hi : i + 2 * l ≤ r) => fstT_bounds (μ := μ) hab hr hρ hi
  have Tsq : ∀ i ≤ r, fstT μ b a r i 0 ≤ (1 + 2 * C') * √((i : ℝ) + 1) := by
    intro i hi
    obtain ⟨near, far⟩ := size b a r i hab hr (by rw [eρ, mul_one_div, div_le_one N0]; exact NC') hρ hi
    have q1 : 1 ≤ √((i : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    rw [eρ] at near far
    rcases le_or_gt ((i : ℝ) + 1) (layerScale b (μ + 1) a r) with hc | hc
    · have z : 1 / layerScale b (μ + 1) a r * ((i : ℝ) + 1) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one N0]; exact hc
      have := (abs_le.1 (near z)).2
      have z2 : C' * (1 + 1 / layerScale b (μ + 1) a r * ((i : ℝ) + 1) * √((i : ℝ) + 1)) ≤ C' * (2 * √((i : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC'
        have := mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ √((i : ℝ) + 1))
        linarith
      linarith
    · rw [one_div_one_div] at far
      have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc.le) hC'
      have : 0 ≤ C' * √((i : ℝ) + 1) := by positivity
      linarith
  refine ⟨fun i l => γ / L * (fstT μ b a r i l / omega (μ + 1) i), fun i l hi => ?_, fun x hx => ?_⟩
  · have o := (first_omega hm i).1
    have o0 := Disk.omega_pos hm i
    have T := TB hi
    have t := Tsq i (by omega)
    have p : firstP i * √((i : ℝ) + 1) = 1 := by unfold firstP; field_simp
    have pq : √((i : ℝ) + 1) = firstP i * ((i : ℝ) + 1) := by
      have := Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 1)
      linear_combination (-√((i : ℝ) + 1)) * p + firstP i * this
    have p0 := firstP_pos i
    rw [abs_of_nonneg (mul_nonneg (by positivity) (div_nonneg T.1 o0.le))]
    have a1 : fstT μ b a r i l / omega (μ + 1) i ≤ (1 + 2 * C') * (firstP i * (1 / ((i : ℝ) + 1))) := by
      calc _ ≤ (1 + 2 * C') * √((i : ℝ) + 1) / ((i : ℝ) + 1) ^ 2 :=
            div_le_div₀ (by positivity) (T.2.trans t) (by positivity) o
        _ = _ := by rw [pq]; field_simp
    calc _ ≤ γ / L * ((1 + 2 * C') * (firstP i * (1 / ((i : ℝ) + 1)))) := by gcongr
      _ = γ * (1 + 2 * C') / L * (firstP i * (1 / ((i : ℝ) + 1))) := by ring
      _ ≤ _ := by
        have : 0 ≤ γ ^ 2 * (1 + Real.log 2) + 8 * γ * K + 4 * γ ^ 2 * K := by positivity
        gcongr
        linarith
  · -- the two sums
    have T := fun i (hi : i ∈ range (r + 1)) => terms b a r i hab hr NC N2' (Nat.lt_succ_iff.1 (mem_range.1 hi))
    have N2 := firstScale_succ (m := μ + 1) hab r
    have pair := fstT_pair hab hpar hr hρ hL hx
    obtain ⟨N, hN⟩ : ∃ N, N = layerScale b (μ + 1) a r := ⟨_, rfl⟩
    rw [← hγ, ← hN] at T
    rw [← hN] at N0 N2 ⊢
    have E : K * ∑ i ∈ range (r + 1), (firstP i * (1 / ((i : ℝ) + 1)) + firstTail N i) ≤ 4 * K := by
      rw [sum_add_distrib]
      have := mul_le_mul_of_nonneg_left (add_le_add (firstP_sum_three (r + 1)) (firstTail_sum N0 (r + 1))) hK
      linarith
    have W := sum_le_sum fun i hi => (T i hi).1
    have S := sum_le_sum fun i hi => (T i hi).2
    rw [sum_add_distrib, ← mul_sum] at W
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at S
    have lo : Real.log (1 + N) - (1 + Real.log 2) ≤
        ∑ i ∈ range (r + 1), (if (i : ℝ) + 1 ≤ N then 1 / ((i : ℝ) + 1) else 0) := by
      have h1 := first_harmonic_ge (N := N / 2) (by positivity) (M := r + 1) (by push_cast; linarith)
      have h2 : Real.log (1 + N) ≤ Real.log (1 + N / 2) + Real.log 2 := by
        rw [← Real.log_mul (by positivity) (by norm_num)]
        exact Real.log_le_log (by linarith) (by linarith)
      have h3 : ∑ i ∈ range (r + 1), (if (i : ℝ) + 1 ≤ N / 2 then 1 / ((i : ℝ) + 1) else 0) ≤
          ∑ i ∈ range (r + 1), (if (i : ℝ) + 1 ≤ N then 1 / ((i : ℝ) + 1) else 0) := by
        refine sum_le_sum fun i _ => ?_
        split_ifs with h4 h5 h5
        · exact le_rfl
        · exact absurd (h4.trans (by linarith)) h5
        · positivity
        · exact le_rfl
      linarith
    obtain ⟨H, hH⟩ : ∃ H, H = ∑ i ∈ range (r + 1), (if (i : ℝ) + 1 ≤ N then 1 / ((i : ℝ) + 1) else 0) := ⟨_, rfl⟩
    rw [← hH] at W S lo
    -- the sum of the squares of the test over all layers
    have V : ∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1), fstT μ b a r i l ^ 2 / omega (μ + 1) i ≤
        L * (H + 4 * K) := by
      have row : ∀ l ∈ (range L).filter (fun l => 2 * l ≤ r),
          ∑ i ∈ range (r - 2 * l + 1), fstT μ b a r i l ^ 2 / omega (μ + 1) i ≤ H + 4 * K := by
        intro l hl
        have hl := (mem_filter.1 hl).2
        refine le_trans ?_ (W.trans (by linarith))
        refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg
          (range_subset_range.2 (by omega : r - 2 * l + 1 ≤ r + 1)) fun i _ _ =>
            div_nonneg (sq_nonneg _) (Disk.omega_pos hm i).le)
        have t := TB (i := i) (l := l) (by have := mem_range.1 hi; omega)
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ t.1 t.2 2) (Disk.omega_pos hm i).le
      have HK : 0 ≤ H + 4 * K := by
        have : 0 ≤ H := by rw [hH]; exact sum_nonneg fun i _ => by split_ifs <;> positivity
        positivity
      refine (sum_le_card_nsmul _ _ _ row).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ HK
      exact_mod_cast (card_filter_le _ _).trans (card_range L).le
    have id : layerCost (μ + 1) r L x - layerCost (μ + 1) r L (fun i l => x i l - γ / L * (fstT μ b a r i l / omega (μ + 1) i)) =
        2 * (γ / L) * ∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1), x i l * fstT μ b a r i l -
        (γ / L) ^ 2 * ∑ l ∈ (range L).filter (fun l => 2 * l ≤ r), ∑ i ∈ range (r - 2 * l + 1),
          fstT μ b a r i l ^ 2 / omega (μ + 1) i := by
      unfold layerCost
      simp only [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
      have := (Disk.omega_pos hm i).ne'
      field_simp; ring
    rw [pair] at id
    have g1 := mul_le_mul_of_nonneg_left S (by positivity : 0 ≤ 2 * (γ / L))
    have g2 := mul_le_mul_of_nonneg_left V (sq_nonneg (γ / L))
    have g3 := mul_le_mul_of_nonneg_left E (by positivity : 0 ≤ 2 * (γ / L))
    have g4 := mul_le_mul_of_nonneg_left lo (by positivity : 0 ≤ γ ^ 2 / L)
    have e1 : 2 * (γ / L) * (γ * H) - (γ / L) ^ 2 * (L * (H + 4 * K)) = γ ^ 2 / L * H - 4 * γ ^ 2 * K / L := by
      field_simp; ring
    have e2 : ((μ + 1 : ℕ) : ℝ) ^ 2 / (2 * L) = γ ^ 2 / L := by rw [γ2, div_div]
    have e3 : (γ * (1 + 2 * C') + (γ ^ 2 * (1 + Real.log 2) + 8 * γ * K + 4 * γ ^ 2 * K)) / L =
        γ * (1 + 2 * C') / L + γ ^ 2 / L * (1 + Real.log 2) + 2 * (γ / L) * (4 * K) + 4 * γ ^ 2 * K / L := by ring
    have e4 : 0 ≤ γ * (1 + 2 * C') / L := by positivity
    rw [e2, e3]
    linarith

/-- **The lower half of the transition.** -/
theorem limit_liminf {m : ℕ} (hm : 1 ≤ m) {b a r L : ℕ → ℕ} (h : LimitSeq m b a r) (hL : ∀ n, 1 ≤ L n)
    (hL' : Tendsto L atTop atTop) {x : ℕ → ℕ → ℕ → ℝ} (hx : ∀ n, LayerFeasible (b n) m (a n) (r n) (L n) (x n)) {c : ℝ}
    (hc : ∀ n, layerCost m (r n) (L n) (x n) ≤
      c + (m : ℝ) ^ 2 / (2 * L n) * Real.log (1 + layerScale (b n) m (a n) (r n))) : diskMin m ≤ c := by
  obtain ⟨K, N₀, hK, H⟩ := limit_complete hm
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have inv : Tendsto (fun n => K / (L n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hL')
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((h.hN.eventually_ge_atTop N₀).and (inv.eventually_le_const hδ))
  have hs : StrictMono fun n => n + n₀ := fun _ _ h => Nat.add_lt_add_right h n₀
  have V := fun n => H (b (n + n₀)) (a (n + n₀)) (r (n + n₀)) (L (n + n₀)) (h.hab _) (h.hpar _) (h.hr _) (hL _)
    (hn₀ (n + n₀) (by omega)).1
  choose v v1 v2 using V
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℕ × ℕ → ℝ, y = fun n =>
    limitWt m (r (n + n₀)) (L (n + n₀)) (fun i l => x (n + n₀) i l - v n i l) := ⟨_, rfl⟩
  have y1 : ∀ n, Summable fun p => y n p ^ 2 := fun n => by rw [hy]; exact (limitWt_sq hm _ _ _).summable
  have y2 : ∀ n, ∑' p, y n p ^ 2 ≤ c + δ := fun n => by
    rw [hy]; simp only
    rw [(limitWt_sq hm _ _ _).tsum_eq]
    have := v2 n (x (n + n₀)) (hx _)
    linarith [hc (n + n₀), (hn₀ (n + n₀) (by omega)).2]
  obtain ⟨y', φ, hφ, hl⟩ := limit_subseq y1 y2
  have h' := (h.comp hs).comp hφ
  have L' : Tendsto (fun n => L (φ n + n₀)) atTop atTop := hL'.comp (hs.tendsto_atTop.comp hφ.tendsto_atTop)
  have F := limit_weak hm h' (fun n => y1 (φ n)) (fun n => y2 (φ n)) hl fun s h0 h1 => by
    have t1 := limit_test_lim hm h' (L := fun n => L (φ n + n₀)) (fun n => hL _) (x := fun n => x (φ n + n₀)) (fun n => hx _) h0 h1
    have t2 := limit_test_zero hm h' L' (u := fun n => limitWt m (r (φ n + n₀)) (L (φ n + n₀)) (v (φ n))) hK
      (Eventually.of_forall fun n p => by
        have w := Real.sqrt_pos.2 (Disk.omega_pos hm p.1)
        have q := firstP_pos p.1
        have l0 : (0 : ℝ) ≤ L (φ n + n₀) := Nat.cast_nonneg _
        unfold limitWt
        split_ifs with hp
        · rw [abs_mul, abs_of_pos w]
          have := mul_le_mul_of_nonneg_left (v1 (φ n) p.1 p.2 hp.1) w.le
          refine this.trans (le_of_eq (by ring))
        · rw [abs_zero]; positivity) h0 h1
    have := t1.sub t2
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    have s1 := (limitWt_test hm ((b ∘ fun n => n + n₀) ∘ φ) ((a ∘ fun n => n + n₀) ∘ φ) ((r ∘ fun n => n + n₀) ∘ φ) n
      (L (φ n + n₀)) s (x (φ n + n₀))).summable
    have s2 := (limitWt_test hm ((b ∘ fun n => n + n₀) ∘ φ) ((a ∘ fun n => n + n₀) ∘ φ) ((r ∘ fun n => n + n₀) ∘ φ) n
      (L (φ n + n₀)) s (v (φ n))).summable
    refine (s1.tsum_sub s2).symm.trans ?_
    refine tsum_congr fun p => ?_
    rw [← sub_mul, hy]
    congr 1
    simp only [limitWt, Function.comp]
    split_ifs
    · ring
    · ring
  have B := limit_bounded_limit (fun n => y1 (φ n)) (fun n => y2 (φ n)) hl
  exact (Disk.diskMin_le F B.1.hasSum).trans B.2

end LowerDegrees

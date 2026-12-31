/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 5: the exterior test in the limit. The target is
`2^m √M (1 - z)^{-m}`, and an array of finite energy that passes the test at every `z ∈ (0, 1)` is feasible on the
disk.
-/
import LowerDegrees.LimitConst
import LowerDegrees.LimitDense

namespace LowerDegrees

open Finset Filter Topology

/-- `ℋ_i(z)`. -/
noncomputable def limitP (m i : ℕ) (z : ℝ) : ℝ := ∑ j ∈ range (i + 1), limitH m i j * z ^ j

theorem limitH_nonneg (m i j : ℕ) : 0 ≤ limitH m i j := by
  unfold limitH
  split_ifs
  · have := Disk.diskC_pos m i; have := Disk.diskD_pos m j; have := Disk.diskD_pos m (i - j); positivity
  · exact le_rfl

theorem limitP_nonneg (m i : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ limitP m i z :=
  sum_nonneg fun j _ => mul_nonneg (limitH_nonneg m i j) (by positivity)

theorem limit_target {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    HasSum (fun i => firstO m i * limitP m i z) (2 ^ m * √(diskM m) / (1 - z) ^ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ → ℝ, F = fun p =>
    firstO (k + 1) (p.1 + p.2) * (limitH (k + 1) (p.1 + p.2) p.1 * z ^ p.1) := ⟨_, rfl⟩
  have F0 : 0 ≤ F := fun p => by
    rw [hF]; exact mul_nonneg (firstO_nonneg _ _) (mul_nonneg (limitH_nonneg _ _ _) (by positivity))
  have row : ∀ j, HasSum (fun l => F (j, l)) (2 ^ (k + 1) * √(diskM (k + 1)) * (((j + k).choose k : ℕ) * z ^ j)) := by
    intro j
    have h := (limitV_hasSum (k + 1) (by omega : 1 ≤ j + (k + 1))).mul_left
      (firstO (k + 1) 0 / limitG (k + 1) (k + 1) * (diskD (k + 1) j * z ^ j))
    have v := limitV_choose (m := k + 1) (by omega) j
    rw [show j + (k + 1) - 1 = j + k by omega, Nat.add_sub_cancel] at v
    convert h using 1
    · funext l
      have y := limit_layer k (j + l)
      rw [hF]; simp only [limitH]
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]
      rw [show j + (k + 1) + l = j + l + (k + 1) by ring]
      linear_combination (diskD (k + 1) j * diskD (k + 1) l * z ^ j) * y
    · rw [← limit_const]
      linear_combination (-(firstO (k + 1) 0 / limitG (k + 1) (k + 1) * z ^ j)) * v
  have col : HasSum (fun j => 2 ^ (k + 1) * √(diskM (k + 1)) * (((j + k).choose k : ℕ) * z ^ j))
      (2 ^ (k + 1) * √(diskM (k + 1)) / (1 - z) ^ (k + 1)) := by
    have := hasSum_choose_mul_geometric_of_norm_lt_one k (r := z) (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
    rw [div_eq_mul_one_div]
    exact this.mul_left _
  have sF : Summable F := (summable_prod_of_nonneg F0).2 ⟨fun j => (row j).summable, by
    simp only [fun j => (row j).tsum_eq]; exact col.summable⟩
  have tF : HasSum F (2 ^ (k + 1) * √(diskM (k + 1)) / (1 - z) ^ (k + 1)) := by
    rw [← (sF.hasSum.prod_fiberwise row).unique col]; exact sF.hasSum
  obtain ⟨G, hG⟩ : ∃ G : ℕ × ℕ → ℝ, G = fun p => firstO (k + 1) p.1 * (limitH (k + 1) p.1 p.2 * z ^ p.2) := ⟨_, rfl⟩
  have inj : Function.Injective fun p : ℕ × ℕ => (p.1 + p.2, p.1) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h ⊢; omega
  have tG : HasSum G (2 ^ (k + 1) * √(diskM (k + 1)) / (1 - z) ^ (k + 1)) := by
    refine (inj.hasSum_iff (f := G) fun x hx => ?_).1 ?_
    · rw [hG]; simp only [limitH]
      rw [ite_eq_right fun h => hx ⟨(x.2, x.1 - x.2), Prod.ext (by simp only; omega) rfl⟩]; ring
    · convert tF using 1; rw [hG, hF]; rfl
  refine tG.prod_fiberwise fun i => ?_
  unfold limitP
  rw [mul_sum, hG]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  simp only [limitH]
  rw [ite_eq_right (by have := mem_range.not.1 hj; omega)]; ring

/-- `ℋ_i` is bounded inside the disk, uniformly in `i`. -/
theorem limitP_bound {m : ℕ} (hm : 1 ≤ m) {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i M, ∑ j ∈ range M, limitH m i j * z ^ j ≤ C := by
  have s : Summable fun j => diskD m j * z ^ j := by
    have hz1 : ‖z‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
    have t0 : Summable fun n : ℕ => (n : ℝ) ^ m * z ^ n := summable_pow_mul_geometric_of_norm_lt_one m hz1
    have t := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ m * z ^ n) 1).2 t0
    rcases h0.eq_or_lt with rfl | hz
    · exact summable_of_ne_finset_zero (s := {0}) fun j hj => by
        rw [zero_pow (by simpa using hj), mul_zero]
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (Disk.diskD_pos m j).le (by positivity)) (fun j => ?_)
      (t.mul_left (1 / z))
    have := mul_le_mul_of_nonneg_right (Disk.diskD_le m j) (by positivity : 0 ≤ z ^ j)
    refine this.trans (le_of_eq ?_)
    push_cast; rw [pow_succ]; field_simp
  refine ⟨Real.exp (2 * m ^ 2) * ∑' j, diskD m j * z ^ j,
    mul_nonneg (by positivity) (tsum_nonneg fun j => mul_nonneg (Disk.diskD_pos m j).le (by positivity)), fun i M => ?_⟩
  have c0 := Disk.diskC_pos m i
  have dz : diskC m i * diskD m i ≤ Real.exp (2 * m ^ 2) := by
    rw [limit_diskC_fst hm, limit_diskD_fst, div_mul_cancel₀ _ (fstd_pos m i).ne']; exact fstζ_le hm i
  calc _ ≤ ∑ j ∈ range M, Real.exp (2 * m ^ 2) * (diskD m j * z ^ j) := by
        refine sum_le_sum fun j _ => ?_
        have dj := Disk.diskD_pos m j
        have zj : 0 ≤ z ^ j := by positivity
        unfold limitH
        split_ifs with h
        · have mo := Disk.diskD_mono hm (by omega : i - j ≤ i)
          calc _ = diskC m i * diskD m (i - j) * (diskD m j * z ^ j) := by ring
            _ ≤ diskC m i * diskD m i * (diskD m j * z ^ j) := by gcongr
            _ ≤ _ := by gcongr
        · rw [zero_mul]; positivity
    _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (s.sum_le_tsum _ fun j _ => mul_nonneg (Disk.diskD_pos m j).le (by positivity))
          (Real.exp_pos _).le

/-- A power series that vanishes on `(0, 1)` is zero. -/
theorem limit_unique {e : ℕ → ℝ} (h : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun n => e n * z ^ n) 0) : ∀ n, e n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have tail : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun k => e (k + n) * z ^ k) 0 := by
      intro z h0 h1
      have := (hasSum_nat_add_iff' n).2 (h z h0 h1)
      rw [sum_eq_zero fun i hi => by rw [ih i (mem_range.1 hi), zero_mul], sub_zero] at this
      have := this.mul_left ((z ^ n)⁻¹)
      rw [mul_zero] at this
      convert this using 2 with k
      rw [pow_add]; field_simp
    have s := (tail (1 / 2) (by norm_num) (by norm_num)).summable.abs
    have T : Tendsto (fun N : ℕ => ∑' k, e (k + n) * (1 / ((N : ℝ) + 2)) ^ k) atTop (𝓝 (∑' k, if k = 0 then e n else 0)) := by
      refine tendsto_tsum_of_dominated_convergence s (fun k => ?_) (Eventually.of_forall fun N k => ?_)
      · have z : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 2)) atTop (𝓝 0) := by
          have := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          refine this.congr fun N => ?_
          push_cast; congr 1; ring
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        · have := (z.pow k).const_mul (e (k + n))
          rw [zero_pow (by omega), mul_zero] at this
          rw [ite_eq_right (by omega)]; exact this
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) (by
          linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])) k
    rw [tsum_ite_eq] at T
    refine tendsto_nhds_unique T (tendsto_const_nhds.congr fun N => ?_)
    have a : (1 : ℝ) / ((N : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    exact (tail _ (by positivity) a).tsum_eq.symm

/-- An array of finite energy that passes the exterior test at every point is feasible. -/
theorem limit_feasible {m : ℕ} (hm : 1 ≤ m) {g : ℕ × ℕ → ℝ} (hg : Summable fun p => g p ^ 2)
    (H : ∀ z : ℝ, 0 < z → z < 1 → ∑' p : ℕ × ℕ, g p * (limitP m p.1 z * z ^ p.2 / √(omega m p.1)) =
      2 ^ m * √(diskM m) / (1 - z) ^ m) : DiskFeasible m fun i l => g (i, l) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ n, HasSum (fun i => ∑ j ∈ range (n + 1), diskTheta m i j * g (i, n - j)) (e n) :=
    ⟨_, fun n => Disk.eqn_hasSum hm (f := fun i l => g (i, l)) hg n⟩
  have key : ∀ z : ℝ, 0 < z → z < 1 → HasSum (fun n => e n * z ^ n) 1 := by
    intro z h0 h1
    obtain ⟨C, hC, hP⟩ := limitP_bound hm h0.le h1
    have M0 := Real.sqrt_pos.2 (Disk.diskM_pos m)
    have ω0 := fun i => Real.sqrt_pos.2 (Disk.omega_pos hm i)
    obtain ⟨κ, hκ⟩ : ∃ κ : ℕ → ℝ, κ = fun i => 1 / (2 ^ m * √(diskM m) * √(omega m i)) := ⟨_, rfl⟩
    have κ0 : ∀ i, 0 < κ i := fun i => by rw [hκ]; have := ω0 i; positivity
    have θ : ∀ i j, diskTheta m i j =
        κ i * PowerSeries.coeff j ((1 - PowerSeries.X) ^ m * PowerSeries.mk (limitH m i)) := by
      intro i j
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hκ, diskTheta,
        Real.sqrt_mul (Disk.diskM_pos m).le, div_eq_mul_one_div, mul_comm, ← mul_assoc]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [Disk.coeff_one_sub_pow, PowerSeries.coeff_mk, limitH]
    -- absolute sums in `j` and the value of `Θ_i`
    have ab : ∀ q i, ∀ M, ∑ j ∈ range M,
        |PowerSeries.coeff j ((1 - PowerSeries.X) ^ q * PowerSeries.mk (limitH m i))| * z ^ j ≤ 2 ^ q * C := by
      intro q i
      induction q with
      | zero =>
        intro M
        simpa only [pow_zero, one_mul, PowerSeries.coeff_mk, abs_of_nonneg (limitH_nonneg m i _)] using hP i M
      | succ q ih =>
        intro M
        have st : ∀ j, |PowerSeries.coeff j ((1 - PowerSeries.X) ^ (q + 1) * PowerSeries.mk (limitH m i))| * z ^ j ≤
            |PowerSeries.coeff j ((1 - PowerSeries.X) ^ q * PowerSeries.mk (limitH m i))| * z ^ j +
            if j = 0 then 0 else
              |PowerSeries.coeff (j - 1) ((1 - PowerSeries.X) ^ q * PowerSeries.mk (limitH m i))| * z ^ (j - 1) := by
          intro j
          rw [pow_succ', mul_assoc, limit_coeff_sub_X]
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · simp
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
            have : z ^ j ≤ z ^ (j - 1) := pow_le_pow_of_le_one h0.le h1.le (by omega)
            refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
            rw [add_mul]
            gcongr
        refine (sum_le_sum fun j _ => st j).trans ?_
        rw [sum_add_distrib, pow_succ]
        have : ∑ j ∈ range M, (if j = 0 then 0 else
            |PowerSeries.coeff (j - 1) ((1 - PowerSeries.X) ^ q * PowerSeries.mk (limitH m i))| * z ^ (j - 1)) ≤
            2 ^ q * C := by
          cases M with
          | zero => simp; positivity
          | succ M => rw [sum_range_succ']; simpa using ih M
        linarith [ih M]
    have val : ∀ q i, HasSum (fun j => PowerSeries.coeff j ((1 - PowerSeries.X) ^ q * PowerSeries.mk (limitH m i)) * z ^ j)
        ((1 - z) ^ q * limitP m i z) := by
      intro q i
      induction q with
      | zero =>
        simp only [pow_zero, one_mul, PowerSeries.coeff_mk]
        refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
        rw [limitH, ite_eq_right (by have := mem_range.not.1 hj; omega), zero_mul]
      | succ q ih =>
        have sh : HasSum (fun j => (if j = 0 then 0 else
            PowerSeries.coeff (j - 1) ((1 - PowerSeries.X) ^ q * PowerSeries.mk (limitH m i))) * z ^ j)
            (z * ((1 - z) ^ q * limitP m i z)) := by
          rw [← hasSum_nat_add_iff' 1]
          simp only [range_one, sum_singleton, ite_true, zero_mul, sub_zero, Nat.succ_ne_zero, ite_false,
            Nat.add_sub_cancel]
          convert ih.mul_left z using 2 with j
          ring
        have := ih.sub sh
        convert this using 1
        · funext j; rw [pow_succ', mul_assoc, limit_coeff_sub_X]; ring
        · ring
    obtain ⟨F, hF⟩ : ∃ F : (ℕ × ℕ) × ℕ → ℝ, F = fun q => diskTheta m q.1.1 q.2 * z ^ q.2 * (g q.1 * z ^ q.1.2) := ⟨_, rfl⟩
    have aF : ∀ p j, |F (p, j)| = κ p.1 * |g p * z ^ p.2| *
        (|PowerSeries.coeff j ((1 - PowerSeries.X) ^ m * PowerSeries.mk (limitH m p.1))| * z ^ j) := by
      intro p j
      have zj : 0 ≤ z ^ j := by positivity
      rw [hF]; simp only
      rw [θ, abs_mul, abs_mul, abs_mul (κ p.1), abs_of_pos (κ0 p.1), abs_of_nonneg zj]; ring
    have S : Summable F := by
      refine Summable.of_abs ((summable_prod_of_nonneg fun _ => abs_nonneg _).2 ⟨fun p => ?_, ?_⟩)
      · have := summable_of_sum_range_le (fun j => by positivity) (ab m p.1)
        exact (this.mul_left (κ p.1 * |g p * z ^ p.2|)).congr fun j => (aF p j).symm
      · have a2 : Summable fun p : ℕ × ℕ => (κ p.1 * z ^ p.2) ^ 2 := by
          have x1 : Summable fun i => κ i ^ 2 := by
            refine ((limitK_summable hm).mul_left ((1 / (2 ^ m * √(diskM m) * √(omega m 0))) ^ 2)).congr fun i => ?_
            rw [← mul_pow, hκ, limitK]
            have := ω0 i; have := ω0 0
            congr 1; field_simp
          have x2 : Summable fun l : ℕ => (z ^ l) ^ 2 := by
            simp only [← pow_mul, mul_comm _ 2]; simp only [pow_mul]
            exact summable_geometric_of_lt_one (by positivity) (by nlinarith)
          refine (x1.mul_of_nonneg x2 (fun _ => sq_nonneg _) fun _ => sq_nonneg _).congr fun p => by ring
        have a3 := ((Disk.summable_mul_of_sq a2 hg).abs).mul_left (2 ^ m * C)
        refine Summable.of_nonneg_of_le (fun p => tsum_nonneg fun _ => abs_nonneg _) (fun p => ?_) a3
        have t := Real.tsum_le_of_sum_range_le (fun j => by positivity) (ab m p.1)
        have e1 : ∑' j, |F (p, j)| = κ p.1 * |g p * z ^ p.2| *
            ∑' j, |PowerSeries.coeff j ((1 - PowerSeries.X) ^ m * PowerSeries.mk (limitH m p.1))| * z ^ j := by
          rw [← tsum_mul_left]
          exact tsum_congr fun j => aF p j
        rw [e1]
        have := mul_le_mul_of_nonneg_left t (mul_nonneg (κ0 p.1).le (abs_nonneg (g p * z ^ p.2)))
        refine this.trans (le_of_eq ?_)
        rw [abs_mul (κ p.1 * z ^ p.2), abs_mul (κ p.1), abs_of_pos (κ0 _), abs_mul]; ring
    have T1 : HasSum F 1 := by
      have f := S.hasSum.prod_fiberwise (g := fun p => κ p.1 * ((1 - z) ^ m * limitP m p.1 z) * (g p * z ^ p.2))
        fun p => by
          convert ((val m p.1).mul_left (κ p.1)).mul_right (g p * z ^ p.2) using 2 with j
          rw [hF]; simp only; rw [θ]; ring
      have v : ∑' p : ℕ × ℕ, κ p.1 * ((1 - z) ^ m * limitP m p.1 z) * (g p * z ^ p.2) = 1 := by
        have h := H z h0 h1
        have o : 0 < (1 - z) ^ m := pow_pos (by linarith) m
        have : ∀ p : ℕ × ℕ, κ p.1 * ((1 - z) ^ m * limitP m p.1 z) * (g p * z ^ p.2) =
            (1 - z) ^ m / (2 ^ m * √(diskM m)) * (g p * (limitP m p.1 z * z ^ p.2 / √(omega m p.1))) := fun p => by
          rw [hκ]; have := ω0 p.1; field_simp
        simp only [this]
        rw [tsum_mul_left, h]; field_simp
      rw [← v, f.tsum_eq]; exact S.hasSum
    -- the other order
    obtain ⟨G, hG⟩ : ∃ G : ℕ × (ℕ × ℕ) → ℝ, G = fun q => if q.2.2 ≤ q.1 then
      diskTheta m q.2.1 q.2.2 * g (q.2.1, q.1 - q.2.2) * z ^ q.1 else 0 := ⟨_, rfl⟩
    have inj : Function.Injective fun q : (ℕ × ℕ) × ℕ => (q.1.2 + q.2, (q.1.1, q.2)) := by
      rintro ⟨⟨i, l⟩, j⟩ ⟨⟨i', l'⟩, j'⟩ h
      simp only [Prod.mk.injEq] at h ⊢; omega
    have TG : HasSum G 1 := by
      refine (inj.hasSum_iff (f := G) fun x hx => ?_).1 ?_
      · rw [hG]
        exact ite_eq_right fun h => hx ⟨((x.2.1, x.1 - x.2.2), x.2.2), Prod.ext (by simp only; omega) rfl⟩
      · convert T1 using 1
        funext q
        simp only [Function.comp, hG, hF]
        rw [ite_eq_left (by omega), Nat.add_sub_cancel, pow_add]; ring
    refine TG.prod_fiberwise fun n => ?_
    have f := (TG.summable.prod_factor n).hasSum.prod_fiberwise fun i => hasSum_sum_of_ne_finset_zero (s := range (n + 1))
      (f := fun j => G (n, (i, j))) fun j hj => by
        rw [hG]; exact ite_eq_right (by have := mem_range.not.1 hj; simp only; omega)
    have k := (he n).mul_right (z ^ n)
    have : (fun i => ∑ j ∈ range (n + 1), G (n, (i, j))) =
        fun i => (∑ j ∈ range (n + 1), diskTheta m i j * g (i, n - j)) * z ^ n := by
      funext i
      rw [sum_mul]
      refine sum_congr rfl fun j hj => ?_
      rw [hG]; exact ite_eq_left (by have := mem_range.1 hj; simp only; omega)
    rw [this] at f
    rw [← f.unique k]; exact (TG.summable.prod_factor n).hasSum
  have z0 := limit_unique (e := fun n => e n - if n = 0 then 1 else 0) fun z h0 h1 => by
    have a := key z h0 h1
    have b : HasSum (fun n : ℕ => (if n = 0 then (1 : ℝ) else 0) * z ^ n) 1 := by
      convert hasSum_ite_eq (0 : ℕ) (1 : ℝ) using 2 with n
      split_ifs with h
      · rw [h]; simp
      · ring
    have := a.sub b
    rw [sub_self] at this
    convert this using 2 with n
    ring
  intro n
  have := z0 n
  rw [← sub_eq_zero.1 this]
  exact he n

end LowerDegrees

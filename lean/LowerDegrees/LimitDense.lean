/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 5: finite polynomial null vectors are dense in the
kernel of `Θ`. The paper multiplies by `((1 - z)/(1 - ρz))^m` and lets `ρ ↑ 1`; here a vector orthogonal to the
finite null vectors is shown to be orthogonal to the kernel, by `2m + 1` factors `1 - z` and the weak
convergence `z^k → 0`.
-/
import LowerDegrees.LimitMult
import LowerDegrees.DiskMin

namespace LowerDegrees

open Finset Filter Topology

section shift
variable {w u : ℕ × ℕ → ℝ}

/-- Multiplication by `z^k`. -/
def limitS (k : ℕ) (u : ℕ × ℕ → ℝ) : ℕ × ℕ → ℝ := fun p => if p.2 < k then 0 else u (p.1, p.2 - k)

theorem limit_shift_hasSum (k : ℕ) (f : ℕ × ℕ → ℝ) (h0 : ∀ i l, l < k → f (i, l) = 0) (a : ℝ) :
    HasSum (fun p : ℕ × ℕ => f (p.1, p.2 + k)) a ↔ HasSum f a := by
  have inj : Function.Injective fun p : ℕ × ℕ => (p.1, p.2 + k) := fun p q h => by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2
  refine inj.hasSum_iff fun p hp => h0 p.1 p.2 ?_
  by_contra h
  exact hp ⟨(p.1, p.2 - k), Prod.ext rfl (by simp only; omega)⟩

theorem limitS_summable (k : ℕ) (hu : Summable fun p => u p ^ 2) : Summable fun p => limitS k u p ^ 2 := by
  refine ((limit_shift_hasSum k _ (fun i l h => ?_) _).1 (?_ : HasSum _ (∑' p, u p ^ 2))).summable
  · simp [limitS, h]
  · convert hu.hasSum using 2 with p; simp [limitS]

theorem limit_left_summable (k : ℕ) (hw : Summable fun p => w p ^ 2) :
    Summable fun p : ℕ × ℕ => w (p.1, p.2 + k) ^ 2 :=
  hw.comp_injective (i := fun p : ℕ × ℕ => (p.1, p.2 + k)) fun p q h => by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h; exact Prod.ext h.1 h.2

theorem limit_adj (k : ℕ) (w u : ℕ × ℕ → ℝ) :
    ∑' p, w p * limitS k u p = ∑' p : ℕ × ℕ, w (p.1, p.2 + k) * u p := by
  have h := limit_shift_hasSum k (fun p => w p * limitS k u p) (fun i l h => by simp [limitS, h])
  have e : (fun p : ℕ × ℕ => w (p.1, p.2 + k) * limitS k u (p.1, p.2 + k)) = fun p => w (p.1, p.2 + k) * u p := by
    funext p; simp [limitS]
  simp only [e] at h
  by_cases s : Summable fun p => w p * limitS k u p
  · exact ((h _).2 s.hasSum).tsum_eq.symm
  · rw [tsum_eq_zero_of_not_summable s, tsum_eq_zero_of_not_summable]
    exact fun s' => s ((h _).1 s'.hasSum).summable

theorem limit_cs (hw : Summable fun p => w p ^ 2) (hu : Summable fun p => u p ^ 2) :
    (∑' p, w p * u p) ^ 2 ≤ (∑' p, w p ^ 2) * ∑' p, u p ^ 2 := by
  have h := abs_real_inner_le_norm (Disk.toHil w hw) (Disk.toHil u hu)
  rw [Disk.hil_inner] at h
  simp only [Disk.toHil_apply] at h
  rw [← Disk.norm_toHil hw.hasSum, ← Disk.norm_toHil hu.hasSum, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- `z^k → 0` weakly. -/
theorem limit_shift_weak (hw : Summable fun p => w p ^ 2) (hu : Summable fun p => u p ^ 2) :
    Tendsto (fun k => ∑' p, w p * limitS k u p) atTop (𝓝 0) := by
  have T : Tendsto (fun k => ∑' p : ℕ × ℕ, if k ≤ p.2 then w p ^ 2 else 0) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun _ : ℕ × ℕ => (0 : ℝ))
      (f := fun (k : ℕ) (p : ℕ × ℕ) => if k ≤ p.2 then w p ^ 2 else 0) hw (fun p => ?_) ?_
    · simpa using this
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop p.2] with k hk
      rw [ite_eq_right (by omega)]
    · refine Eventually.of_forall fun k p => ?_
      split_ifs <;> simp [sq_nonneg]
  have B : ∀ k, (∑' p, w p * limitS k u p) ^ 2 ≤
      (∑' p : ℕ × ℕ, if k ≤ p.2 then w p ^ 2 else 0) * ∑' p, u p ^ 2 := by
    intro k
    rw [limit_adj]
    refine (limit_cs (limit_left_summable k hw) hu).trans (le_of_eq ?_)
    congr 1
    have s := (limit_left_summable k hw).hasSum
    have := (limit_shift_hasSum k (fun p => if k ≤ p.2 then w p ^ 2 else 0)
      (fun i l h => by simp only; rw [ite_eq_right (by omega)]) (∑' p : ℕ × ℕ, w (p.1, p.2 + k) ^ 2)).1 (by
        simpa using s)
    exact this.tsum_eq.symm
  have T2 := T.mul_const (∑' p, u p ^ 2)
  rw [zero_mul] at T2
  have T3 := squeeze_zero (fun k => sq_nonneg _) B T2
  have T4 := T3.sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at T4
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 T4

end shift

/-- The kernel of `Θ`. -/
def LimitKer (m : ℕ) (u : ℕ × ℕ → ℝ) : Prop :=
  ∀ n, HasSum (fun i => ∑ j ∈ range (n + 1), diskTheta m i j * u (i, n - j)) 0

theorem LimitKer.shift {m : ℕ} {u : ℕ × ℕ → ℝ} (h : LimitKer m u) (k : ℕ) : LimitKer m (limitS k u) := by
  intro n
  rcases Nat.lt_or_ge n k with hn | hn
  · convert hasSum_zero with i
    refine sum_eq_zero fun j _ => ?_
    simp only [limitS]
    rw [ite_eq_left (by omega), mul_zero]
  · convert h (n - k) using 2 with i
    have : range (n - k + 1) ⊆ range (n + 1) := range_subset_range.2 (by omega)
    rw [← sum_subset this]
    · refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      simp only [limitS]
      rw [ite_eq_right (by omega), show n - j - k = n - k - j by omega]
    · intro j _ hj
      have := mem_range.not.1 hj
      simp only [limitS]
      rcases Nat.lt_or_ge n j with h2 | h2
      · have : n + 1 ≤ j := by omega
        have := mem_range.1 ‹j ∈ range (n + 1)›
        omega
      · rw [ite_eq_left (by omega), mul_zero]

/-- One factor `1 - z` can be removed. -/
theorem limit_descend {m : ℕ} {w : ℕ × ℕ → ℝ} (hw : Summable fun p => w p ^ 2)
    (H : ∀ u : ℕ × ℕ → ℝ, Summable (fun p => u p ^ 2) → LimitKer m u →
      ∑' p : ℕ × ℕ, (w p - w (p.1, p.2 + 1)) * u p = 0)
    {u : ℕ × ℕ → ℝ} (hu : Summable fun p => u p ^ 2) (hk : LimitKer m u) : ∑' p, w p * u p = 0 := by
  have c : ∀ k, ∑' p, w p * limitS k u p = ∑' p, w p * u p := by
    intro k
    induction k with
    | zero => simp [limitS]
    | succ k ih =>
      have h := H _ (limitS_summable k hu) (hk.shift k)
      simp only [sub_mul] at h
      rw [Summable.tsum_sub (Disk.summable_mul_of_sq hw (limitS_summable k hu))
        (Disk.summable_mul_of_sq (limit_left_summable 1 hw) (limitS_summable k hu)), ih, ← limit_adj, sub_eq_zero] at h
      rw [h]
      refine tsum_congr fun p => ?_
      congr 1
      simp only [limitS]
      by_cases h1 : p.2 < 1
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        by_cases h2 : p.2 - 1 < k
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega), Nat.sub_sub, Nat.add_comm 1 k]
  have := limit_shift_weak hw hu
  simp only [c] at this
  exact tendsto_nhds_unique tendsto_const_nhds this

/-- `√(ω_0/ω_i)`. -/
noncomputable def limitK (m i : ℕ) : ℝ := √(omega m 0) / √(omega m i)

theorem limitK_nonneg (m i : ℕ) : 0 ≤ limitK m i := by unfold limitK; positivity

/-- `W` after `q` factors `1 - z`. -/
noncomputable def limitW (m q : ℕ) (v : ℕ → ℝ) (p : ℕ × ℕ) : ℝ := limitK m p.1 *
  ∑ n ∈ range (p.1 + 1 + q), PowerSeries.coeff n ((1 - PowerSeries.X) ^ q * PowerSeries.mk (limitH m p.1)) * v (p.2 + n)

theorem limit_coeff_large (m i q : ℕ) {n : ℕ} (hn : i + q < n) :
    PowerSeries.coeff n ((1 - PowerSeries.X) ^ q * PowerSeries.mk (limitH m i)) = 0 := by
  induction q generalizing n with
  | zero => simp [limitH, show ¬ n ≤ i by omega]
  | succ q ih =>
    rw [pow_succ', mul_assoc, limit_coeff_sub_X, ih (by omega), ite_eq_right (by omega), ih (by omega), sub_zero]

theorem limitW_succ (m q : ℕ) (v : ℕ → ℝ) (p : ℕ × ℕ) :
    limitW m (q + 1) v p = limitW m q v p - limitW m q v (p.1, p.2 + 1) := by
  unfold limitW
  rw [← mul_sub]
  congr 1
  obtain ⟨M, hM⟩ : ∃ M, M = p.1 + 1 + q := ⟨_, rfl⟩
  rw [show p.1 + 1 + (q + 1) = M + 1 by omega, ← hM]
  have big := limit_coeff_large m p.1 q (n := M) (by omega)
  have st : ∀ n, PowerSeries.coeff n ((1 - PowerSeries.X) ^ (q + 1) * PowerSeries.mk (limitH m p.1)) =
      PowerSeries.coeff n ((1 - PowerSeries.X) ^ q * PowerSeries.mk (limitH m p.1)) - if n = 0 then 0 else
        PowerSeries.coeff (n - 1) ((1 - PowerSeries.X) ^ q * PowerSeries.mk (limitH m p.1)) := fun n => by
    rw [pow_succ', mul_assoc, limit_coeff_sub_X]
  simp only [st, sub_mul, sum_sub_distrib]
  congr 1
  · rw [sum_range_succ, big, zero_mul, add_zero]
  · rw [sum_range_succ']
    simp only [ite_true, zero_mul, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
    exact sum_congr rfl fun n _ => by rw [show p.2 + 1 + n = p.2 + (n + 1) by ring]

theorem limitW_summable {m : ℕ} {v : ℕ → ℝ} (h : Summable fun p => limitW m 0 v p ^ 2) (q : ℕ) :
    Summable fun p => limitW m q v p ^ 2 := by
  induction q with
  | zero => exact h
  | succ q ih =>
    simp only [limitW_succ]
    refine Summable.of_nonneg_of_le (fun p => sq_nonneg _) (fun p => ?_)
      ((ih.add (limit_left_summable 1 ih)).mul_left 2)
    nlinarith [sq_nonneg (limitW m q v p + limitW m q v (p.1, p.2 + 1))]

theorem limit_cs_nat {f g : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : ∀ M, ∑ l ∈ range M, f l ^ 2 ≤ A ^ 2)
    (hg : ∀ M, ∑ l ∈ range M, g l ^ 2 ≤ B ^ 2) :
    Summable (fun l => |f l * g l|) ∧ ∑' l, |f l * g l| ≤ A * B := by
  have h : ∀ M, ∑ l ∈ range M, |f l * g l| ≤ A * B := by
    intro M
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ (∑ l ∈ range M, |f l| ^ 2) * ∑ l ∈ range M, |g l| ^ 2 := by
          simp only [abs_mul]; exact sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ A ^ 2 * B ^ 2 := by
          simp only [sq_abs]; exact mul_le_mul (hf M) (hg M) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  exact ⟨summable_of_sum_range_le (fun _ => abs_nonneg _) h, Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) h⟩

theorem limit_omega_low {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : ((i : ℝ) + 1) ^ 2 ≤ omega m i := (first_omega hm i).1

theorem limitK_summable {m : ℕ} (hm : 1 ≤ m) : Summable fun i => limitK m i ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (Disk.summable_sq_inv.mul_left (omega m 0))
  unfold limitK
  have o := limit_omega_low hm i
  have p : 0 < omega m i := Disk.omega_pos hm i
  have p0 : 0 < omega m 0 := Disk.omega_pos hm 0
  rw [div_pow, Real.sq_sqrt p.le, Real.sq_sqrt p0.le, mul_one_div]
  exact div_le_div_of_nonneg_left p0.le (by positivity) o

/-- After `2m + 1` factors the pairing with the kernel can be summed in any order. -/
theorem limit_top {m : ℕ} (hm : 1 ≤ m) {v : ℕ → ℝ} (hv : Summable fun n => v n ^ 2) {u : ℕ × ℕ → ℝ}
    (hu : Summable fun p => u p ^ 2) (hk : LimitKer m u) : ∑' p, limitW m (2 * m + 1) v p * u p = 0 := by
  obtain ⟨C, hC, H⟩ := limit_mult hm
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℕ → ℝ, τ = fun i n =>
    PowerSeries.coeff n ((1 - PowerSeries.X) ^ (2 * m + 1) * PowerSeries.mk (limitH m i)) := ⟨_, rfl⟩
  have Hτ : ∀ i M, ∑ n ∈ range M, |τ i n| ≤ C := fun i M => by rw [hτ]; exact H i M
  obtain ⟨V, hV⟩ : ∃ V, V = √(∑' n, v n ^ 2) := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; positivity
  have hV2 : ∀ n M, ∑ l ∈ range M, v (l + n) ^ 2 ≤ V ^ 2 := fun n M => by
    rw [hV, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
    have := hv.sum_le_tsum ((range M).map (addRightEmbedding n)) fun _ _ => sq_nonneg _
    simpa using this
  have hu1 := (summable_prod_of_nonneg (fun p => sq_nonneg (u p))).1 hu
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, A = fun i => √(∑' l, u (i, l) ^ 2) := ⟨_, rfl⟩
  have A0 : ∀ i, 0 ≤ A i := fun i => by rw [hA]; positivity
  have A2 : ∀ i, A i ^ 2 = ∑' l, u (i, l) ^ 2 := fun i => by
    rw [hA]; exact Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)
  have hu2 : ∀ i M, ∑ l ∈ range M, u (i, l) ^ 2 ≤ A i ^ 2 := fun i M => by
    rw [A2]; exact (hu1.1 i).sum_le_tsum _ fun _ _ => sq_nonneg _
  have cs := fun i n => limit_cs_nat V0 (A0 i) (hV2 n) (hu2 i)
  obtain ⟨F, hF⟩ : ∃ F : ℕ × (ℕ × ℕ) → ℝ, F = fun q =>
    limitK m q.1 * τ q.1 q.2.1 * (v (q.2.2 + q.2.1) * u (q.1, q.2.2)) := ⟨_, rfl⟩
  have inner : ∀ i, Summable (fun q : ℕ × ℕ => |F (i, q)|) ∧ ∑' q : ℕ × ℕ, |F (i, q)| ≤ limitK m i * (C * (V * A i)) := by
    intro i
    have e : ∀ n l, |F (i, (n, l))| = limitK m i * |τ i n| * |v (l + n) * u (i, l)| := fun n l => by
      rw [hF]; simp only; rw [abs_mul, abs_mul, abs_of_nonneg (limitK_nonneg m i)]
    have t : ∀ n, ∑' l, |F (i, (n, l))| ≤ limitK m i * (V * A i) * |τ i n| := fun n => by
      simp only [e]; rw [tsum_mul_left]
      have := mul_le_mul_of_nonneg_left (cs i n).2 (mul_nonneg (limitK_nonneg m i) (abs_nonneg (τ i n)))
      linarith
    have s1 : Summable fun n => |τ i n| := summable_of_sum_range_le (fun _ => abs_nonneg _) (Hτ i)
    have s2 : Summable fun n => ∑' l, |F (i, (n, l))| :=
      Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => abs_nonneg _) t (s1.mul_left _)
    have S : Summable (fun q : ℕ × ℕ => |F (i, q)|) :=
      (summable_prod_of_nonneg fun _ => abs_nonneg _).2 ⟨fun n => by simp only [e]; exact (cs i n).1.mul_left _, s2⟩
    refine ⟨S, ?_⟩
    rw [S.tsum_prod]
    calc _ ≤ ∑' n, limitK m i * (V * A i) * |τ i n| := s2.tsum_le_tsum t (s1.mul_left _)
      _ = limitK m i * (V * A i) * ∑' n, |τ i n| := tsum_mul_left
      _ ≤ limitK m i * (V * A i) * C := mul_le_mul_of_nonneg_left
          (Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) (Hτ i))
          (mul_nonneg (limitK_nonneg m i) (mul_nonneg V0 (A0 i)))
      _ = _ := by ring
  have SF : Summable F := by
    refine Summable.of_abs ((summable_prod_of_nonneg fun _ => abs_nonneg _).2 ⟨fun i => (inner i).1, ?_⟩)
    refine Summable.of_nonneg_of_le (fun i => tsum_nonneg fun _ => abs_nonneg _) (fun i => (inner i).2) ?_
    have sA : Summable fun i => A i ^ 2 := by simp only [A2]; exact hu1.2
    have := (Disk.summable_mul_of_sq (limitK_summable hm) sA).mul_left (C * V)
    refine this.congr fun i => by ring
  obtain ⟨T, hT⟩ := SF
  -- first order: `(i, l)`, then `n`
  have o1 : HasSum (fun p : ℕ × ℕ => limitW m (2 * m + 1) v p * u p) T := by
    obtain ⟨e, he⟩ : ∃ e : (ℕ × ℕ) × ℕ ≃ ℕ × (ℕ × ℕ), ∀ x, e x = (x.1.1, (x.2, x.1.2)) :=
      ⟨⟨fun x => (x.1.1, (x.2, x.1.2)), fun x => ((x.1, x.2.2), x.2.1), fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩
    refine ((e.hasSum_iff (f := F)).2 hT).prod_fiberwise fun p => ?_
    have : limitW m (2 * m + 1) v p * u p = ∑ n ∈ range (p.1 + 1 + (2 * m + 1)), (F ∘ e) (p, n) := by
      unfold limitW
      rw [mul_sum, sum_mul]
      refine sum_congr rfl fun n _ => ?_
      simp only [Function.comp, he, hF, hτ]; ring
    rw [this]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    simp only [Function.comp, he, hF, hτ]
    rw [limit_coeff_large m p.1 (2 * m + 1) (by have := mem_range.not.1 hn; omega)]; ring
  rw [o1.tsum_eq]
  -- second order: `N = l + n`, then `i`, then `n`
  obtain ⟨G, hG⟩ : ∃ G : ℕ × (ℕ × ℕ) → ℝ, G = fun q => if q.2.2 ≤ q.1 then
    limitK m q.2.1 * τ q.2.1 q.2.2 * (v q.1 * u (q.2.1, q.1 - q.2.2)) else 0 := ⟨_, rfl⟩
  have inj : Function.Injective fun q : ℕ × (ℕ × ℕ) => (q.2.2 + q.2.1, (q.1, q.2.1)) := by
    rintro ⟨i, n, l⟩ ⟨i', n', l'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  have hTG : HasSum G T := by
    refine (inj.hasSum_iff (f := G) fun x hx => ?_).1 ?_
    · rw [hG]; simp only
      refine ite_eq_right fun h => hx ⟨(x.2.1, (x.2.2, x.1 - x.2.2)), ?_⟩
      exact Prod.ext (by simp only; omega) rfl
    · convert hT using 1
      funext q; simp [hG, hF]
  have fib : ∀ N, HasSum (fun q : ℕ × ℕ => G (N, q)) 0 := by
    intro N
    have s := (hTG.summable.prod_factor N)
    have key : HasSum (fun i => ∑ n ∈ range (N + 1), G (N, (i, n))) 0 := by
      obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ m * √(diskM m) * √(omega m 0) := ⟨_, rfl⟩
      have rel : ∀ i n, limitK m i * τ i n = c * ∑ x ∈ antidiagonal n,
          PowerSeries.coeff x.1 ((1 - PowerSeries.X : PowerSeries ℝ) ^ (m + 1)) * diskTheta m i x.2 := by
        intro i n
        have th : PowerSeries.C (2 ^ m * √(diskM m * omega m i)) * PowerSeries.mk (diskTheta m i) =
            (1 - PowerSeries.X) ^ m * PowerSeries.mk (limitH m i) := by
          ext k
          have pz : 0 < 2 ^ m * √(diskM m * omega m i) := by
            have := Real.sqrt_pos.2 (mul_pos (Disk.diskM_pos m) (Disk.omega_pos hm i)); positivity
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mk, diskTheta, mul_div_cancel₀ _ pz.ne',
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          refine sum_congr rfl fun j _ => ?_
          rw [Disk.coeff_one_sub_pow, PowerSeries.coeff_mk, limitH]
        have h2 : τ i n = 2 ^ m * √(diskM m * omega m i) * ∑ x ∈ antidiagonal n,
            PowerSeries.coeff x.1 ((1 - PowerSeries.X : PowerSeries ℝ) ^ (m + 1)) * diskTheta m i x.2 := by
          rw [hτ]; simp only
          rw [show 2 * m + 1 = (m + 1) + m by ring, pow_add, mul_assoc, ← th, ← mul_assoc,
            mul_comm _ (PowerSeries.C _), mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
          simp only [PowerSeries.coeff_mk]
        rw [h2, hc, limitK, Real.sqrt_mul (Disk.diskM_pos m).le]
        have := Real.sqrt_pos.2 (Disk.omega_pos hm i)
        field_simp
      have conv : ∀ i, ∑ n ∈ range (N + 1), G (N, (i, n)) = c * v N * ∑ x ∈ antidiagonal N,
          PowerSeries.coeff x.1 ((1 - PowerSeries.X : PowerSeries ℝ) ^ (m + 1)) *
            ∑ j ∈ range (x.2 + 1), diskTheta m i j * u (i, x.2 - j) := by
        intro i
        have a1 : ∑ x ∈ antidiagonal N, PowerSeries.coeff x.1 ((1 - PowerSeries.X : PowerSeries ℝ) ^ (m + 1)) *
            ∑ j ∈ range (x.2 + 1), diskTheta m i j * u (i, x.2 - j) =
            PowerSeries.coeff N ((1 - PowerSeries.X : PowerSeries ℝ) ^ (m + 1) *
              (PowerSeries.mk (diskTheta m i) * PowerSeries.mk fun l => u (i, l))) := by
          rw [PowerSeries.coeff_mul]
          refine sum_congr rfl fun x _ => ?_
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          simp only [PowerSeries.coeff_mk]
        rw [a1, ← mul_assoc, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
        refine sum_congr rfl fun n hn => ?_
        have hn' : n ≤ N := by have := mem_range.1 hn; omega
        rw [hG]; simp only
        rw [ite_eq_left hn', rel, PowerSeries.coeff_mul]
        simp only [PowerSeries.coeff_mk]
        ring
      simp only [conv]
      have := hasSum_sum (s := antidiagonal N) fun x _ => (hk x.2).mul_left
        (PowerSeries.coeff x.1 ((1 - PowerSeries.X : PowerSeries ℝ) ^ (m + 1)))
      simpa using this.mul_left (c * v N)
    have := s.hasSum.prod_fiberwise fun i => (hasSum_sum_of_ne_finset_zero (s := range (N + 1))
      (f := fun n => G (N, (i, n))) fun n hn => by
        rw [hG]; exact ite_eq_right (by have := mem_range.not.1 hn; simp only; omega))
    rw [← this.unique key]; exact s.hasSum
  exact (hTG.prod_fiberwise fib).unique hasSum_zero

/-- A vector orthogonal to the finite null vectors is orthogonal to the kernel. -/
theorem limit_orth {m : ℕ} (hm : 1 ≤ m) {w u : ℕ × ℕ → ℝ} (hw : Summable fun p => w p ^ 2)
    (hu : Summable fun p => u p ^ 2) (hk : LimitKer m u)
    (h : ∀ i l, w (i, l) = limitK m i * ∑ j ∈ range (i + 1), limitH m i j * w (0, l + j)) : ∑' p, w p * u p = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, v = fun n => w (0, n) := ⟨_, rfl⟩
  have e : w = limitW m 0 v := by
    funext p
    rw [h p.1 p.2, limitW]
    simp [hv]
  have sv : Summable fun n => v n ^ 2 := by rw [hv]; exact hw.prod_factor 0
  have s0 : Summable fun p => limitW m 0 v p ^ 2 := by rw [← e]; exact hw
  have D : ∀ q, q ≤ 2 * m + 1 → ∀ u : ℕ × ℕ → ℝ, Summable (fun p => u p ^ 2) → LimitKer m u →
      ∑' p, limitW m (2 * m + 1 - q) v p * u p = 0 := by
    intro q
    induction q with
    | zero => exact fun _ u hu hk => limit_top hm sv hu hk
    | succ q ih =>
      intro hq u hu hk
      refine limit_descend (limitW_summable s0 _) (fun u hu hk => ?_) hu hk
      have := ih (by omega) u hu hk
      rw [show 2 * m + 1 - q = 2 * m + 1 - (q + 1) + 1 by omega] at this
      simpa only [limitW_succ] using this
  have := D (2 * m + 1) le_rfl u hu hk
  rw [Nat.sub_self, ← e] at this
  exact this

/-- The finite null vector with the entry one at `(i, l)`. -/
noncomputable def limitN (m : ℕ) (p : ℕ × ℕ) : Disk.Hil :=
  lp.single 2 p (1 : ℝ) - ∑ j ∈ range (p.1 + 1), (limitK m p.1 * limitH m p.1 j) • lp.single 2 (0, p.2 + j) (1 : ℝ)

/-- **Finite null vectors are dense in the kernel.** -/
theorem limit_dense {m : ℕ} (hm : 1 ≤ m) {u : Disk.Hil} (hk : LimitKer m fun p => u p) :
    u ∈ (Submodule.span ℝ (Set.range (limitN m))).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
  intro w hw
  rw [Disk.hil_inner]
  refine limit_orth hm (Disk.hil_summable w) (Disk.hil_summable u) hk fun i l => ?_
  have h := (Submodule.mem_orthogonal _ _).1 hw _ (Submodule.subset_span ⟨(i, l), rfl⟩)
  rw [real_inner_comm, limitN, inner_sub_right, inner_sum, lp.inner_single_right, sub_eq_zero] at h
  simp only [real_inner_smul_right, lp.inner_single_right] at h
  rw [mul_sum]
  simpa [mul_assoc] using h

end LowerDegrees

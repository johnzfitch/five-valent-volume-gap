/-
"The Cost of Lower Degrees in the Five-Spin Problem", Proposition 5.1 (the limit of `E_∞` and of the minimising
arrays) and Theorem 5.2 (the transition).
-/
import LowerDegrees.LimitUpper

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope Filter Topology

theorem limit_adm {b a r : ℕ} (h : Admissible b a r) : a + 2 ≤ b ∧ a % 2 = b % 2 ∧ r ≤ a := by
  obtain ⟨-, h2, h3, h4⟩ := h
  exact ⟨by omega, by omega, h4⟩

theorem limit_seq {m : ℕ} {b a r : ℕ → ℕ} (h : ∀ n, Admissible (b n) (a n) (r n))
    (hN : ∀ n : ℕ, (n : ℝ) ≤ layerScale (b n) m (a n) (r n)) : LimitSeq m b a r :=
  ⟨fun n => (limit_adm (h n)).1, fun n => (limit_adm (h n)).2.1, fun n => (limit_adm (h n)).2.2,
    tendsto_atTop_mono hN tendsto_natCast_atTop_atTop⟩

theorem limit_above {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ b a r L : ℕ, Admissible b a r → (n₀ : ℝ) ≤ layerScale b m a r → n₀ ≤ L →
      layerMin b m a r L ≤ diskMin m + (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r) + ε := by
  by_contra! H
  choose b a r L h1 h2 h3 h4 using fun n : ℕ => H (n + 4)
  have hN : ∀ n : ℕ, (n : ℝ) + 4 ≤ layerScale (b n) m (a n) (r n) := fun n => by exact_mod_cast h2 n
  obtain ⟨n, hn⟩ := limit_limsup hm (limit_seq h1 fun n => by linarith [hN n]) (L := L)
    (fun n => by have := h3 n; omega)
    (tendsto_atTop_mono (fun n => show n ≤ L n by have := h3 n; omega) tendsto_id) (fun n => by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith [hN n]) hε
  exact absurd hn (not_le.2 (h4 n))

theorem limit_below {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ b a r L : ℕ, Admissible b a r → (n₀ : ℝ) ≤ layerScale b m a r → n₀ ≤ L →
      diskMin m + (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r) - ε ≤ layerMin b m a r L := by
  by_contra! H
  choose b a r L h1 h2 h3 h4 using fun n : ℕ => H (n + 1)
  have hN : ∀ n : ℕ, (n : ℝ) + 1 ≤ layerScale (b n) m (a n) (r n) := fun n => by exact_mod_cast h2 n
  have hL : ∀ n, 1 ≤ L n := fun n => by have := h3 n; omega
  have X : ∀ n, ∃ x, LayerFeasible (b n) m (a n) (r n) (L n) x ∧ layerCost m (r n) (L n) x ≤
      diskMin m - ε + (m : ℝ) ^ 2 / (2 * L n) * Real.log (1 + layerScale (b n) m (a n) (r n)) := by
    intro n
    by_contra! hx
    obtain ⟨p1, p2, p3⟩ := limit_adm (h1 n)
    have := first_le_min p1 p2 p3 (hL n) fun x hx' => (hx x hx').le
    linarith [h4 n]
  choose x x1 x2 using X
  have := limit_liminf hm (limit_seq h1 fun n => by linarith [hN n]) hL
    (tendsto_atTop_mono (fun n => show n ≤ L n by have := h3 n; omega) tendsto_id) x1 x2
  linarith

/-- **Theorem 5.2 (the transition)**, which contains the last two sentences of Theorem 1.2. -/
theorem transition' {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ L₀ : ℝ, ∀ b a r L : ℕ, Admissible b a r → N₀ ≤ layerScale b m a r → L₀ ≤ L →
      |layerMin b m a r L - (diskMin m + (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r))| ≤
        ε := by
  obtain ⟨n₁, H1⟩ := limit_above hm hε
  obtain ⟨n₂, H2⟩ := limit_below hm hε
  refine ⟨max n₁ n₂, max n₁ n₂, fun b a r L h hN hL => ?_⟩
  have u := H1 b a r L h ((le_max_left _ _).trans hN) (by exact_mod_cast (le_max_left _ _).trans hL)
  have l := H2 b a r L h ((le_max_right _ _).trans hN) (by exact_mod_cast (le_max_right _ _).trans hL)
  rw [abs_le]
  constructor <;> linarith

/-- With all layers present the logarithm is absorbed. -/
theorem limit_all {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℝ, ∀ b a r : ℕ, Admissible b a r →
    N₀ ≤ layerScale b m a r → |layerMin b m a r (r + 1) - diskMin m| ≤ ε := by
  obtain ⟨N₀, L₀, H⟩ := transition' hm (by positivity : 0 < ε / 2)
  refine ⟨max (max N₀ (2 * L₀)) (max 1 ((8 * (m : ℝ) ^ 2 / ε) ^ 2)), fun b a r h hN => ?_⟩
  have N1 := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have N2 := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have N3 := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have N4 := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have S := firstScale_succ (m := m) (limit_adm h).1 r
  have t := H b a r (r + 1) h N1 (by push_cast; linarith)
  obtain ⟨N, hNe⟩ : ∃ N, N = layerScale b m a r := ⟨_, rfl⟩
  rw [← hNe] at N3 N4 S t
  obtain ⟨q, hq⟩ : ∃ q, q = √N := ⟨_, rfl⟩
  have N0 : 0 < N := by linarith
  have q0 : 0 < q := by rw [hq]; exact Real.sqrt_pos.2 N0
  have q2 : q ^ 2 = N := by rw [hq, Real.sq_sqrt N0.le]
  have q1 : 8 * (m : ℝ) ^ 2 / ε ≤ q := by rw [hq]; exact Real.le_sqrt_of_sq_le N4
  have lg : Real.log (1 + N) ≤ 4 * q := by
    have e : (1 : ℝ) + N ≤ (2 * q) ^ 2 := by nlinarith
    calc _ ≤ Real.log ((2 * q) ^ 2) := Real.log_le_log (by linarith) e
      _ = 2 * Real.log (2 * q) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (2 * q) := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * q)]
      _ = _ := by ring
  have l0 : 0 ≤ Real.log (1 + N) := Real.log_nonneg (by linarith)
  have a0 : 0 ≤ (m : ℝ) ^ 2 / (2 * (r + 1 : ℕ)) * Real.log (1 + N) := by positivity
  have a1 : (m : ℝ) ^ 2 / (2 * (r + 1 : ℕ)) * Real.log (1 + N) ≤ ε / 2 := by
    calc _ ≤ (m : ℝ) ^ 2 / N * (4 * q) := by
          push_cast; gcongr
      _ = 4 * (m : ℝ) ^ 2 / q := by rw [← q2]; field_simp
      _ ≤ ε / 2 := by
          rw [div_le_iff₀ hε] at q1
          rw [div_le_iff₀ q0]; linarith
  rw [abs_le] at t ⊢
  constructor <;> linarith

/-- The minimising arrays converge in norm. -/
theorem limit_minimisers {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℕ → ℝ} (hf : DiskFeasible m f)
    (hf' : HasSum (fun p : ℕ × ℕ => f p.1 p.2 ^ 2) (diskMin m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ b a r : ℕ, Admissible b a r → (n₀ : ℝ) ≤ layerScale b m a r →
      ∀ x : ℕ → ℕ → ℝ, LayerFeasible b m a r (r + 1) x → layerCost m r (r + 1) x = layerMin b m a r (r + 1) →
        ∑' p : ℕ × ℕ, (limitWt m r (r + 1) x p - f p.1 p.2) ^ 2 ≤ ε := by
  by_contra! H
  choose b a r h1 h2 x x1 x2 x3 using H
  have h := limit_seq h1 h2
  have cost : Tendsto (fun n => layerMin (b n) m (a n) (r n) (r n + 1)) atTop (𝓝 (diskMin m)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N₀, HN⟩ := limit_all hm (by positivity : 0 < η / 2)
    obtain ⟨n₀, hn⟩ := eventually_atTop.1 (h.hN.eventually_ge_atTop N₀)
    refine ⟨n₀, fun n hn' => ?_⟩
    rw [Real.dist_eq]
    exact (HN _ _ _ (h1 n) (hn n hn')).trans_lt (by linarith)
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℕ × ℕ → ℝ, y = fun n => limitWt m (r n) (r n + 1) (x n) := ⟨_, rfl⟩
  have ys : ∀ n, HasSum (fun p => y n p ^ 2) (layerMin (b n) m (a n) (r n) (r n + 1)) := fun n => by
    rw [hy, ← x2 n]; exact limitWt_sq hm _ _ _
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (cost.eventually_le_const (by linarith : diskMin m < diskMin m + 1))
  have hs : StrictMono fun n => n + n₁ := fun _ _ h => Nat.add_lt_add_right h n₁
  obtain ⟨y', φ, hφ, hl⟩ := limit_subseq (g := fun n => y (n + n₁)) (fun n => (ys _).summable) (K := diskMin m + 1)
    fun n => by rw [(ys _).tsum_eq]; exact hn₁ _ (by omega)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → ℕ, ψ = fun n => φ n + n₁ := ⟨_, rfl⟩
  have ψm : StrictMono ψ := by rw [hψ]; exact hs.comp hφ
  have hl : ∀ p, Tendsto (fun n => y (ψ n) p) atTop (𝓝 (y' p)) := by rw [hψ]; exact hl
  have bd : ∀ n, ∑' p, y (ψ n) p ^ 2 ≤ diskMin m + 1 := fun n => by
    rw [(ys _).tsum_eq]; exact hn₁ _ (by rw [hψ]; exact Nat.le_add_left _ _)
  have h' := h.comp ψm
  have cost' := cost.comp ψm.tendsto_atTop
  have F : DiskFeasible m fun i l => y' (i, l) :=
    limit_weak hm h' (fun n => (ys (ψ n)).summable) bd hl fun s h0 hs1 => by
      have := limit_test_lim hm h' (L := fun n => r (ψ n) + 1) (fun n => Nat.le_add_left _ _)
        (x := fun n => x (ψ n)) (fun n => x1 _) h0 hs1
      rw [hy]; exact this
  have Y : Summable (fun p => y' p ^ 2) := (limit_bounded_limit (fun n => (ys (ψ n)).summable) bd hl).1
  have Yle : ∑' p, y' p ^ 2 ≤ diskMin m := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (cost'.eventually_le_const (by linarith : diskMin m < diskMin m + δ))
    exact (limit_bounded_limit (g := fun n => y (ψ (n + n₂))) (fun n => (ys _).summable)
      (fun n => by rw [(ys _).tsum_eq]; exact hn₂ _ (by omega))
      fun p => (hl p).comp (tendsto_add_atTop_nat n₂)).2
  have Yeq : ∑' p, y' p ^ 2 = diskMin m := le_antisymm Yle (Disk.diskMin_le F Y.hasSum)
  have yf : ∀ p : ℕ × ℕ, y' p = f p.1 p.2 := by
    have := (disk_minimiser' hm).unique ⟨F, Yeq ▸ Y.hasSum⟩ ⟨hf, hf'⟩
    exact fun p => congrFun (congrFun this p.1) p.2
  -- the norms converge, hence the arrays
  have D : ∀ n, HasSum (fun p : ℕ × ℕ => (y (ψ n) p - f p.1 p.2) * f p.1 p.2)
      (∑' p : ℕ × ℕ, (y (ψ n) p - f p.1 p.2) * f p.1 p.2) := fun n => by
    refine Summable.hasSum ?_
    simp only [sub_mul]
    exact (Disk.summable_mul_of_sq (ys _).summable hf'.summable).sub (Disk.summable_mul_of_sq hf'.summable hf'.summable)
  have Q : ∀ n, HasSum (fun p : ℕ × ℕ => (y (ψ n) p - f p.1 p.2) ^ 2)
      (layerMin (b (ψ n)) m (a (ψ n)) (r (ψ n)) (r (ψ n) + 1) - diskMin m -
        2 * ∑' p : ℕ × ℕ, (y (ψ n) p - f p.1 p.2) * f p.1 p.2) := fun n =>
    (((ys (ψ n)).sub hf').sub ((D n).mul_left 2)).congr_fun fun p => by ring
  have Qb : ∀ n, ∑' p : ℕ × ℕ, (y (ψ n) p - f p.1 p.2) ^ 2 ≤ 2 * (diskMin m + 1) + 2 * diskMin m := fun n => by
    have s := ((ys (ψ n)).mul_left 2).add (hf'.mul_left 2)
    have t := hasSum_le (fun p => by
      linarith [sq_nonneg (y (ψ n) p + f p.1 p.2)]) (Q n).summable.hasSum s
    have := bd n
    rw [(ys _).tsum_eq] at this
    linarith
  have P := limit_pair (x := fun n p => y (ψ n) p - f p.1 p.2) (fun n => (Q n).summable) Qb
    (fun p => by have := (hl p).sub_const (f p.1 p.2); rw [yf p, sub_self] at this; exact this) hf'.summable
  have lim := (cost'.sub_const (diskMin m)).sub (P.const_mul 2)
  rw [sub_self, mul_zero, sub_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_le_const hε).exists
  have := x3 (ψ n)
  have e := (Q n).tsum_eq
  rw [hy] at e hn
  rw [e] at this
  exact absurd hn (not_le.2 this)

/-- **Proposition 5.1**: `E_∞(r) → ℰ_m` as `N → ∞`, and the minimising arrays, weighted by `√ω_i` and
extended by zero, converge in `ℓ²` to the minimiser on the disk. -/
theorem all_layers_limit' {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℕ → ℝ} (hf : DiskFeasible m f)
    (hf' : HasSum (fun p : ℕ × ℕ => f p.1 p.2 ^ 2) (diskMin m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ b a r : ℕ, Admissible b a r → N₀ ≤ layerScale b m a r →
      |layerMin b m a r (r + 1) - diskMin m| ≤ ε ∧
      ∀ x : ℕ → ℕ → ℝ, LayerFeasible b m a r (r + 1) x → layerCost m r (r + 1) x = layerMin b m a r (r + 1) →
        ∑' p : ℕ × ℕ, ((if p.1 + 2 * p.2 ≤ r then √(omega m p.1) * x p.1 p.2 else 0) - f p.1 p.2) ^ 2 ≤
          ε := by
  obtain ⟨N₁, H1⟩ := limit_all hm hε
  obtain ⟨n₂, H2⟩ := limit_minimisers hm hf hf' hε
  refine ⟨max N₁ n₂, fun b a r h hN => ⟨H1 b a r h ((le_max_left _ _).trans hN), fun x hx hc => ?_⟩⟩
  refine le_trans (le_of_eq (tsum_congr fun p => ?_)) (H2 b a r h ((le_max_right _ _).trans hN) x hx hc)
  unfold limitWt
  by_cases hp : p.1 + 2 * p.2 ≤ r
  · rw [ite_eq_left hp, ite_eq_left ⟨hp, by omega⟩]
  · rw [ite_eq_right hp, ite_eq_right fun h => hp h.1]

end LowerDegrees

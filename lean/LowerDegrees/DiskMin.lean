/-
"The Cost of Lower Degrees in the Five-Spin Problem", Proposition 5.1, the disk problem: the minimiser exists and is
unique (`disk_minimiser'`), and `ℰ_m > 2m` (`two_mul_lt_diskMin'`).
-/
import LowerDegrees.DiskRef
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

namespace LowerDegrees

open Finset

namespace Disk

/-! ### The infimum -/

theorem diskMin_le {m : ℕ} {f : ℕ → ℕ → ℝ} {e : ℝ} (hf : DiskFeasible m f)
    (he : HasSum (fun p : ℕ × ℕ => f p.1 p.2 ^ 2) e) : diskMin m ≤ e :=
  csInf_le ⟨0, by rintro _ ⟨g, _, hg⟩; exact hg.nonneg fun _ => sq_nonneg _⟩ ⟨f, hf, he⟩

theorem le_diskMin {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (h : ∀ (f : ℕ → ℕ → ℝ) (e : ℝ), DiskFeasible m f →
    HasSum (fun p : ℕ × ℕ => f p.1 p.2 ^ 2) e → c ≤ e) : c ≤ diskMin m :=
  le_csInf ⟨_, refF m, refF_feasible hm, (refF_summable hm).hasSum⟩ (by rintro e ⟨f, hf, he⟩; exact h f e hf he)

/-! ### The equations as inner products -/

/-- The array of the equation of order `n`. -/
noncomputable def eqn (m n : ℕ) (p : ℕ × ℕ) : ℝ := if p.2 ≤ n then diskTheta m p.1 (n - p.2) else 0

theorem eqn_summable {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : Summable fun p => eqn m n p ^ 2 := by
  have h0 : ∀ i l, l ∉ range (n + 1) → eqn m n (i, l) ^ 2 = 0 := by
    intro i l hl
    have : ¬ l ≤ n := by simpa [Nat.lt_succ_iff] using hl
    simp [eqn, this]
  rw [summable_prod_of_nonneg fun _ => sq_nonneg _]
  refine ⟨fun i => summable_of_ne_finset_zero (h0 i), ?_⟩
  have : (fun i => ∑' l, eqn m n (i, l) ^ 2) = fun i => ∑ l ∈ range (n + 1), diskTheta m i (n - l) ^ 2 := by
    funext i
    rw [tsum_eq_sum (h0 i)]
    refine sum_congr rfl fun l hl => ?_
    have : l ≤ n := by simpa [Nat.lt_succ_iff] using hl
    simp [eqn, this]
  rw [this]
  exact summable_sum fun l _ => summable_theta hm (n - l)

theorem summable_mul_of_sq {ι : Type*} {f g : ι → ℝ} (hf : Summable fun i => f i ^ 2) (hg : Summable fun i => g i ^ 2) :
    Summable fun i => f i * g i := by
  refine Summable.of_norm_bounded (hf.add hg) fun i => ?_
  rw [Real.norm_eq_abs, abs_mul, ← sq_abs (f i), ← sq_abs (g i)]
  nlinarith [sq_nonneg (|f i| - |g i|), mul_nonneg (abs_nonneg (f i)) (abs_nonneg (g i))]

theorem eqn_hasSum {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℕ → ℝ} (hf : Summable fun p : ℕ × ℕ => f p.1 p.2 ^ 2) (n : ℕ) :
    HasSum (fun i => ∑ j ∈ range (n + 1), diskTheta m i j * f i (n - j)) (∑' p : ℕ × ℕ, eqn m n p * f p.1 p.2) := by
  refine (summable_mul_of_sq (eqn_summable hm n) hf).hasSum.prod_fiberwise fun i => ?_
  have h : HasSum (fun l => eqn m n (i, l) * f i l) (∑ l ∈ range (n + 1), eqn m n (i, l) * f i l) :=
    hasSum_sum_of_ne_finset_zero fun l hl => by
      have : ¬ l ≤ n := by simpa [Nat.lt_succ_iff] using hl
      simp [eqn, this]
  convert h using 1
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  simp only [eqn, this, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_sub_self this]

theorem feasible_iff {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℕ → ℝ} (hf : Summable fun p : ℕ × ℕ => f p.1 p.2 ^ 2) :
    DiskFeasible m f ↔ ∀ n, ∑' p : ℕ × ℕ, eqn m n p * f p.1 p.2 = if n = 0 then 1 else 0 :=
  ⟨fun h n => (eqn_hasSum hm hf n).unique (h n), fun h n => h n ▸ eqn_hasSum hm hf n⟩

/-! ### The Hilbert space -/

abbrev Hil := lp (fun _ : ℕ × ℕ => ℝ) 2

theorem memlp_iff (f : ℕ × ℕ → ℝ) : Memℓp f 2 ↔ Summable fun p => f p ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

theorem hil_summable (x : Hil) : Summable fun p => x p ^ 2 := (memlp_iff _).1 (lp.memℓp x)

theorem hil_norm (x : Hil) : HasSum (fun p => x p ^ 2) (‖x‖ ^ 2) := by
  have := lp.hasSum_inner (𝕜 := ℝ) x x
  simpa [pow_two, real_inner_self_eq_norm_mul_norm] using this

theorem hil_inner (x y : Hil) : inner ℝ x y = ∑' p, x p * y p := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun p => by simp [mul_comm]

/-- A square-summable array as an element of the Hilbert space. -/
noncomputable def toHil (f : ℕ × ℕ → ℝ) (h : Summable fun p => f p ^ 2) : Hil := ⟨f, (memlp_iff _).2 h⟩

theorem toHil_apply (f : ℕ × ℕ → ℝ) (h : Summable fun p => f p ^ 2) (p : ℕ × ℕ) : toHil f h p = f p := rfl

theorem norm_toHil {f : ℕ × ℕ → ℝ} {e : ℝ} (h : HasSum (fun p => f p ^ 2) e) : ‖toHil f h.summable‖ ^ 2 = e := by
  have h1 := hil_norm (toHil f h.summable)
  simp only [toHil_apply] at h1
  exact h1.unique h

theorem feasible_iff_inner {m : ℕ} (hm : 1 ≤ m) (x : Hil) :
    (∀ n, inner ℝ (toHil (eqn m n) (eqn_summable hm n)) x = if n = 0 then (1 : ℝ) else 0) ↔
      DiskFeasible m fun i l => x (i, l) := by
  rw [feasible_iff (f := fun i l => x (i, l)) hm (hil_summable x)]
  simp only [hil_inner, toHil_apply]

/-- Countably many linear equations in a Hilbert space: the solution of least norm. -/
theorem exists_least {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (E : ℕ → H)
    (c : ℕ → ℝ) (h0 : ∃ x, ∀ n, inner ℝ (E n) x = c n) :
    ∃ x, (∀ n, inner ℝ (E n) x = c n) ∧ ∀ y, (∀ n, inner ℝ (E n) y = c n) →
      ‖x‖ ≤ ‖y‖ ∧ (‖y‖ ^ 2 = ‖x‖ ^ 2 → x = y) := by
  let K : Set H := {x | ∀ n, inner ℝ (E n) x = c n}
  have hcl : IsClosed K := by
    have : K = ⋂ n, {x | inner ℝ (E n) x = c n} := by ext; simp [K]
    rw [this]
    exact isClosed_iInter fun n => isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hcv : Convex ℝ K := by
    intro x hx y hy a b _ _ hab n
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx n, hy n, ← add_mul, hab, one_mul]
  obtain ⟨x, hxK, hx⟩ := exists_norm_eq_iInf_of_complete_convex (K := K) h0 hcl.isComplete hcv 0
  have hmin : ∀ y ∈ K, ‖x‖ ≤ ‖y‖ := by
    intro y hy
    have h1 : ⨅ w : K, ‖(0 : H) - w‖ ≤ ‖(0 : H) - (⟨y, hy⟩ : K)‖ :=
      ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ _
    rw [← hx] at h1
    simpa using h1
  refine ⟨x, hxK, fun y hy => ⟨hmin y hy, fun h2 => ?_⟩⟩
  have h3 := hmin _ (hcv hxK hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have h4 := parallelogram_law_with_norm ℝ x y
  rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)] at h3
  have h5 : ‖x - y‖ = 0 := by
    have : ‖x‖ * ‖x‖ ≤ (1 / 2 * ‖x + y‖) * (1 / 2 * ‖x + y‖) := mul_self_le_mul_self (norm_nonneg _) h3
    nlinarith [norm_nonneg (x - y), mul_self_nonneg ‖x - y‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

end Disk

open Disk

/-- **Proposition 5.1**: the disk problem has a unique minimiser. -/
theorem disk_minimiser' {m : ℕ} (hm : 1 ≤ m) :
    ∃! f : ℕ → ℕ → ℝ, DiskFeasible m f ∧ HasSum (fun p : ℕ × ℕ => f p.1 p.2 ^ 2) (diskMin m) := by
  have mem := feasible_iff_inner hm
  obtain ⟨x, hxK, hx⟩ := exists_least (fun n => toHil (eqn m n) (eqn_summable hm n))
    (fun n => if n = 0 then (1 : ℝ) else 0)
    ⟨toHil (fun p => refF m p.1 p.2) (refF_summable hm), (mem _).2 (by
      simp only [toHil_apply]; exact refF_feasible hm)⟩
  have hf' : ∀ {f : ℕ → ℕ → ℝ} {e : ℝ}, DiskFeasible m f → (he : HasSum (fun p : ℕ × ℕ => f p.1 p.2 ^ 2) e) → _ :=
    fun {f e} hf he => hx (toHil (fun p => f p.1 p.2) he.summable) ((mem _).2 (by simp only [toHil_apply]; exact hf))
  have hval : diskMin m = ‖x‖ ^ 2 := by
    refine le_antisymm (diskMin_le ((mem x).1 hxK) (hil_norm x)) (le_diskMin hm fun f e hf he => ?_)
    rw [← norm_toHil (f := fun p => f p.1 p.2) he]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf' hf he).1 2
  refine ⟨fun i l => x (i, l), ⟨(mem x).1 hxK, by rw [hval]; exact hil_norm x⟩, ?_⟩
  rintro f ⟨hf, he⟩
  have h6 := (hf' hf he).2 (by rw [← hval]; exact norm_toHil (f := fun p => f p.1 p.2) he)
  funext i l
  rw [h6, toHil_apply]

/-- **Proposition 5.1**: `ℰ_m > 2m`. -/
theorem two_mul_lt_diskMin' {m : ℕ} (hm : 1 ≤ m) : 2 * (m : ℝ) < diskMin m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine lt_of_lt_of_le (b := 132 / 65 * (m : ℝ)) (by linarith) (le_diskMin hm fun f e hf he => ?_)
  have h0 := hf 0
  simp only [zero_add, range_one, sum_singleton, Nat.sub_zero, ↓reduceIte] at h0
  have h1 : Summable fun i => f i 0 ^ 2 := he.summable.comp_injective (i := fun i : ℕ => (i, 0)) fun a b h => by simpa using h
  have h2 : ∑' i, f i 0 ^ 2 ≤ e := by
    rw [← he.tsum_eq]
    exact tsum_comp_le_tsum_of_inj he.summable (fun _ => sq_nonneg _) (i := fun i : ℕ => (i, 0)) fun a b h => by simpa using h
  have h3 := tsum_theta_zero_le hm
  set s := 132 / 65 * (m : ℝ) with hs
  have h4 := ((((summable_theta_zero hm).hasSum.mul_left (s ^ 2)).add h1.hasSum).sub
    (h0.mul_left (2 * s))).nonneg fun i => by nlinarith [sq_nonneg (s * diskTheta m i 0 - f i 0)]
  have h5 : s ^ 2 * ∑' i, diskTheta m i 0 ^ 2 ≤ s := by
    calc _ ≤ s ^ 2 * (65 / 132 / m) := by gcongr
      _ = s := by rw [hs]; field_simp
  linarith

end LowerDegrees

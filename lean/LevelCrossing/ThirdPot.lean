/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the potential that is cut at `s = L/2 + 3/2`. On the left it is the potential for `ρ = 0`, on the right
its limit in the coordinate `s - L`. The cut changes the operator by a multiplication with a function below `(5/2) e^(-L/2)`. (The paper cuts at `L/2`.)
-/
import LevelCrossing.ThirdTop
import LevelCrossing.ThirdNear
import HalfStrip.TailBasic

namespace LevelCrossing.ThirdPot

open HalfStrip HalfStrip.Tail Set Filter Topology Copy MeasureTheory

/-- The potential of the strip at the length `L`. -/
noncomputable def potT (L : ℝ) : ℝ × ℝ → ℝ := potential ((0 : ℕ) : ℝ) ((3 : ℕ) / 2) ((-1 : ℤ) : ℝ) (Real.exp (-L / 2))

/-- The potential for `ρ = 0`. -/
noncomputable def potL : ℝ × ℝ → ℝ := potential ((0 : ℕ) : ℝ) ((3 : ℕ) / 2) ((-1 : ℤ) : ℝ) 0

/-- The limit of the potential at the other end. -/
noncomputable def potR (L : ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (p.1 - L) / 2 * Real.sin p.2 / 2 * (-1 + Real.exp (p.1 - L) / 2 * Real.cos p.2)

/-- The junction. -/
noncomputable def jun (L : ℝ) : ℝ := L / 2 + 3 / 2

open Classical in
/-- The cut potential. -/
noncomputable def cutV (L : ℝ) (p : ℝ × ℝ) : ℝ := if p.1 < jun L then potL p else potR L p

/-- The graph of the strip operator at the length `L`. -/
noncomputable def gr (L : ℝ) : Submodule ℝ (H × H) := stripGraph ((0 : ℕ) : ℝ) ((3 : ℕ) / 2) ((-1 : ℤ) : ℝ) (Real.exp (-L / 2)) (Even 3)

theorem potT_eq (L : ℝ) (p : ℝ × ℝ) : potT L p = Real.sinh p.1 * Real.sin p.2 / 2 * (-Real.exp (-L) + Real.exp (-L) ^ 2 * (Real.cosh p.1 * Real.cos p.2) +
    1 / (Real.cosh p.1 - Real.cos p.2) ^ 2 + 8 / (Real.cosh p.1 + Real.cos p.2) ^ 2) := by
  have h : Real.exp (-L / 2) ^ 2 = Real.exp (-L) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h' : Real.exp (-L / 2) ^ 4 = Real.exp (-L) ^ 2 := by rw [← h]; ring
  rw [potT, potential, h, h']; norm_num

theorem potL_eq (p : ℝ × ℝ) : potL p = Real.sinh p.1 * Real.sin p.2 / 2 * (1 / (Real.cosh p.1 - Real.cos p.2) ^ 2 + 8 / (Real.cosh p.1 + Real.cos p.2) ^ 2) := by
  rw [potL, potential]; norm_num

theorem half_exp {L : ℝ} (hL : 11.3525 ≤ L) : 25 * L ≤ Real.exp (L / 2) ∧ 280 ≤ Real.exp (L / 2) := by
  have h1 : (291 : ℝ) ≤ Real.exp 5.67625 := by
    have a1 : (1.9651 : ℝ) ≤ Real.exp 0.67625 := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.67625 by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
      linarith
    have a2 : (148.4 : ℝ) ≤ Real.exp 5 := by
      have h := Real.exp_one_gt_d9
      have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h.le 5)
      norm_num
    rw [show (5.67625 : ℝ) = 5 + 0.67625 by norm_num, Real.exp_add]
    nlinarith
  have h2 : Real.exp (L / 2) = Real.exp 5.67625 * Real.exp (L / 2 - 5.67625) := by rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.add_one_le_exp (L / 2 - 5.67625)
  rw [h2]
  constructor <;> nlinarith

theorem half_bound {L : ℝ} (hL : 11.3525 ≤ L) : L * Real.exp (-L / 2) ≤ 0.04 ∧ Real.exp (-L / 2) ≤ 1 / 280 := by
  obtain ⟨h1, h2⟩ := half_exp hL
  have h3 : Real.exp (-L / 2) = (Real.exp (L / 2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  rw [h3]
  constructor
  · rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]; linarith
  · rw [one_div]; exact inv_anti₀ (by norm_num) h2

theorem exp_three_half : (4.48 : ℝ) ≤ Real.exp (3 / 2) ∧ Real.exp (3 / 2) ≤ 4.49 := by
  have h : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : (20.08 : ℝ) ≤ Real.exp 1 ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.le 3)
  have h4 : Real.exp 1 ^ 3 ≤ 20.09 := le_trans (pow_le_pow_left₀ (Real.exp_pos _).le h2.le 3) (by norm_num)
  have h5 := Real.exp_pos (3 / 2)
  constructor <;> nlinarith

theorem left_bound {L : ℝ} {h x s t : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / 280) (hx : x = Real.exp s) (hs : 0 < s) (b1 : 0 ≤ Real.sin t)
    (hch : Real.cosh s = (x + 1 / x) / 2) (hsh : Real.sinh s = (x - 1 / x) / 2)
    (hρ : Real.exp (-L) = h * h) (h1 : x * h ≤ 4.49) : |potL (s, t) - potT L (s, t)| ≤ 5 / 2 * h := by
  have b2 := Real.sin_le_one t
  have b3 := Real.cos_le_one t
  have b4 := Real.neg_one_le_cos t
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_exp hs.le
  have hx0 : 0 < x := by linarith
  have hi0 : 0 < 1 / x := by positivity
  have hi1 : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx1
  have h2 : potL (s, t) - potT L (s, t) = Real.sinh s * h * (h * (Real.sin t / 2 * (1 - h * h * Real.cosh s * Real.cos t))) := by
    rw [potL_eq, potT_eq, hρ]; ring
  have hS : |Real.sinh s * h| ≤ 2.245 := by
    rw [abs_of_nonneg (mul_nonneg (Real.sinh_nonneg_iff.2 hs.le) hh0.le), hsh]; nlinarith
  have hC : |h * h * Real.cosh s * Real.cos t| ≤ 0.1 := by
    rw [abs_mul, abs_of_nonneg (by have := Real.cosh_pos s; positivity)]
    have h3 : h * h * Real.cosh s ≤ 0.1 := by
      rw [hch]
      have h4 : h * h * ((x + 1 / x) / 2) ≤ h * (x * h) := by nlinarith [mul_pos hh0 hh0]
      nlinarith
    have h5 : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    calc _ ≤ 0.1 * 1 := mul_le_mul h3 h5 (abs_nonneg _) (by norm_num)
      _ = 0.1 := by norm_num
  have hK : |h * (Real.sin t / 2 * (1 - h * h * Real.cosh s * Real.cos t))| ≤ h * 0.55 := by
    rw [abs_mul, abs_of_pos hh0, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sin t / 2)]
    refine mul_le_mul_of_nonneg_left ?_ hh0.le
    have h6 : |1 - h * h * Real.cosh s * Real.cos t| ≤ 1.1 := by rw [abs_le] at hC ⊢; constructor <;> linarith [hC.1, hC.2]
    calc _ ≤ 1 / 2 * 1.1 := mul_le_mul (by linarith) h6 (abs_nonneg _) (by norm_num)
      _ = 0.55 := by norm_num
  rw [h2, abs_mul]
  calc _ ≤ 2.245 * (h * 0.55) := mul_le_mul hS hK (abs_nonneg _) (by norm_num)
    _ ≤ _ := by linarith

theorem right_bound {L : ℝ} {h x s t : ℝ} (hh0 : 0 < h) (hh : h ≤ 1 / 280) (hx : x = Real.exp s) (hs : 0 < s) (b1 : 0 ≤ Real.sin t)
    (hch : Real.cosh s = (x + 1 / x) / 2) (hsh : Real.sinh s = (x - 1 / x) / 2)
    (hρ : Real.exp (-L) = h * h) (h1 : 4.48 ≤ x * h) : |potR L (s, t) - potT L (s, t)| ≤ 5 / 2 * h := by
  have b2 := Real.sin_le_one t
  have b3 := Real.cos_le_one t
  have b4 := Real.neg_one_le_cos t
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_exp hs.le
  have hx0 : 0 < x := by linarith
  have hi0 : 0 < 1 / x := by positivity
  have hi1 : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx1
  have hx2 : 1000 ≤ x := by
    by_contra h2
    have := not_le.1 h2
    nlinarith
  have hi2 : 1 / x ≤ h / 4.48 := by
    rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  have hu : Real.exp (s - L) = x * (h * h) := by rw [← hρ, hx, ← Real.exp_add]; congr 1
  have h2 : potR L (s, t) - potT L (s, t) = Real.sin t / 2 * (-(h * h) * (1 / x) / 2 + (h * h) ^ 2 * Real.cos t * (1 / x) ^ 2 / 4) - potL (s, t) := by
    rw [potT_eq, potL_eq, potR, hρ, hsh, hch]
    simp only
    rw [hu]
    ring
  have hA : |Real.sin t / 2 * (-(h * h) * (1 / x) / 2 + (h * h) ^ 2 * Real.cos t * (1 / x) ^ 2 / 4)| ≤ 0.01 * h := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sin t / 2)]
    have k1 : h * h * (1 / x) ≤ 0.01 * h := by nlinarith [mul_pos hh0 hi0]
    have k0 : 0 < h * h * (1 / x) := by positivity
    have k2 : |-(h * h) * (1 / x) / 2 + (h * h) ^ 2 * Real.cos t * (1 / x) ^ 2 / 4| ≤ 0.01 * h := by
      have k3 : (h * h) ^ 2 * Real.cos t * (1 / x) ^ 2 = (h * h * (1 / x)) ^ 2 * Real.cos t := by ring
      have k4 : -(h * h) * (1 / x) = -(h * h * (1 / x)) := by ring
      rw [k3, k4]
      generalize h * h * (1 / x) = y at *
      have k5 : y ^ 2 ≤ y := by nlinarith
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
    calc _ ≤ 1 * (0.01 * h) := mul_le_mul (by linarith) k2 (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hB : |potL (s, t)| ≤ 9.2 * (1 / x) := by
    rw [potL_eq]
    simp only
    have c1 : 0.499 * x ≤ Real.cosh s - Real.cos t := by rw [hch]; linarith
    have c2 : 0.499 * x ≤ Real.cosh s + Real.cos t := by rw [hch]; linarith
    have c0 : 0 < 0.499 * x := by positivity
    have c3 : 1 / (Real.cosh s - Real.cos t) ^ 2 ≤ 1 / (0.499 * x) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ c0.le c1 2)
    have c4 : 8 / (Real.cosh s + Real.cos t) ^ 2 ≤ 8 / (0.499 * x) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ c0.le c2 2)
    have c5 : 0 ≤ Real.sinh s := Real.sinh_nonneg_iff.2 hs.le
    have c6 : Real.sinh s * Real.sin t / 2 ≤ x / 4 := by
      have : Real.sinh s ≤ x / 2 := by rw [hsh]; linarith
      nlinarith
    rw [abs_of_nonneg (by positivity)]
    calc _ ≤ x / 4 * (1 / (0.499 * x) ^ 2 + 8 / (0.499 * x) ^ 2) := mul_le_mul c6 (add_le_add c3 c4) (by positivity) (by positivity)
      _ = 9 / (4 * 0.499 ^ 2) * (1 / x) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) hi0.le
  rw [h2]
  refine (abs_sub _ _).trans ((add_le_add hA hB).trans ?_)
  have : 9.2 * (1 / x) ≤ 9.2 * (h / 4.48) := by linarith
  refine (add_le_add_right this _).trans ?_
  have : 9.2 * (h / 4.48) ≤ 2.1 * h := by
    rw [show 9.2 * (h / 4.48) = 9.2 / 4.48 * h by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) hh0.le
  linarith

/-- The size of the change. -/
theorem cut_bound {L : ℝ} (hL : 11.3525 ≤ L) {p : ℝ × ℝ} (hp : p ∈ strip) : |cutV L p - potT L p| ≤ 5 / 2 * Real.exp (-L / 2) := by
  obtain ⟨s, t⟩ := p
  obtain ⟨hs, ht⟩ := hp
  simp only [mem_Ioi] at hs ht
  have b1 : 0 ≤ Real.sin t := (Real.sin_pos_of_mem_Ioo ht).le
  have b2 := Real.sin_le_one t
  have b3 := Real.cos_le_one t
  have b4 := Real.neg_one_le_cos t
  obtain ⟨-, hh⟩ := half_bound hL
  obtain ⟨e1, e2⟩ := exp_three_half
  set h := Real.exp (-L / 2) with hhd
  have hh0 : 0 < h := Real.exp_pos _
  have hρ : Real.exp (-L) = h * h := by rw [hhd, ← Real.exp_add]; congr 1; ring
  set x := Real.exp s with hx
  have hx1 : 1 ≤ x := Real.one_le_exp hs.le
  have hx0 : 0 < x := by linarith
  have hinv : Real.exp (-s) = 1 / x := by rw [Real.exp_neg, one_div]
  have hch : Real.cosh s = (x + 1 / x) / 2 := by rw [Real.cosh_eq, hinv]
  have hsh : Real.sinh s = (x - 1 / x) / 2 := by rw [Real.sinh_eq, hinv]
  have hi0 : 0 < 1 / x := by positivity
  have hi1 : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx1
  have hj : Real.exp (jun L) * h = Real.exp (3 / 2) := by rw [hhd, jun, ← Real.exp_add]; congr 1; ring
  rw [cutV]
  simp only
  split_ifs with hc
  · refine left_bound hh0 hh hx hs b1 hch hsh hρ ?_
    refine le_trans ?_ e2
    rw [← hj]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hc.le) hh0.le
  · refine right_bound hh0 hh hx hs b1 hch hsh hρ (e1.trans ?_)
    rw [← hj]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (not_lt.1 hc)) hh0.le

/-- A singular pair of the cut operator. -/
structure CutPair (L σ : ℝ) (F G : H) : Prop where
  ne : F ≠ 0
  mem : ∃ y : H, (F, y) ∈ gr L ∧ y =ᵐ[volume.restrict strip] fun p => σ * G p - (cutV L p - potT L p) * F p
  adj : ∀ q ∈ gr L, ∫ p in strip, (q.2 p + (cutV L p - potT L p) * q.1 p) * G p = σ * ∫ p in strip, q.1 p * F p

theorem measurable_cut (L : ℝ) : Measurable fun p => cutV L p - potT L p := by
  unfold cutV potL potT potR potential
  refine Measurable.sub (Measurable.ite (measurableSet_lt measurable_fst measurable_const) ?_ ?_) ?_ <;> fun_prop

/-- A level `5.45 / L` of the strip gives a singular value of the cut operator close to it. -/
theorem exists_cut {L : ℝ} (hL : 11.3525 ≤ L) (h : lev 2 L = 5.45 / L) : ∃ σ, 5.33 ≤ σ * L ∧ σ * L ≤ 5.57 ∧ ∃ F G, CutPair L σ F G := by
  have hL0 : 0 < L := by linarith
  have hc := Real.exp_pos (-L / 2)
  obtain ⟨hb, -⟩ := half_bound hL
  obtain ⟨M, hM, hMn⟩ := exists_mul (C := 5 / 2 * Real.exp (-L / 2)) (by positivity) (measurable_cut L).aestronglyMeasurable
    ((ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).2 (.of_forall fun p hp => cut_bound hL hp))
  have hcomp := stripGraph_compactDomain (m := 0) (dn := 3) (lam := -1) (by norm_num) hc
  obtain ⟨-, -, -, f, g, hf, hg, m1, m2, -⟩ := sigma_isSingularList (m := 0) (dn := 3) (lam := -1) (by norm_num) hc
  have hsym : ∀ x y : H, inner ℝ (M x) y = inner ℝ x (M y) := fun x y => by
    rw [HalfStrip.Tail.inner_eq, HalfStrip.Tail.inner_eq]
    refine integral_congr_ae ?_
    filter_upwards [hM x, hM y] with p h1 h2
    rw [h1, h2]; ring
  have hs : 5.45 / L = sigma (0 : ℕ) ((3 : ℕ) / 2) (-1 : ℤ) (Even 3) (Real.exp (-L / 2)) 2 := by rw [← h, ThirdTop.lev_std]
  obtain ⟨σ, h1, F, G, h2, h3, h4⟩ := ThirdNear.near (G := gr L) (stripGraph_isClosed _ _ _ _ _) (fun _ hg => stripGraph_closable _ _ _ _ _ hg) hcomp
    (stripGraph_infinite hcomp) hsym hMn (show 5 / 2 * Real.exp (-L / 2) < 3 * Real.exp (-L / 2) by linarith) (s := 5.45 / L)
    (by rw [le_div_iff₀ hL0]; linarith) (hf.ne_zero 2) (by have := m1 2; rwa [← hs] at this) (fun p hp => by have := m2 2 p hp; rwa [← hs] at this)
  have h5 : |σ * L - 5.45| ≤ 0.12 := by
    have : σ * L - 5.45 = (σ - 5.45 / L) * L := by field_simp
    rw [this, abs_mul, abs_of_pos hL0]
    nlinarith
  obtain ⟨h6, h7⟩ := abs_le.1 h5
  refine ⟨σ, by linarith, by linarith, F, G, h2, ⟨_, h3, ?_⟩, fun q hq => ?_⟩
  · filter_upwards [Lp.coeFn_sub (σ • G) (M F), Lp.coeFn_smul σ G, hM F] with p a1 a2 a3
    rw [a1, Pi.sub_apply, a2, a3, Pi.smul_apply, smul_eq_mul]
  · have h8 := h4 q hq
    rw [HalfStrip.Tail.inner_eq, HalfStrip.Tail.inner_eq] at h8
    rw [← h8]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add q.2 (M q.1), hM q.1] with p a1 a2
    rw [a1, Pi.add_apply, a2]

end LevelCrossing.ThirdPot

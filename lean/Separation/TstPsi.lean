/-
The forward half of "Completeness of Separation": every test function on the strip comes from a test function of `X = cosh s`, `Y = cos t`.
-/
import Separation.Tst

namespace Separation.Tst

open MeasureTheory Set Filter Topology HalfStrip Separation.Cons PhaseRule PhaseRule.LinearTest

/-- The change of the coordinates. -/
noncomputable def cc (z : ℝ × ℝ) : ℝ × ℝ := (Real.arcosh z.1, Real.arccos z.2)
/-- The region of `X`, `Y`. -/
def Uu : Set (ℝ × ℝ) := Ioi 1 ×ˢ Ioo (-1) 1

lemma isOpen_Uu : IsOpen Uu := isOpen_Ioi.prod isOpen_Ioo
lemma isOpen_strip : IsOpen strip := isOpen_Ioi.prod isOpen_Ioo

lemma cc_smooth {z : ℝ × ℝ} (hz : z ∈ Uu) : ContDiffAt ℝ (⊤ : ℕ∞) cc z :=
  ((Real.contDiffAt_arcosh hz.1).comp z contDiffAt_fst).prodMk ((Real.contDiffAt_arccos hz.2.1.ne' hz.2.2.ne).comp z contDiffAt_snd)

lemma cos_mem {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) : Real.cos t ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · rw [← Real.cos_pi]; exact Real.cos_lt_cos_of_nonneg_of_le_pi ht.1.le le_rfl ht.2
  · rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ht.2.le ht.1

lemma fwd_mem {x : ℝ × ℝ} (hx : x ∈ strip) : (Real.cosh x.1, Real.cos x.2) ∈ Uu := ⟨Real.one_lt_cosh.2 (ne_of_gt hx.1), cos_mem hx.2⟩
lemma cc_fwd {x : ℝ × ℝ} (hx : x ∈ strip) : cc (Real.cosh x.1, Real.cos x.2) = x := by
  unfold cc; rw [Real.arcosh_cosh (le_of_lt hx.1), Real.arccos_cos hx.2.1.le hx.2.2.le]
lemma fwd_cc {z : ℝ × ℝ} (hz : z ∈ Uu) : (Real.cosh (cc z).1, Real.cos (cc z).2) = z := by
  unfold cc; rw [Real.cosh_arcosh (le_of_lt hz.1), Real.cos_arccos hz.2.1.le hz.2.2.le]

lemma dd (a : ℝ) (g : ℝ → ℝ) (s : ℝ) : deriv (deriv fun x => a * g x) s = a * deriv (deriv g) s := by
  rw [show (deriv fun x => a * g x) = fun x => a * deriv g x from funext fun x => deriv_const_mul_field _]
  exact deriv_const_mul_field _

/-- **Test functions in the coordinates of the grid.** -/
theorem exists_psi {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ strip) {m n lam c : ℝ} (hc0 : c ≠ 0) :
    ∃ (ψ p1 p11 p2 p22 : ℝ × ℝ → ℝ) (δ X : ℝ), Jet ψ p1 p11 p2 p22 ∧ Core ψ δ X ∧
      ∀ x ∈ strip, φ x = √(Real.sinh x.1 * Real.sin x.2) * ψ (Real.cosh x.1, Real.cos x.2) ∧
        aOp m n lam c φ x = √(Real.sinh x.1 * Real.sin x.2) * dLim m n lam c ψ p1 p11 p2 p22 (Real.cosh x.1, Real.cos x.2) := by
  classical
  set T : Set (ℝ × ℝ) := (fun x : ℝ × ℝ => (Real.cosh x.1, Real.cos x.2)) '' tsupport φ with hT
  have Tc : IsCompact T := hc.isCompact.image (by fun_prop)
  have TU : T ⊆ Uu := image_subset_iff.2 fun x hx => fwd_mem (hs hx)
  set ψ : ℝ × ℝ → ℝ := fun z => if z ∈ Uu then φ (cc z) * (√(√(z.1 ^ 2 - 1) * √(1 - z.2 ^ 2)))⁻¹ else 0 with hψ
  have pos : ∀ z ∈ Uu, 0 < z.1 ^ 2 - 1 ∧ 0 < 1 - z.2 ^ 2 := fun z hz => by
    have h1 : 1 < z.1 := hz.1
    exact ⟨by nlinarith, by nlinarith [hz.2.1, hz.2.2]⟩
  have zero : ∀ z, z ∉ T → ψ z = 0 := fun z hz => by
    by_cases hU : z ∈ Uu
    · simp only [hψ]
      rw [ite_eq_left hU, image_eq_zero_of_notMem_tsupport fun h => hz ⟨cc z, h, fwd_cc hU⟩, zero_mul]
    · simp only [hψ]; rw [ite_eq_right hU]
  have smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ T
    · have hU := TU hz
      obtain ⟨q1, q2⟩ := pos z hU
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => √(z.1 ^ 2 - 1) * √(1 - z.2 ^ 2)) z :=
        ((by fun_prop : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => z.1 ^ 2 - 1) z).sqrt q1.ne').mul ((by fun_prop : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => 1 - z.2 ^ 2) z).sqrt q2.ne')
      have h2 : 0 < √(z.1 ^ 2 - 1) * √(1 - z.2 ^ 2) := mul_pos (Real.sqrt_pos.2 q1) (Real.sqrt_pos.2 q2)
      refine ((hφ.contDiffAt.comp z (cc_smooth hU)).mul ((h1.sqrt h2.ne').inv (Real.sqrt_pos.2 h2).ne')).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Uu.mem_nhds hU] with y hy
      simp only [hψ]; rw [ite_eq_left hy]; rfl
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Tc.isClosed.isOpen_compl.mem_nhds hz] with y hy using zero y hy
  have hj : Jet ψ (d1 ψ) (d1 (d1 ψ)) (d2 ψ) (d2 (d2 ψ)) :=
    ⟨smooth.continuous, (d1_smooth smooth).continuous, (d1_smooth (d1_smooth smooth)).continuous, (d2_smooth smooth).continuous, (d2_smooth (d2_smooth smooth)).continuous,
      has_d1 smooth, has_d1 (d1_smooth smooth), has_d2 smooth, has_d2 (d2_smooth smooth)⟩
  -- the size of the support
  obtain ⟨δ, X, hδ, hX⟩ : ∃ δ X : ℝ, 0 < δ ∧ ∀ z ∈ T, 1 + δ ≤ z.1 ∧ z.1 ≤ X ∧ |z.2| ≤ 1 - δ := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact ⟨1, 0, one_pos, fun z hz => by rw [h] at hz; exact absurd hz (notMem_empty _)⟩
    obtain ⟨z₁, k1, h1⟩ := Tc.exists_isMinOn h continuous_fst.continuousOn
    obtain ⟨z₂, k2, h2⟩ := Tc.exists_isMaxOn h continuous_fst.continuousOn
    obtain ⟨z₃, k3, h3⟩ := Tc.exists_isMaxOn h (continuous_snd.abs).continuousOn
    have a1 : 1 < z₁.1 := (TU k1).1
    have a3 : |z₃.2| < 1 := abs_lt.2 (TU k3).2
    refine ⟨min (z₁.1 - 1) (1 - |z₃.2|), z₂.1, lt_min (by linarith) (by linarith), fun z hz => ⟨?_, h2 hz, ?_⟩⟩
    · have : z₁.1 ≤ z.1 := h1 hz
      linarith [min_le_left (z₁.1 - 1) (1 - |z₃.2|)]
    · have : |z.2| ≤ |z₃.2| := h3 hz
      linarith [min_le_right (z₁.1 - 1) (1 - |z₃.2|)]
  have eq1 : ∀ x ∈ strip, φ x = √(Real.sinh x.1 * Real.sin x.2) * ψ (Real.cosh x.1, Real.cos x.2) := fun x hx => by
    have p1 : 0 < Real.sinh x.1 := Real.sinh_pos_iff.2 hx.1
    have p2 : 0 < Real.sin x.2 := Real.sin_pos_of_mem_Ioo hx.2
    have e1 : √(Real.cosh x.1 ^ 2 - 1) = Real.sinh x.1 := by rw [← Real.sinh_sq, Real.sqrt_sq p1.le]
    have e2 : √(1 - Real.cos x.2 ^ 2) = Real.sin x.2 := by rw [← Real.sin_sq, Real.sqrt_sq p2.le]
    simp only [hψ]
    rw [ite_eq_left (fwd_mem hx), cc_fwd hx, e1, e2]
    field_simp [(Real.sqrt_pos.2 (mul_pos p1 p2)).ne']
  refine ⟨ψ, _, _, _, _, δ, X, hj, ⟨hδ, fun z hz => hX z (by by_contra h; exact hz (zero z h))⟩, fun x hx => ⟨eq1 x hx, ?_⟩⟩
  obtain ⟨s, t⟩ := x
  have hs0 : 0 < s := hx.1
  have ht0 : t ∈ Ioo 0 Real.pi := hx.2
  have pS : 0 < Real.sinh s := Real.sinh_pos_iff.2 hs0
  have pT : 0 < Real.sin t := Real.sin_pos_of_mem_Ioo ht0
  have hs2 := Real.sinh_sq s
  have ht2 := Real.sin_sq t
  -- the second derivatives
  have f1 : d1 (d1 φ) (s, t) = deriv (deriv fun x => φ (x, t)) s := by
    rw [show (deriv fun x => φ (x, t)) = fun x => d1 φ (x, t) from funext fun x => (has_d1 hφ x t).deriv]
    exact (has_d1 (d1_smooth hφ) s t).deriv.symm
  have f2 : d2 (d2 φ) (s, t) = deriv (deriv fun y => φ (s, y)) t := by
    rw [show (deriv fun y => φ (s, y)) = fun y => d2 φ (s, y) from funext fun y => (has_d2 hφ s y).deriv]
    exact (has_d2 (d2_smooth hφ) s t).deriv.symm
  have g1 : (fun x => φ (x, t)) =ᶠ[𝓝 s] fun x => √(Real.sin t) * (√(Real.sinh x) * ψ (Real.cosh x, Real.cos t)) := by
    filter_upwards [lt_mem_nhds hs0] with x hx0
    rw [eq1 (x, t) ⟨hx0, ht0⟩]; dsimp only
    rw [Real.sqrt_mul (Real.sinh_pos_iff.2 hx0).le]; ring
  have g2 : (fun y => φ (s, y)) =ᶠ[𝓝 t] fun y => √(Real.sinh s) * (√(Real.sin y) * ψ (Real.cosh s, Real.cos y)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht0] with y hy
    rw [eq1 (s, y) ⟨hs0, hy⟩]; dsimp only
    rw [Real.sqrt_mul pS.le]; ring
  obtain ⟨e, he, -, h1⟩ := chain (a := Real.sinh) (a' := Real.cosh) (b := Real.cosh) (b' := Real.sinh) (b'' := Real.cosh) (s := s) (ψ := fun X => ψ (X, Real.cos t))
    (by filter_upwards [lt_mem_nhds hs0] with x hx0 using ⟨Real.sinh_pos_iff.2 hx0, Real.hasDerivAt_sinh x, Real.hasDerivAt_cosh x⟩) (Or.inl (Real.hasDerivAt_cosh s))
    (Real.hasDerivAt_sinh s) (fun x => has_d1 smooth x _) fun x => has_d1 (d1_smooth smooth) x _
  obtain ⟨e', he', -, h2⟩ := chain (a := Real.sin) (a' := Real.cos) (b := Real.cos) (b' := fun y => -Real.sin y) (b'' := fun y => -Real.cos y) (s := t) (ψ := fun Y => ψ (Real.cosh s, Y))
    (by filter_upwards [isOpen_Ioo.mem_nhds ht0] with x hx0 using ⟨Real.sin_pos_of_mem_Ioo hx0, Real.hasDerivAt_sin x, Real.hasDerivAt_cos x⟩) (Or.inr (Real.hasDerivAt_cos t))
    (Real.hasDerivAt_sin t).fun_neg (fun x => has_d2 smooth _ x) fun x => has_d2 (d2_smooth smooth) _ x
  rw [he.unique (Real.hasDerivAt_cosh s)] at h1
  rw [he'.unique (Real.hasDerivAt_cos t)] at h2
  have k1 : d1 (d1 φ) (s, t) = √(Real.sin t) * deriv (deriv fun x => √(Real.sinh x) * ψ (Real.cosh x, Real.cos t)) s := by
    rw [f1, g1.deriv.deriv_eq, dd]
  have k2 : d2 (d2 φ) (s, t) = √(Real.sinh s) * deriv (deriv fun x => √(Real.sin x) * ψ (Real.cosh s, Real.cos x)) t := by
    rw [f2, g2.deriv.deriv_eq, dd]
  have m1 := (fwd_mem hx).1
  have m2 := (fwd_mem hx).2
  have n1 : Real.cosh s - Real.cos t ≠ 0 := by have a : 1 < Real.cosh s := m1; have := m2.2; dsimp only at this; linarith
  have n2 : Real.cosh s + Real.cos t ≠ 0 := by have a : 1 < Real.cosh s := m1; have := m2.1; dsimp only at this; linarith
  have n3 : Real.cosh s ^ 2 - 1 ≠ 0 := by rw [← hs2]; positivity
  have n4 : 1 - Real.cos t ^ 2 ≠ 0 := by rw [← ht2]; positivity
  have hp := pot_eq (m := m) (n := n) (lam := lam) hc0 n1 n2 n3 n4
  have hr := rc_eq (m := m) (n := n) (lam := lam) (c := c) (p := (s, t)) n1 n2
  dsimp only at hr
  rw [← hr, ← hs2, ← ht2] at hp
  unfold aOp dLim
  rw [k1, k2, h1, h2, eq1 _ hx]
  dsimp only
  rw [Real.sqrt_mul pS.le, ← hs2, ← ht2, show pot m n lam c (Real.cosh s) (Real.cos t) = c0 m n lam c - rc m n lam c (s, t) + 1 - Real.cosh s ^ 2 / (4 * Real.sinh s ^ 2) +
    Real.cos t ^ 2 / (4 * Real.sin t ^ 2) by linear_combination hp]
  field_simp
  ring

end Separation.Tst

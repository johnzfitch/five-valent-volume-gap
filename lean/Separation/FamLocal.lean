/-
The analytic family, abstract part 3: local analytic branches of the singular values, and the bound of the derivative.
-/
import Separation.FamTransfer
import Separation.PencilMain
import Separation.PencilDeriv
import Separation.Global

namespace Separation.Fam

open ContinuousLinearMap Module Pencil HalfStrip Separation.Copy Filter Topology Set

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- An analytic family of displacements at the parameter `t₀`. -/
structure Disp (Γ : ℝ → Submodule ℝ (H × H)) (t₀ : ℝ) (X Y : G →L[ℝ] H) (a b w : ℝ → H →L[ℝ] H) : Prop where
  ana : AnalyticAt ℝ a 0
  anb : AnalyticAt ℝ b 0
  anw : AnalyticAt ℝ w 0
  a0 : a 0 = ContinuousLinearMap.id ℝ H
  b0 : b 0 = ContinuousLinearMap.id ℝ H
  w0 : w 0 = 0
  symm : ∀ᶠ η in 𝓝 0, ∀ x y, inner ℝ (a η x) y = inner ℝ x (a η y)
  cpt : IsCompactOperator X
  mov : ∀ᶠ η in 𝓝 0, ∃ U, Moved (Γ t₀) (Γ (t₀ + η)) X Y U (a η) (b η) (w η)

variable {Γ : ℝ → Submodule ℝ (H × H)} {t₀ : ℝ} {X Y : G →L[ℝ] H} {a b w : ℝ → H →L[ℝ] H}

lemma an_comp {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K] {S : ℝ → F →L[ℝ] K} {T : ℝ → E →L[ℝ] F} {t : ℝ}
    (hS : AnalyticAt ℝ S t) (hT : AnalyticAt ℝ T t) : AnalyticAt ℝ (fun η => S η ∘L T η) t :=
  AnalyticAt.comp₂ (h := fun p : (F →L[ℝ] K) × (E →L[ℝ] F) => p.1 ∘L p.2) ((compL ℝ E F K).analyticAt_bilinear _) hS hT

lemma an_bb {Z : ℝ → G →L[ℝ] H} (hZ : AnalyticAt ℝ Z 0) (ha : AnalyticAt ℝ a 0) : AnalyticAt ℝ (fun η => bb (Z η) (a η)) 0 := by
  have h1 : AnalyticAt ℝ (fun η => adjoint (Z η)) 0 :=
    ((adjoint (𝕜 := ℝ) (E := G) (F := H)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).analyticAt _ |>.comp hZ
  exact an_comp h1 (an_comp ha hZ)

lemma an_yy (hb : AnalyticAt ℝ b 0) (hw : AnalyticAt ℝ w 0) : AnalyticAt ℝ (fun η => yy X Y (b η) (w η)) 0 :=
  (an_comp hb analyticAt_const).add (an_comp hw analyticAt_const)

namespace Disp

variable (h : Disp Γ t₀ X Y a b w)
include h

lemma anA : AnalyticAt ℝ (fun η => aa X Y (a η) (b η) (w η)) 0 := (an_bb analyticAt_const h.ana).add (an_bb (an_yy h.anb h.anw) h.ana)

lemma anB : AnalyticAt ℝ (fun η => bb X (a η)) 0 := an_bb analyticAt_const h.ana

lemma y0 : yy X Y (b 0) (w 0) = Y := by
  ext1 g; rw [yy_apply, h.b0, h.w0]; simp

lemma inn (g k : G) : inner ℝ g k = inner ℝ (X g) (X k) + inner ℝ (Y g) (Y k) := by
  obtain ⟨U, hU⟩ := h.mov.self_of_nhds; exact hU.inn g k

lemma A0 : aa X Y (a 0) (b 0) (w 0) = ContinuousLinearMap.id ℝ G := by
  ext1 g
  refine ext_inner_right ℝ fun k => ?_
  rw [aa_inner, h.y0, h.a0]
  exact (h.inn g k).symm

lemma iso {θ : ℝ} (hθ : θ ≠ 0) : Isolated (aa X Y (a 0) (b 0) (w 0)) (bb X (a 0)) θ := by
  rw [h.A0]
  refine isolated ?_ (fun x y => ?_) hθ
  · exact h.cpt.clm_comp (adjoint X ∘L a 0)
  · rw [bb_inner, h.a0, real_inner_comm _ x, bb_inner, real_inner_comm]; rfl

lemma symA : ∀ᶠ η in 𝓝 0, ∀ x y, inner ℝ (aa X Y (a η) (b η) (w η) x) y = inner ℝ x (aa X Y (a η) (b η) (w η) y) := by
  filter_upwards [h.symm] with η hη x y
  rw [aa_inner, real_inner_comm _ x, aa_inner, hη, hη, real_inner_comm (X x), real_inner_comm (yy X Y (b η) (w η) x)]

lemma symB : ∀ᶠ η in 𝓝 0, ∀ x y, inner ℝ (bb X (a η) x) y = inner ℝ x (bb X (a η) y) := by
  filter_upwards [h.symm] with η hη x y
  rw [bb_inner, real_inner_comm _ x, bb_inner, hη, real_inner_comm (X x)]

lemma fin : ∀ᶠ η in 𝓝 0, ∀ σ, 0 < σ → finrank ℝ (singularSpace (Γ (t₀ + η)) σ) = finrank ℝ (ker (aa X Y (a η) (b η) (w η)) (bb X (a η)) (1 / (1 + σ ^ 2))) := by
  filter_upwards [h.mov] with η ⟨U, hU⟩ σ hσ using hU.finrank_eq hσ

/-- The norm of the first component on the kernel. -/
lemma normX {x : G} {θ : ℝ} (hx : x ∈ ker (aa X Y (a 0) (b 0) (w 0)) (bb X (a 0)) θ) : ‖X x‖ ^ 2 = θ * ‖x‖ ^ 2 := by
  have h1 : inner ℝ (bb X (a 0) x) x = inner ℝ (θ • aa X Y (a 0) (b 0) (w 0) x) x := by rw [mem_ker.1 hx]
  rw [bb_inner, h.A0, h.a0, inner_smul_left] at h1
  simpa only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, conj_trivial] using h1

lemma normXY (x : G) : ‖X x‖ ≤ ‖x‖ ∧ ‖Y x‖ ≤ ‖x‖ := by
  have h1 := h.inn x x
  simp only [real_inner_self_eq_norm_sq] at h1
  constructor <;> refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2 <;> nlinarith [sq_nonneg ‖X x‖, sq_nonneg ‖Y x‖]

/-- The derivative of a value of the pencil. -/
lemma bound {e : ℝ → ℝ} {e' θ₀ a₁ b₁ w₁ : ℝ} (h0 : 0 < θ₀) (he : HasDerivAt e e' 0) (e0 : e 0 = θ₀) (ha : ‖deriv a 0‖ ≤ a₁) (hb : ‖deriv b 0‖ ≤ b₁) (hw : ‖deriv w 0‖ ≤ w₁)
    (hn : ∀ᶠ η in 𝓝 0, finrank ℝ (ker (aa X Y (a η) (b η) (w η)) (bb X (a η)) (e η)) ≠ 0) : |e'| ≤ (3 * a₁ + 2 * b₁ + 2 * w₁) * θ₀ := by
  obtain ⟨x, hx, x0, h1⟩ := deriv_branch h.anA h.anB (h.iso h0.ne') he e0 hn
  have nx : 0 < ‖x‖ := norm_pos_iff.2 x0
  have da := h.ana.differentiableAt.hasDerivAt
  have db := h.anb.differentiableAt.hasDerivAt
  have dw := h.anw.differentiableAt.hasDerivAt
  -- the derivatives of the two forms at `x`
  have fB : HasDerivAt (fun η => inner ℝ (bb X (a η) x) x) (inner ℝ (deriv (fun η => bb X (a η)) 0 x) x) 0 :=
    ((h.anB.differentiableAt.hasDerivAt.clm_apply (hasDerivAt_const 0 x)).inner ℝ (hasDerivAt_const 0 x)).congr_deriv (by simp)
  have fA : HasDerivAt (fun η => inner ℝ (aa X Y (a η) (b η) (w η) x) x) (inner ℝ (deriv (fun η => aa X Y (a η) (b η) (w η)) 0 x) x) 0 :=
    ((h.anA.differentiableAt.hasDerivAt.clm_apply (hasDerivAt_const 0 x)).inner ℝ (hasDerivAt_const 0 x)).congr_deriv (by simp)
  have gB : HasDerivAt (fun η => inner ℝ (bb X (a η) x) x) (inner ℝ (deriv a 0 (X x)) (X x)) 0 := by
    simp only [bb_inner]
    exact ((da.clm_apply (hasDerivAt_const 0 (X x))).inner ℝ (hasDerivAt_const 0 (X x))).congr_deriv (by simp)
  have dy : HasDerivAt (fun η => yy X Y (b η) (w η) x) (deriv b 0 (Y x) + deriv w 0 (X x)) 0 := by
    simp only [yy_apply]
    exact ((db.clm_apply (hasDerivAt_const 0 (Y x))).add (dw.clm_apply (hasDerivAt_const 0 (X x)))).congr_deriv (by simp)
  have gA : HasDerivAt (fun η => inner ℝ (aa X Y (a η) (b η) (w η) x) x)
      (inner ℝ (deriv a 0 (X x)) (X x) + (inner ℝ (Y x) (deriv b 0 (Y x) + deriv w 0 (X x)) + inner ℝ (deriv a 0 (Y x) + (deriv b 0 (Y x) + deriv w 0 (X x))) (Y x))) 0 := by
    simp only [aa_inner]
    refine (((da.clm_apply (hasDerivAt_const 0 (X x))).inner ℝ (hasDerivAt_const 0 (X x))).add ((da.clm_apply dy).inner ℝ dy)).congr_deriv ?_
    have e1 : yy X Y (b 0) (w 0) x = Y x := by rw [h.y0]
    rw [e1, h.a0]; simp
  rw [h.A0, fB.unique gB, fA.unique gA] at h1
  have n1 := (h.normXY x).1
  have n2 := (h.normXY x).2
  have nX := h.normX hx
  have ap : ∀ (T : H →L[ℝ] H) (C : ℝ) (u v : H), ‖T‖ ≤ C → |inner ℝ (T u) v| ≤ C * (‖u‖ * ‖v‖) := fun T C u v hT =>
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (T.le_of_opNorm_le hT u) (norm_nonneg v)).trans_eq (mul_assoc _ _ _))
  have pa := (norm_nonneg _).trans ha
  have pb := (norm_nonneg _).trans hb
  have pw := (norm_nonneg _).trans hw
  have q1 : |inner ℝ (deriv a 0 (X x)) (X x)| ≤ a₁ * (θ₀ * ‖x‖ ^ 2) := (ap _ _ _ _ ha).trans_eq (by rw [← nX, pow_two])
  have q1' : |inner ℝ (deriv a 0 (X x)) (X x)| ≤ a₁ * ‖x‖ ^ 2 := (ap _ _ _ _ ha).trans (by gcongr; nlinarith [norm_nonneg (X x)])
  have q2 : |inner ℝ (deriv a 0 (Y x)) (Y x)| ≤ a₁ * ‖x‖ ^ 2 := (ap _ _ _ _ ha).trans (by gcongr; nlinarith [norm_nonneg (Y x)])
  have q3 : |inner ℝ (deriv b 0 (Y x)) (Y x)| ≤ b₁ * ‖x‖ ^ 2 := (ap _ _ _ _ hb).trans (by gcongr; nlinarith [norm_nonneg (Y x)])
  have q4 : |inner ℝ (deriv w 0 (X x)) (Y x)| ≤ w₁ * ‖x‖ ^ 2 := (ap _ _ _ _ hw).trans (by gcongr; nlinarith [norm_nonneg (Y x), norm_nonneg (X x)])
  rw [inner_add_right, inner_add_left, inner_add_left, real_inner_comm (deriv b 0 (Y x)), real_inner_comm (deriv w 0 (X x)), ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq] at h1
  have h2 : e' * ‖x‖ ^ 2 ≤ (3 * a₁ + 2 * b₁ + 2 * w₁) * θ₀ * ‖x‖ ^ 2 ∧ -((3 * a₁ + 2 * b₁ + 2 * w₁) * θ₀ * ‖x‖ ^ 2) ≤ e' * ‖x‖ ^ 2 := by
    rw [h1]
    rw [abs_le] at q1 q1' q2 q3 q4
    have t1 := mul_le_mul_of_nonneg_left q1'.1 h0.le
    have t2 := mul_le_mul_of_nonneg_left q1'.2 h0.le
    have t3 := mul_le_mul_of_nonneg_left q2.1 h0.le
    have t4 := mul_le_mul_of_nonneg_left q2.2 h0.le
    have t5 := mul_le_mul_of_nonneg_left q3.1 h0.le
    have t6 := mul_le_mul_of_nonneg_left q3.2 h0.le
    have t7 := mul_le_mul_of_nonneg_left q4.1 h0.le
    have t8 := mul_le_mul_of_nonneg_left q4.2 h0.le
    constructor <;> linarith [q1.1, q1.2]
  have p2 : 0 < ‖x‖ ^ 2 := by positivity
  rw [abs_le]
  exact ⟨le_of_mul_le_mul_right (by linarith [h2.2]) p2, le_of_mul_le_mul_right h2.1 p2⟩

end Disp

end Separation.Fam

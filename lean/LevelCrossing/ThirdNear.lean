/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: a bounded symmetric perturbation `P` of a closed operator with compact domain moves each singular
value by at most `‖P‖`. Stated for one singular pair, without counting.
-/
import HalfStrip.Levels

namespace LevelCrossing.ThirdNear

open HalfStrip Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem orth_sum {f : ℕ → E} {a : ℕ → ℝ} {T v : E} (h : HasSum (fun i => a i • f i) T) (hv : ∀ i, inner ℝ v (f i) = 0) : inner ℝ v T = 0 := by
  refine (h.mapL (innerSL ℝ v)).unique ((hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0).congr_fun fun i => ?_)
  rw [innerSL_apply_apply, real_inner_smul_right, hv, mul_zero]

/-- The part of a vector in the closed span of an orthonormal sequence, and the rest. -/
theorem split [CompleteSpace E] {f : ℕ → E} (hf : Orthonormal ℝ f) (x : E) : ∃ S : E, HasSum (fun i => inner ℝ x (f i) • f i) S ∧
    (∀ i, inner ℝ (x - S) (f i) = 0) ∧ HasSum (fun i => inner ℝ x (f i) ^ 2) (‖x‖ ^ 2 - ‖x - S‖ ^ 2) := by
  have h1 : Summable fun i => ‖inner ℝ x (f i)‖ ^ 2 := by
    refine (hf.inner_products_summable x).congr fun i => ?_
    rw [real_inner_comm]
  have h2 : Summable fun i => inner ℝ x (f i) • f i := by
    have h3 := (hf.orthogonalFamily).summable_iff_norm_sq_summable (fun i => inner ℝ x (f i))
    exact (h3.2 h1).congr fun i => by simp
  obtain ⟨S, hS⟩ := h2
  have h4 : ∀ i, inner ℝ S (f i) = inner ℝ x (f i) := fun i => by
    have h5 := hS.mapL (innerSL ℝ (f i))
    have h6 := h5.unique (hasSum_single i fun j hj => by
      simp [real_inner_smul_right, hf.2 (Ne.symm hj)])
    simp only [innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hf.1 i] at h6
    rw [real_inner_comm, h6]; ring
  have h7 : ∀ i, inner ℝ (x - S) (f i) = 0 := fun i => by rw [inner_sub_left, h4, sub_self]
  have h8 : HasSum (fun i => inner ℝ x (f i) ^ 2) (inner ℝ x S) := by
    refine (hS.mapL (innerSL ℝ x)).congr_fun fun i => ?_
    simp [real_inner_smul_right, _root_.sq]
  have h9 : inner ℝ (x - S) S = 0 := orth_sum hS h7
  refine ⟨S, hS, h7, ?_⟩
  convert h8 using 1
  have h10 : inner ℝ x S = inner ℝ S S := by rw [inner_sub_left] at h9; linarith
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm x S, h10]
  ring

/-- The graph of `L + P`. -/
noncomputable def pert (G : Submodule ℝ (E × E)) (P : E →L[ℝ] E) : Submodule ℝ (E × E) :=
  G.comap ((ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.snd ℝ E E - P.comp (ContinuousLinearMap.fst ℝ E E))).toLinearMap

theorem mem_pert {G : Submodule ℝ (E × E)} {P : E →L[ℝ] E} {p : E × E} : p ∈ pert G P ↔ (p.1, p.2 - P p.1) ∈ G := Iff.rfl

variable {G : Submodule ℝ (E × E)} {P : E →L[ℝ] E}

theorem pert_closed (hG : IsClosed (G : Set (E × E))) : IsClosed (pert G P : Set (E × E)) :=
  hG.preimage ((ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.snd ℝ E E - P.comp (ContinuousLinearMap.fst ℝ E E))).continuous

theorem pert_zero (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) (g : E) (hg : ((0 : E), g) ∈ pert G P) : g = 0 :=
  h0 g (by simpa using mem_pert.1 hg)

theorem pert_compact (hc : CompactDomain G) : CompactDomain (pert G P) := by
  refine CompactDomain.of_subseq fun q hq h1 => ?_
  obtain ⟨x, ψ, h2, h3⟩ := hc.exists_subseq (q := fun n => ((q n).1, (q n).2 - P (q n).1)) (fun n => mem_pert.1 (hq n)) (C := 1 + ‖P‖) fun n => by
    have h4 : ‖(q n).1‖ ≤ 1 := (norm_fst_le _).trans (h1 n)
    have h5 : ‖(q n).2‖ ≤ 1 := (norm_snd_le _).trans (h1 n)
    refine max_le (by have := norm_nonneg P; simp only; linarith) ((norm_sub_le _ _).trans (add_le_add h5 ((P.le_opNorm _).trans ?_)))
    exact mul_le_of_le_one_right (norm_nonneg _) h4
  exact ⟨x, ψ, h2, h3⟩

theorem pert_infinite (hc : CompactDomain G) (hinf : ¬FiniteDimensional ℝ (G.map (LinearMap.snd ℝ E E))) :
    ¬FiniteDimensional ℝ ((pert G P).map (LinearMap.snd ℝ E E)) := by
  intro h
  have hk := (pert_compact (P := P) hc).finiteDimensional_ker
  have h1 : (pert G P ⊓ LinearMap.ker (LinearMap.snd ℝ E E)).FG := by
    have h2 : (graphKer (pert G P)).FG := (Submodule.fg_iff_finiteDimensional _).2 hk
    convert h2.map (LinearMap.inl ℝ E E) using 1
    ext p
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.snd_apply, Submodule.mem_map, LinearMap.inl_apply, mem_graphKer]
    constructor
    · rintro ⟨a, b⟩; exact ⟨p.1, by rw [← b]; exact a, Prod.ext rfl b.symm⟩
    · rintro ⟨x, a, rfl⟩; exact ⟨a, rfl⟩
  have h2 : (pert G P).FG := Submodule.fg_of_fg_map_of_fg_inf_ker (LinearMap.snd ℝ E E) ((Submodule.fg_iff_finiteDimensional _).2 h) h1
  refine hinf ((Submodule.fg_iff_finiteDimensional _).1 ?_)
  have h3 := h2.map ((ContinuousLinearMap.snd ℝ E E - P.comp (ContinuousLinearMap.fst ℝ E E)) : E × E →L[ℝ] E).toLinearMap
  convert h3 using 1
  ext y
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(p.1, p.2 + P p.1), mem_pert.2 (by simpa using hp), by simp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, mem_pert.1 hp, by simp⟩

theorem near [CompleteSpace E] (hG : IsClosed (G : Set (E × E))) (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) (hc : CompactDomain G)
    (hinf : ¬FiniteDimensional ℝ (G.map (LinearMap.snd ℝ E E))) (hP : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) {ε δ s : ℝ} (hε : ‖P‖ ≤ ε) (hεδ : ε < δ)
    (hδ : δ ≤ s) {x y : E} (hx : x ≠ 0) (hxy : (x, s • y) ∈ G) (hadj : ∀ p ∈ G, inner ℝ p.2 y = s * inner ℝ p.1 x) :
    ∃ s', |s' - s| ≤ δ ∧ ∃ f g : E, f ≠ 0 ∧ (f, s' • g - P f) ∈ G ∧ ∀ p ∈ G, inner ℝ (p.2 + P p.1) g = s' * inner ℝ p.1 f := by
  obtain ⟨-, τp, -, f, g, hf, hg, m1, m2, m3⟩ := exists_isSingularList (pert_closed (P := P) hG) (pert_zero h0) (pert_compact hc) (pert_infinite hc hinf)
  set τ := singularValue (pert G P)
  have hε0 : 0 ≤ ε := (norm_nonneg P).trans hε
  have hδ0 : 0 < δ := hε0.trans_lt hεδ
  have hs0 : 0 < s := hδ0.trans_le hδ
  by_contra hcon
  have hfar : ∀ i, δ < |τ i - s| := fun i => by
    by_contra h
    refine hcon ⟨τ i, not_lt.1 h, f i, g i, hf.ne_zero i, mem_pert.1 (m1 i), fun p hp => ?_⟩
    exact m2 i (p.1, p.2 + P p.1) (mem_pert.2 (by simpa using hp))
  -- the expansions
  obtain ⟨S, S1, S2, S3⟩ := split hf x
  obtain ⟨Y, Y1, Y2, Y3⟩ := split hg y
  obtain ⟨Q, Q1, Q2, Q3⟩ := split hg (P x)
  obtain ⟨R, R1, R2, R3⟩ := split hf (P y)
  have hu : (x, s • y + P x) ∈ pert G P := mem_pert.2 (by simpa using hxy)
  have e1 : ∀ i, s * inner ℝ y (g i) + inner ℝ (P x) (g i) = τ i * inner ℝ x (f i) := fun i => by
    have := m2 i _ hu
    rwa [inner_add_left, real_inner_smul_left] at this
  have e2 : ∀ i, τ i * inner ℝ y (g i) = s * inner ℝ x (f i) + inner ℝ (P y) (f i) := fun i => by
    have h1 := hadj _ (mem_pert.1 (m1 i))
    simp only at h1
    rw [inner_sub_left, real_inner_smul_left, hP, real_inner_comm y, real_inner_comm x, real_inner_comm (P y)] at h1
    linarith
  have hST : (S, s • Y + Q) ∈ pert G P := by
    have h1 : HasSum (fun i => (inner ℝ x (f i) • f i, s • (inner ℝ y (g i) • g i) + inner ℝ (P x) (g i) • g i)) (S, s • Y + Q) :=
      S1.prodMk ((Y1.const_smul s).add Q1)
    refine (pert_closed (P := P) hG).mem_of_tendsto h1 (.of_forall fun F => ?_)
    refine Submodule.sum_mem _ fun i _ => ?_
    have h2 := (pert G P).smul_mem (inner ℝ x (f i)) (m1 i)
    convert h2 using 1
    ext
    · rfl
    · simp only [Prod.smul_snd]
      rw [smul_smul, smul_smul, ← add_smul, e1 i, mul_comm]
  have hx0 : (x - S, s • y + P x - (s • Y + Q)) ∈ pert G P := (pert G P).sub_mem hu hST
  have hz := m3 _ hx0 S2
  simp only at hz
  rw [hz] at hx0
  have n1 : s * ‖y - Y‖ = ‖P x - Q‖ := by
    have : s • (y - Y) = -(P x - Q) := by rw [← sub_eq_zero, ← hz, smul_sub]; abel
    rw [← norm_neg (P x - Q), ← this, norm_smul, Real.norm_of_nonneg hs0.le]
  have n2 : s * ‖x - S‖ ≤ ‖P y - R‖ := by
    have h1 := hadj _ (mem_pert.1 hx0)
    simp only [zero_sub] at h1
    have h2 : inner ℝ (x - S) S = 0 := orth_sum S1 S2
    have h3 : inner ℝ (x - S) R = 0 := orth_sum R1 S2
    have h4 : inner ℝ (x - S) x = ‖x - S‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_right (x - S) x S, h2, sub_zero]
    have h5 : -inner ℝ (x - S) (P y - R) = s * ‖x - S‖ ^ 2 := by
      rw [inner_sub_right, h3, sub_zero, ← h4, ← h1, inner_neg_left, hP]
    have h6 := neg_le_of_abs_le (abs_real_inner_le_norm (x - S) (P y - R))
    rcases eq_or_lt_of_le (norm_nonneg (x - S)) with h7 | h7
    · rw [← h7, mul_zero]; exact norm_nonneg _
    · refine le_of_mul_le_mul_left ?_ h7
      nlinarith
  -- the coefficients
  have hterm : ∀ i, δ ^ 2 * (inner ℝ x (f i) ^ 2 + inner ℝ y (g i) ^ 2) ≤ inner ℝ (P x) (g i) ^ 2 + inner ℝ (P y) (f i) ^ 2 := fun i => by
    have a1 := e1 i
    have a2 := e2 i
    have a3 : δ ^ 2 ≤ (τ i - s) ^ 2 := by rw [← sq_abs (τ i - s)]; exact pow_le_pow_left₀ hδ0.le (hfar i).le 2
    have a4 : δ ^ 2 ≤ (τ i + s) ^ 2 := pow_le_pow_left₀ hδ0.le (by linarith [τp i]) 2
    generalize inner ℝ x (f i) = a at *
    generalize inner ℝ y (g i) = b at *
    have p1 : inner ℝ (P x) (g i) = τ i * a - s * b := by linarith
    have p2 : inner ℝ (P y) (f i) = τ i * b - s * a := by linarith
    rw [p1, p2]
    nlinarith [mul_le_mul_of_nonneg_right a3 (sq_nonneg (a + b)), mul_le_mul_of_nonneg_right a4 (sq_nonneg (a - b))]
  have hsum := hasSum_le hterm ((S3.add Y3).mul_left (δ ^ 2)) (Q3.add R3)
  have b1 : ‖P x‖ ≤ ε * ‖x‖ := (P.le_opNorm x).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))
  have b2 : ‖P y‖ ≤ ε * ‖y‖ := (P.le_opNorm y).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))
  have b3 : (δ * ‖x - S‖) ^ 2 ≤ ‖P y - R‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right hδ (norm_nonneg _)).trans n2) 2
  have b4 : (δ * ‖y - Y‖) ^ 2 ≤ ‖P x - Q‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right hδ (norm_nonneg _)).trans n1.le) 2
  have b5 := pow_le_pow_left₀ (norm_nonneg _) b1 2
  have b6 := pow_le_pow_left₀ (norm_nonneg _) b2 2
  have b7 : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx; positivity
  have b8 : ε ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hεδ hε0 two_ne_zero
  nlinarith [mul_pos (sub_pos.2 b8) b7, mul_nonneg (sub_pos.2 b8).le (sq_nonneg ‖y‖)]

end LevelCrossing.ThirdNear

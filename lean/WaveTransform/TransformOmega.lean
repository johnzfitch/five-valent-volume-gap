/-
The transform, part 3: the self-adjoint operator `Ω (F, G) = (H* G, H F)` of a closed operator `H` given by its graph, the skew operator `S (F, G) = (H* G, -H F)`, and vectors with a
two-sided chain `S (u k) = u (k + 1)` with geometric bounds.
-/
import WaveTransform.TransformChain
import HalfStrip.AbstractBasic

namespace WaveTransform.Omega

open HalfStrip Set Filter Topology

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- `Ω h = k`. -/
def Om (G : Submodule ℝ (X × Y)) (h k : WithLp 2 (X × Y)) : Prop := (h.fst, k.snd) ∈ G ∧ ∀ x ∈ G, inner ℝ x.2 h.snd = inner ℝ x.1 k.fst

/-- `S h = k`. -/
def Sk (G : Submodule ℝ (X × Y)) (h k : WithLp 2 (X × Y)) : Prop := (h.fst, -k.snd) ∈ G ∧ ∀ x ∈ G, inner ℝ x.2 h.snd = inner ℝ x.1 k.fst

/-- `(F, G) ↦ (F, -G)`. -/
def flip (h : WithLp 2 (X × Y)) : WithLp 2 (X × Y) := WithLp.toLp 2 (h.fst, -h.snd)

variable {G : Submodule ℝ (X × Y)} {h k h' k' : WithLp 2 (X × Y)}

@[simp] theorem flip_fst : (flip h).fst = h.fst := rfl
@[simp] theorem flip_snd : (flip h).snd = -h.snd := rfl

theorem inner_pair (h k : WithLp 2 (X × Y)) : inner ℝ h k = inner ℝ h.fst k.fst + inner ℝ h.snd k.snd := WithLp.prod_inner_apply _ _

theorem norm_pair (h : WithLp 2 (X × Y)) : ‖h‖ ^ 2 = ‖h.fst‖ ^ 2 + ‖h.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _

theorem norm_flip (h : WithLp 2 (X × Y)) : ‖flip h‖ = ‖h‖ := by
  have : ‖flip h‖ ^ 2 = ‖h‖ ^ 2 := by rw [norm_pair, norm_pair]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem Om.symm (a : Om G h k) (b : Om G h' k') : inner ℝ k h' = inner ℝ h k' := by
  rw [inner_pair, inner_pair, ← b.2 _ a.1 |>.symm.symm, real_inner_comm h'.fst, ← a.2 _ b.1, real_inner_comm h.snd]
  ring

theorem Om.add (a : Om G h k) (b : Om G h' k') : Om G (h + h') (k + k') :=
  ⟨G.add_mem a.1 b.1, fun x hx => by
    have e1 := a.2 x hx
    have e2 := b.2 x hx
    simp only [WithLp.add_snd, WithLp.add_fst, inner_add_right, e1, e2]⟩

theorem Om.smul (c : ℝ) (a : Om G h k) : Om G (c • h) (c • k) :=
  ⟨G.smul_mem c a.1, fun x hx => by
    have e1 := a.2 x hx
    simp only [WithLp.smul_snd, WithLp.smul_fst, inner_smul_right, e1]⟩

theorem Om.zero : Om G 0 0 := ⟨G.zero_mem, fun x _ => by simp⟩

/-- `S = flip Ω`, and `S flip = - Ω`. -/
theorem Om.sk (a : Om G h k) : Sk G h (flip k) := ⟨by simpa using a.1, a.2⟩

theorem Om.sk' (a : Om G h k) : Sk G (flip h) (-k) := ⟨by simpa using a.1, fun x hx => by
    have := a.2 x hx
    simp only [flip_snd, WithLp.neg_fst, inner_neg_right, this]⟩

theorem Sk.smul (c : ℝ) (a : Sk G h k) : Sk G (c • h) (c • k) :=
  ⟨by simpa using G.smul_mem c a.1, fun x hx => by
    have e1 := a.2 x hx
    simp only [WithLp.smul_snd, WithLp.smul_fst, inner_smul_right, e1]⟩

theorem Sk.add (a : Sk G h k) (b : Sk G h' k') : Sk G (h + h') (k + k') :=
  ⟨by simpa [add_comm] using G.add_mem a.1 b.1, fun x hx => by
    have e1 := a.2 x hx
    have e2 := b.2 x hx
    simp only [WithLp.add_snd, WithLp.add_fst, inner_add_right, e1, e2]⟩

/-- `S` is skew. -/
theorem Sk.skew (a : Sk G h k) (b : Sk G h' k') : inner ℝ k h' = -inner ℝ h k' := by
  have e1 := b.2 _ a.1
  have e2 := a.2 _ b.1
  simp only [inner_neg_left] at e1 e2
  rw [inner_pair, inner_pair, real_inner_comm h'.fst, ← e2, ← e1, real_inner_comm h.snd]
  ring

/-- The graph of `Ω`. -/
def graphOm (G : Submodule ℝ (X × Y)) : Submodule ℝ (WithLp 2 (X × Y) × WithLp 2 (X × Y)) where
  carrier := {p | Om G p.1 p.2}
  add_mem' a b := Om.add a b
  zero_mem' := Om.zero
  smul_mem' c _ a := Om.smul c a

theorem cont_fst : Continuous fun h : WithLp 2 (X × Y) => h.fst := (WithLp.prod_continuous_ofLp 2 X Y).fst
theorem cont_snd : Continuous fun h : WithLp 2 (X × Y) => h.snd := (WithLp.prod_continuous_ofLp 2 X Y).snd

theorem isClosed_graphOm (hG : IsClosed (G : Set (X × Y))) : IsClosed (graphOm G : Set (WithLp 2 (X × Y) × WithLp 2 (X × Y))) := by
  have a : IsClosed {p : WithLp 2 (X × Y) × WithLp 2 (X × Y) | (p.1.fst, p.2.snd) ∈ G} :=
    hG.preimage ((cont_fst.comp continuous_fst).prodMk (cont_snd.comp continuous_snd))
  have b : IsClosed {p : WithLp 2 (X × Y) × WithLp 2 (X × Y) | ∀ x ∈ G, inner ℝ x.2 p.1.snd = inner ℝ x.1 p.2.fst} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (continuous_const.inner (cont_snd.comp continuous_fst))
      (continuous_const.inner (cont_fst.comp continuous_snd))
  exact a.inter b

section
variable [CompleteSpace X] [CompleteSpace Y]

/-- A closed operator is the adjoint of its adjoint. -/
theorem mem_of_adj (hG : IsClosed (G : Set (X × Y))) {a : X} {b : Y} (h : ∀ y y', (∀ x ∈ G, inner ℝ x.2 y = inner ℝ x.1 y') → inner ℝ y' a = inner ℝ y b) :
    (a, b) ∈ G := by
  have := completeSpace_hilbertGraph hG
  set v : WithLp 2 (X × Y) := WithLp.toLp 2 (a, b) with hv
  set w := v - (hilbertGraph G).starProjection v with hw
  have h1 : ∀ x ∈ G, inner ℝ x.2 w.snd = inner ℝ x.1 (-w.fst) := by
    intro x hx
    have := ((hilbertGraph G).sub_starProjection_mem_orthogonal v) (WithLp.toLp 2 x) hx
    rw [← hw, inner_pair] at this
    rw [inner_neg_right]
    exact eq_neg_of_add_eq_zero_right this
  have h2 := h _ _ h1
  have h3 : inner ℝ w v = 0 := by
    rw [inner_pair]
    rw [inner_neg_left] at h2
    change inner ℝ w.fst a + inner ℝ w.snd b = 0
    linarith
  have h4 : inner ℝ w ((hilbertGraph G).starProjection v) = 0 := by
    rw [real_inner_comm]
    exact ((hilbertGraph G).sub_starProjection_mem_orthogonal v) _ ((hilbertGraph G).starProjection_apply_mem v)
  have h5 : inner ℝ w w = 0 := by
    conv_lhs => rw [hw, inner_sub_right]
    rw [← hw, h3, h4, sub_zero]
  have h6 : v = (hilbertGraph G).starProjection v := sub_eq_zero.1 (inner_self_eq_zero.1 h5)
  have h7 : v ∈ hilbertGraph G := h6 ▸ (hilbertGraph G).starProjection_apply_mem v
  exact h7

/-- `Ω` is self-adjoint. -/
theorem Om.of_adj (hG : IsClosed (G : Set (X × Y))) (h : ∀ p q, Om G p q → inner ℝ q h' = inner ℝ p k') : Om G h' k' := by
  constructor
  · refine mem_of_adj hG fun y y' hy => ?_
    have := h (WithLp.toLp 2 (0, y)) (WithLp.toLp 2 (y', 0)) ⟨G.zero_mem, hy⟩
    rw [inner_pair, inner_pair] at this
    simpa using this
  · intro x hx
    have := h (WithLp.toLp 2 (x.1, 0)) (WithLp.toLp 2 (0, x.2)) ⟨hx, fun x _ => by simp⟩
    rw [inner_pair, inner_pair] at this
    simpa using this

/-- `A = (1 + Ω²)⁻¹`. -/
theorem exists_res (hG : IsClosed (G : Set (X × Y))) : ∃ A : WithLp 2 (X × Y) →L[ℝ] WithLp 2 (X × Y), Calc.Unit01 A ∧ ∀ h, ∃ w, Om G (A h) w ∧ Om G w (h - A h) := by
  have : CompleteSpace (WithLp 2 (X × Y)) := inferInstance
  have gen : ∀ {Z : Type _} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z] (K : Submodule ℝ (Z × Z)), IsClosed (K : Set (Z × Z)) →
      ∃ R : Z →L[ℝ] Z, IsResolvent K R := fun K hK => exists_resolvent_aux hK
  have hc := isClosed_graphOm hG
  obtain ⟨A, hA⟩ := gen (graphOm G) hc
  have hs := fun x y => IsResolvent.symm hA x y
  have hp := fun x => IsResolvent.nonneg hA x
  refine ⟨A, ⟨hs, hp, fun x => ?_⟩, fun h => ?_⟩
  · obtain ⟨-, -, -, b, -⟩ := hA.bound x
    calc _ ≤ ‖A x‖ * ‖x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * ‖x‖ := by gcongr
      _ = _ := by ring
  · obtain ⟨g, hg, hp, -⟩ := hA.energy h
    refine ⟨g, hg, Om.of_adj hG fun p q hpq => ?_⟩
    have := hp (p, q) hpq
    rw [inner_sub_right]
    exact eq_sub_of_add_eq this

/-- The hypotheses on a closed subspace `N` that is invariant under `Ω` and `flip` and does not meet the kernel. -/
structure Inv (G : Submodule ℝ (X × Y)) (N : Submodule ℝ (WithLp 2 (X × Y))) : Prop where
  closed : IsClosed (N : Set (WithLp 2 (X × Y)))
  om : ∀ u ∈ N, ∀ v, Om G u v → v ∈ N
  res : ∀ h ∈ N, ∀ v w, Om G v w → Om G w (h - v) → v ∈ N
  flip : ∀ u ∈ N, flip u ∈ N
  ker : ∀ u ∈ N, Om G u 0 → u = 0
  dense : ∀ h, (∀ y z, Om G y z → inner ℝ h y = 0) → h = 0

/-- A chain of `S` with geometric bounds. -/
structure Chain (G : Submodule ℝ (X × Y)) (N : Submodule ℝ (WithLp 2 (X × Y))) (D b : ℝ) (u : ℤ → WithLp 2 (X × Y)) : Prop where
  D0 : 0 ≤ D
  b1 : 1 ≤ b
  mem : ∀ k, u k ∈ N
  sk : ∀ k, Sk G (u k) (u (k + 1))
  le : ∀ k, ‖u k‖ ≤ D * b ^ k.natAbs

theorem exists_chain {N : Submodule ℝ (WithLp 2 (X × Y))} (hG : IsClosed (G : Set (X × Y))) (hN : Inv G N) {h : WithLp 2 (X × Y)} (hh : h ∈ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ D b u, Chain G N D b u ∧ ‖h - u 0‖ < ε := by
  obtain ⟨A, hA, hr⟩ := exists_res hG
  have i : ∀ x ∈ N, A x ∈ N := fun x hx => by
    obtain ⟨w, h1, h2⟩ := hr x
    exact hN.res x hx _ w h1 h2
  have wz : ∀ x w, Om G (A x) w → Om G w (x - A x) → inner ℝ (A x) (x - A x) = 0 → w = 0 := fun x w h1 h2 h3 =>
    inner_self_eq_zero.1 ((h1.symm h2).trans h3)
  obtain ⟨a, ha, hc, ⟨D, b, hD, hb, hle⟩, hd⟩ := Calc.exists_chain hA hN.closed i
    (fun x _ hx => by
      obtain ⟨w, h1, h2⟩ := hr x
      have := wz x w h1 h2 (by rw [hx, inner_zero_left])
      rw [this, hx, sub_zero] at h2
      refine hN.dense x fun y z hyz => ?_
      rw [h2.symm hyz, inner_zero_left])
    (fun x hx e => by
      obtain ⟨w, h1, h2⟩ := hr x
      have := wz x w h1 h2 (by rw [e, sub_self, inner_zero_right])
      rw [this, e] at h1
      exact hN.ker x hx h1) hh hε
  have hw : ∀ j, ∃ w, Om G (a j) w ∧ Om G w (a (j + 1)) := fun j => by
    obtain ⟨w, h1, h2⟩ := hr (a j + a (j + 1))
    rw [hc] at h1 h2
    exact ⟨w, h1, by simpa using h2⟩
  choose w hw1 hw2 using hw
  have hwn : ∀ j : ℤ, ‖w j‖ ≤ D * b ^ (j.natAbs + 1) := fun j => by
    have e : ‖w j‖ ^ 2 = inner ℝ (a j) (a (j + 1)) := by rw [← real_inner_self_eq_norm_sq]; exact (hw1 j).symm (hw2 j)
    have h1 : ‖a (j + 1)‖ ≤ D * b ^ (j.natAbs + 1) := (hle _).trans (by gcongr; omega)
    have h2 : ‖a j‖ ≤ D * b ^ (j.natAbs + 1) := (hle _).trans (by gcongr; omega)
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [e, sq (D * _)]
    exact (real_inner_le_norm _ _).trans (by gcongr)
  let s : ℤ → ℝ := fun j => (-1) ^ j
  have hs : ∀ j, ‖s j‖ = 1 := fun j => by simp [s]
  have hs1 : ∀ j, s (j + 1) = -s j := fun j => by simp [s, zpow_add_one₀]
  let u : ℤ → WithLp 2 (X × Y) := fun k => if k % 2 = 0 then s (k / 2) • a (k / 2) else s (k / 2) • flip (w (k / 2))
  refine ⟨D * b, b, u, ⟨by positivity, hb, fun k => ?_, fun k => ?_, fun k => ?_⟩, ?_⟩
  · dsimp only [u]
    split_ifs
    · exact N.smul_mem _ (ha _)
    · exact N.smul_mem _ (hN.flip _ (hN.om _ (ha _) _ (hw1 _)))
  · dsimp only [u]
    rcases Int.emod_two_eq_zero_or_one k with e | e
    · have e1 : (k + 1) % 2 ≠ 0 := by omega
      have e2 : (k + 1) / 2 = k / 2 := by omega
      simp only [e, e1, e2, ite_true, ite_false]
      exact (hw1 _).sk.smul _
    · have e0 : k % 2 ≠ 0 := by omega
      have e1 : (k + 1) % 2 = 0 := by omega
      have e2 : (k + 1) / 2 = k / 2 + 1 := by omega
      simp only [e0, e1, e2, ite_true, ite_false, hs1]
      have := (hw2 (k / 2)).sk'.smul (s (k / 2))
      rwa [smul_neg, ← neg_smul] at this
  · dsimp only [u]
    have hb0 : 0 < b := by linarith
    split_ifs
    · rw [norm_smul, hs, one_mul]
      refine (hle _).trans ?_
      rw [mul_assoc, ← pow_succ']
      gcongr
      omega
    · rw [norm_smul, hs, one_mul, norm_flip]
      refine (hwn _).trans ?_
      rw [mul_assoc, ← pow_succ']
      gcongr
      omega
  · simpa [u, s] using hd

end

end WaveTransform.Omega

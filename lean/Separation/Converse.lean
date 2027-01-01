/-
"Completeness of Separation" (`complete.tex`), the converse half of Theorem 1.1, with Proposition 2.2 of `phase.tex`: a matrix that passes the linear test gives a pair of the
singular space of `σ = 4 Im E`.
-/
import Separation.Ext
import Separation.InfMain

namespace Separation.Converse

open Complex Filter Topology Set ComplexConjugate MeasureTheory PhaseRule PhaseRule.LinearTest Separation.Copy Separation.Herm Separation.Ext HalfStrip

variable {m dn : ℕ} {lam : ℤ} {c : ℝ} {E : ℂ} {f : Fin 2 → ℂ → ℂ} {C : Matrix (Fin 2) (Fin 2) ℂ}

/-- `(-1)^dn` as a real sign. -/
theorem sign_real (dn : ℕ) : ((-1 : ℂ) ^ dn) = (((-1 : ℝ) ^ dn : ℝ) : ℂ) := by push_cast; ring

theorem mem_Rp_of_pos {x : ℝ} (h : 0 < x) : (x : ℂ) ∈ Rp := by simpa [Rp] using h

/-- **The data of the pair**: `K = Im (g₁ ḡ₂)`, and its odd and even parts have all the properties of `Prof`. -/
theorem exists_prof (hc : 0 < c) (T : IsTest m dn lam (c ^ 2) E f C) :
    ∃ g₁ g₂ : ℂ → ℂ, Sol Om (fun w => coeff m (dn / 2) lam (c ^ 2) w + E) g₁ ∧ Sol Om (fun w => coeff m (dn / 2) lam (c ^ 2) w + E) g₂ ∧
      (∀ w ∈ Rp, (bf C (fun a => f a w) (fun a => f a w)).re = kk g₁ g₂ w) ∧
      Prof (potential m (dn / 2) lam c) (4 * E.im) (Even dn) (od (kk g₁ g₂)) (ev (kk g₁ g₂)) (od (kx g₁ g₂)) (ev (kx g₁ g₂)) := by
  have hpi := Real.pi_pos
  have hc2 : 0 < c ^ 2 := by positivity
  have hq := differentiableOn_coeff (m := m) (n := dn / 2) (lam := lam) (ρ := c ^ 2) (E := E)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0 : (0 : ℝ) ≤ dn / 2 := by positivity
  obtain ⟨F, hF, eF⟩ := exists_basis T.sol T.indep
  obtain ⟨R, hR, hRl⟩ := T.half
  obtain ⟨M, hM, hMt⟩ := T.turn
  -- the two linear maps
  have tR := hF.turn (R := R) fun t ht a => by
    obtain ⟨l, hl⟩ := hRl t ht
    have mL : (-(t * I) : ℂ) ∈ Om := Lo_sub (by simp only [Lo, mem_ofPred_eq]; simp; exact ⟨ht.2, ht.1⟩)
    have mU : (t * I : ℂ) ∈ Om := Up_sub (by simp only [Up, mem_ofPred_eq]; simpa using ht)
    have lim : ∀ (z : ℂ), z.re = 0 → z ∈ Om → ∀ a, Tendsto (fun x : ℝ => f a (x + z)) (𝓝[>] 0) (𝓝 (F a z)) := fun z hz0 hz a => by
      have h1 : Tendsto (fun x : ℝ => (x : ℂ) + z) (𝓝[>] 0) (𝓝 z) := by
        have : Tendsto (fun x : ℝ => (x : ℂ) + z) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) + z)) := (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + z).tendsto 0
        rw [ofReal_zero, zero_add] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine (((hF.sol a).hasDerivAt isOpen_Om hz).continuousAt.tendsto.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact eF a (show 0 < ((x : ℂ) + z).re by rw [add_re, hz0, ofReal_re, add_zero]; exact hx)
    have e1 : l = fun b => F b (-(t * I)) := funext fun b => tendsto_nhds_unique (hl b).1 (by simpa [sub_eq_add_neg] using lim _ (by simp) mL b)
    rw [← e1]
    exact tendsto_nhds_unique (lim _ (by simp) mU a) (hl a).2
  have tM : ∀ w ∈ Rp, ∀ a, F a (w + 2 * Real.pi * I) = M.mulVec (fun b => F b w) a := fun w hw a => by
    rw [eF a (show w + 2 * Real.pi * I ∈ Rp by simpa [Rp] using hw), hMt w hw a]
    simp only [Matrix.mulVec, dotProduct, eF _ hw]
  have iR : ∀ v, bf C (R.mulVec v) (R.mulVec v) = bf C v v := fun v => by rw [bf_mulVec, hR]
  have iM : ∀ v, bf C (M.mulVec v) (M.mulVec v) = (((-1 : ℝ) ^ dn : ℝ) : ℂ) * bf C v v := fun v => by rw [bf_mulVec, hM, bf_smul, sign_real]
  have habs : |(-1 : ℝ) ^ dn| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  -- the corners
  obtain ⟨Y, h, δ, hY⟩ := exists_reg hm0 (dn / 2) lam (c ^ 2) E
  obtain ⟨b, hb, nb⟩ := T.zero
  have hb' : ∀ a, SingularCoeff m (fun x => F a x) (b a) := fun a => Tendsto.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [eF a (mem_Rp_of_pos hx)]) (hb a)
  obtain ⟨i, -, hi, -⟩ := Corner.split hm0 hq hY hF.sol (hF.wr _ one_mem) hb'
  obtain ⟨D₀, hD0, k0⟩ := Corner.bound hm0 hq hY hF.sol (hF.wr _ one_mem) hb' nb
  obtain ⟨G, hG, gl, gu⟩ := hF.sharp tM
  obtain ⟨Y', h', δ', hY'⟩ := exists_reg hn0 m (-lam) (c ^ 2) E
  obtain ⟨b', hbp, nb'⟩ := T.pi
  have hbp' : ∀ a, SingularCoeff (dn / 2) (fun x => G a x) (b' a) := fun a => Tendsto.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [gl _ (Or.inl (mem_Rp_of_pos hx)), eF a (add_pi_mem_Rp.2 (mem_Rp_of_pos hx))]) (hbp a)
  obtain ⟨D₁, hD1, k1⟩ := Corner.bound hn0 differentiableOn_coeff hY' hG.sol (hG.wr _ one_mem) hbp' nb'
  -- infinity
  obtain ⟨B, hB, nB⟩ := T.grow
  obtain ⟨A, hA, nA⟩ := T.upper
  have hsub := Hp_sub.trans Rp_sub
  obtain ⟨D₂, X, hD2, k2⟩ := Inf.at_infinity hc2 (fun a => (hF.sol a).mono hsub) (hF.wr _ (hsub (by simp [Hp])))
    (ofReal_ne_zero.2 (pow_ne_zero dn (by norm_num : (-1 : ℝ) ≠ 0))) iM (fun w hw a => tM w (Hp_sub hw) a) (B := B) (A := A)
    (fun a => Tendsto.congr' (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [eF a (mem_Rp_of_pos hx)]) (hB a)) nB
    (fun a => Tendsto.congr' (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [eF a (add_pi_mem_Rp.2 (mem_Rp_of_pos hx))]) (hA a)) nA
  -- the reduction
  obtain ⟨x, y, z, u, hK⟩ := exists_im T.herm (fun h0 => hi (by rw [h0]; rfl)) nb
  set g₁ := fun w => x * F 0 w + y * F 1 w with hg1
  set g₂ := fun w => z * F 0 w + u * F 1 w with hg2
  have s1 := (hF.sol 0).comb (hF.sol 1) isOpen_Om x y
  have s2 := (hF.sol 0).comb (hF.sol 1) isOpen_Om z u
  have hkk : ∀ w, kk g₁ g₂ w = (bf C (fun a => F a w) (fun a => F a w)).re := fun w => (hK fun a => F a w).symm
  refine ⟨g₁, g₂, s1, s2, fun w hw => ?_, prof_of_kk (closed := Even dn) (e := (-1) ^ dn) s1 s2 ?_ ?_ ?_ (fun h => h.neg_one_pow)
    (fun h => (Nat.not_even_iff_odd.1 h).neg_one_pow) ⟨D₀, δ / 2, hD0, half_pos hY.pos, ?_⟩ ⟨D₁, δ' / 2, hD1, half_pos hY'.pos, ?_⟩ ⟨D₂, X, ?_⟩⟩
  · rw [hkk]; simp only [eF _ hw]
  · intro w hw; simp only [hg1, hF.zero _ w hw]; ring
  · intro w hw
    rw [hkk, hkk, show (fun a => F a (-w)) = R.mulVec fun b => F b w from funext (tR w hw), iR]
  · intro w hw
    rw [hkk, hkk, show (fun a => F a (w + 2 * Real.pi * I)) = M.mulVec fun b => F b w from funext (tM w hw), iM, re_ofReal_mul]
  · intro w a1 a2 a3
    rw [hkk]
    exact (abs_re_le_norm _).trans (k0 w a1 a2 a3)
  · intro w a1 a2 a3
    have h1 := k1 w a1 a2 a3
    have hsm : |w.im| < Real.pi := by
      have := (abs_im_le_norm w).trans a3
      linarith [hY'.le, hY'.pos, Real.pi_gt_three]
    obtain ⟨c1, c2⟩ := abs_lt.1 hsm
    have hcase : 0 < w.re ∨ w.im ≠ 0 := by
      rcases a1.lt_or_eq with h2 | h2
      · exact Or.inl h2
      · exact Or.inr fun h3 => a2 (Complex.ext h2.symm h3)
    constructor
    · intro hi'
      have hm : w ∈ Rp ∪ Lo := hcase.imp id fun h2 => ⟨c1, lt_of_le_of_ne hi' h2⟩
      rw [hkk, show (fun a => F a (w + Real.pi * I)) = fun a => G a w from funext fun a => (gl w hm a).symm]
      exact (abs_re_le_norm _).trans h1
    · intro hi'
      have hm : w ∈ Rp ∪ Up := hcase.imp id fun h2 => ⟨lt_of_le_of_ne hi' (Ne.symm h2), c2⟩
      rw [show (fun a => G a w) = M.mulVec fun b => F b (w - Real.pi * I) from funext (gu w hm), iM, norm_mul, norm_real, Real.norm_eq_abs, habs, one_mul] at h1
      rw [hkk]
      exact (abs_re_le_norm _).trans h1
  · intro w a1 a2
    rw [hkk]
    exact (abs_re_le_norm _).trans (k2 w a1 a2)

/-- The pair of `K` is the pair of `kk`, almost everywhere on the strip. -/
theorem ae_parts {g₁ g₂ : ℂ → ℂ} (hK : ∀ w ∈ Rp, (bf C (fun a => f a w) (fun a => f a w)).re = kk g₁ g₂ w) :
    ((fun p : ℝ × ℝ => (product f C p.1 (-p.2) - product f C p.1 p.2) / 2) =ᵐ[volume.restrict strip] od (kk g₁ g₂)) ∧
      ((fun p : ℝ × ℝ => (product f C p.1 (-p.2) + product f C p.1 p.2) / 2) =ᵐ[volume.restrict strip] ev (kk g₁ g₂)) := by
  have hs : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
  have h1 : ∀ p ∈ strip, product f C p.1 (-p.2) = kk g₁ g₂ (dn p) ∧ product f C p.1 p.2 = kk g₁ g₂ (up p) := fun p hp => by
    have hp1 : 0 < p.1 := hp.1
    refine ⟨?_, ?_⟩
    · rw [← hK _ (show dn p ∈ Rp by simpa [Rp, dn] using hp1)]
      unfold product bf dn; push_cast; simp only [neg_mul, ← sub_eq_add_neg]
    · rw [← hK _ (show up p ∈ Rp by simpa [Rp, up] using hp1)]
      rfl
  constructor
  · filter_upwards [ae_restrict_mem hs] with p hp
    rw [(h1 p hp).1, (h1 p hp).2]; rfl
  · filter_upwards [ae_restrict_mem hs] with p hp
    rw [(h1 p hp).1, (h1 p hp).2, add_comm]; rfl

/-- The adjoint equation for a pair with the data of `Prof`. -/
theorem weak_graph {σ : ℝ} {F G Fs Gs : ℝ × ℝ → ℝ} (P : Prof (potential m (dn / 2) lam c) σ (Even dn) F G Fs Gs) {u v : H}
    (e1 : u =ᵐ[volume.restrict strip] F) (e2 : v =ᵐ[volume.restrict strip] G) :
    ∀ p ∈ stripGraph m (dn / 2) lam c (Even dn), inner ℝ p.2 v = σ * inner ℝ p.1 u := by
  let K : Submodule ℝ (H × H) :=
    { carrier := {p | inner ℝ p.2 v = σ * inner ℝ p.1 u}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, inner_add_left] at ha hb ⊢
        rw [ha, hb]; ring
      zero_mem' := by simp only [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, inner_zero_left, mul_zero]
      smul_mem' := fun a p hp => by
        simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left] at hp ⊢
        rw [hp]; ring }
  have hK : IsClosed (K : Set (H × H)) := isClosed_eq (by fun_prop) (by fun_prop)
  have hle : stripGraph m (dn / 2) lam c (Even dn) ≤ K := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 fun q hq => ?_) hK
    obtain ⟨φ, hφ, h1, h2⟩ := hq
    show inner ℝ q.2 v = σ * inner ℝ q.1 u
    rw [inner_eq _ _ h2 e2, inner_eq _ _ h1 e1]
    exact P.weak hφ
  exact fun p hp => hle hp

theorem mem_singularSpace {G : Submodule ℝ (H × H)} {σ : ℝ} {q : H × H} :
    q ∈ singularSpace G σ ↔ (q.1, σ • q.2) ∈ G ∧ ∀ p ∈ G, inner ℝ p.2 q.2 = σ * inner ℝ p.1 q.1 := by
  simp only [singularSpace, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.fst_apply, LinearMap.snd_apply, innerₛₗ_apply_apply, smul_eq_mul, sub_eq_zero, Subtype.forall]

/-- **The converse half of Theorem 1.1.** -/
theorem mem_of_test (hc : 0 < c) {q : H × H} (hq : IsProductPair m dn lam (c ^ 2) E q) :
    q ∈ singularSpace (stripGraph m (dn / 2) lam c (Even dn)) (4 * E.im) := by
  obtain ⟨f, C, T, h1, h2⟩ := hq
  obtain ⟨g₁, g₂, -, -, hK, P⟩ := exists_prof hc T
  obtain ⟨a1, a2⟩ := ae_parts hK
  have e1 := h1.trans a1
  have e2 := h2.trans a2
  refine mem_singularSpace.2 ⟨(P.inDomain (q := (q.1, (4 * E.im) • q.2)) e1 ?_).mem_stripGraph hc, weak_graph P e1 e2⟩
  filter_upwards [Lp.coeFn_smul (4 * E.im) q.2, e2] with p h3 h4
  rw [h3, Pi.smul_apply, h4, smul_eq_mul]

end Separation.Converse

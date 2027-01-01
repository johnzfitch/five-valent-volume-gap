/-
The list of positive singular values of a closed operator with a compact graph domain exists: the eigenvectors of the resolvent
`(1 + L* L)⁻¹` are chosen one after the other, each with the largest eigenvalue on the orthogonal complement of the ones before.
-/
import HalfStrip.AbstractBasic

namespace HalfStrip

open Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A compact symmetric operator that is not zero has an eigenvalue of absolute value `‖S‖`. -/
theorem exists_eigenvector_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {S : H →L[ℝ] H}
    (hSc : IsCompactOperator S) (hSs : S.IsSymmetric) (hS0 : S ≠ 0) :
    ∃ k : ℝ, k ≠ 0 ∧ ‖k‖ = ‖S‖ ∧ ∃ v, Module.End.HasEigenvector (S : Module.End ℝ H) k v := by
  have hnon : (spectrum ℝ S).Nonempty := by
    by_contra hem
    apply hS0
    rw [← ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero hSc hSs]
    intro μ hμ
    by_contra h0
    exact hem ⟨μ, (hSc.hasEigenvalue_iff_mem_spectrum h0).1 hμ⟩
  obtain ⟨k, hk, hk1⟩ := spectrum.exists_nnnorm_eq_spectralRadius_of_nonempty hnon
  rw [S.spectralRadius_eq_nnnorm hSs.isSelfAdjoint, ENNReal.coe_inj] at hk1
  have hk2 : ‖k‖ = ‖S‖ := by rw [← coe_nnnorm, hk1, coe_nnnorm]
  have hk0 : k ≠ 0 := fun h => hS0 (norm_eq_zero.1 (by rw [← hk2, h, norm_zero]))
  exact ⟨k, hk0, hk2, ((hSc.hasEigenvalue_iff_mem_spectrum hk0).2 hk).exists_hasEigenvector⟩

/-- A compact symmetric nonnegative operator that maps `W` to itself and is not zero on `Wᗮ` attains its norm on `Wᗮ` at an eigenvector. -/
theorem exists_top_eigenvector [CompleteSpace E] {T : E →L[ℝ] E} (hT : IsCompactOperator T)
    (hs : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y)) (hn : ∀ x, 0 ≤ inner ℝ (T x) x) {W : Submodule ℝ E} (hW : ∀ w ∈ W, T w ∈ W)
    (hne : ∃ v ∈ Wᗮ, T v ≠ 0) :
    ∃ f ∈ Wᗮ, ‖f‖ = 1 ∧ ∃ μ : ℝ, 0 < μ ∧ T f = μ • f ∧ ∀ v ∈ Wᗮ, ‖T v‖ ≤ μ * ‖v‖ := by
  have hU : ∀ v ∈ Wᗮ, T v ∈ Wᗮ := fun v hv => (Submodule.mem_orthogonal _ _).2 fun w hw => by
    rw [← hs]
    exact (Submodule.mem_orthogonal _ _).1 hv _ (hW w hw)
  obtain ⟨S, hSv, hSc, hSs⟩ : ∃ S : Wᗮ →L[ℝ] Wᗮ, (∀ v : Wᗮ, ((S v : Wᗮ) : E) = T v) ∧ IsCompactOperator S ∧ S.IsSymmetric :=
    ⟨T.restrict hU, fun _ => rfl, hT.restrict' hU, fun x y => hs x y⟩
  have hS0 : S ≠ 0 := by
    obtain ⟨v, hv, h1⟩ := hne
    intro h0
    apply h1
    rw [← hSv ⟨v, hv⟩, h0]
    rfl
  obtain ⟨k, hk0, hk2, v, hv⟩ := exists_eigenvector_norm hSc hSs hS0
  have hv1 : S v = k • v := hv.apply_eq_smul
  have hv0 : (v : E) ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hvn : 0 < ‖(v : E)‖ := norm_pos_iff.2 hv0
  have hTv : T v = k • (v : E) := by rw [← hSv, hv1]; rfl
  have hkpos : 0 < k := by
    have h1 := hn v
    rw [hTv, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left h1 (by positivity)) (Ne.symm hk0)
  refine ⟨‖(v : E)‖⁻¹ • (v : E), Wᗮ.smul_mem _ v.2, ?_, k, hkpos, ?_, fun u hu => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  · rw [map_smul, hTv, smul_comm]
  · have h1 := S.le_opNorm ⟨u, hu⟩
    rw [← hk2, Real.norm_of_nonneg hkpos.le] at h1
    rw [← hSv ⟨u, hu⟩]
    exact h1

/-- What the greedy choice keeps: a finite-dimensional space in the domain that contains the kernel and is invariant. -/
def IsStage (G : Submodule ℝ (E × F)) (R : E →L[ℝ] E) (W : Submodule ℝ E) : Prop :=
  FiniteDimensional ℝ W ∧ graphKer G ≤ W ∧ (∀ w ∈ W, R w ∈ W) ∧ W ≤ G.map (LinearMap.fst ℝ E F)

/-- One step of the greedy choice. -/
theorem IsStage.exists_next [CompleteSpace E] {G : Submodule ℝ (E × F)} (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0)
    (hinf : ¬ FiniteDimensional ℝ (G.map (LinearMap.snd ℝ E F))) {R : E →L[ℝ] E} (hR : IsResolvent G R) (hRc : IsCompactOperator R)
    {W : Submodule ℝ E} (hW : IsStage G R W) :
    ∃ f ∈ Wᗮ, ‖f‖ = 1 ∧ (∃ μ : ℝ, 0 < μ ∧ R f = μ • f ∧ ∀ v ∈ Wᗮ, ‖R v‖ ≤ μ * ‖v‖) ∧ IsStage G R (W ⊔ Submodule.span ℝ {f}) := by
  obtain ⟨hfd, hker, hinv, hdom⟩ := hW
  have hne : ∃ v ∈ Wᗮ, R v ≠ 0 := by
    by_contra! hall
    have h1 : ∀ p ∈ G, p.1 ∈ W := fun p hp => by
      obtain ⟨w, hw, v, hv, hwv⟩ := W.exists_add_mem_mem_orthogonal p.1
      obtain ⟨q, hq, hq1⟩ := hdom hw
      have hq1 : q.1 = w := hq1
      have hv1 : (p - q).1 = v := by rw [Prod.fst_sub, hq1, hwv, add_sub_cancel_left]
      obtain ⟨g, hg, hgp⟩ := hR v
      have h2 := hgp _ (G.sub_mem hp hq)
      rw [hall v hv] at hg h2
      rw [h0 g hg, inner_zero_right, inner_zero_right, add_zero, hv1] at h2
      rw [hwv, inner_self_eq_zero.1 h2.symm, add_zero]
      exact hw
    have h2 : FiniteDimensional ℝ G := by
      let φ : G →ₗ[ℝ] W := ((LinearMap.fst ℝ E F).comp G.subtype).codRestrict W fun p => h1 _ p.2
      refine Module.Finite.of_injective φ fun a b hab => fst_injective h0 le_rfl ?_
      exact congrArg (Subtype.val : W → E) hab
    exact hinf inferInstance
  obtain ⟨f, hf, hf1, μ, hμ, hfμ, hmax⟩ := exists_top_eigenvector hRc hR.symm hR.nonneg hinv hne
  refine ⟨f, hf, hf1, ⟨μ, hμ, hfμ, hmax⟩, inferInstance, hker.trans le_sup_left, ?_, sup_le hdom ?_⟩
  · intro x hx
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    rw [map_add, map_smul, hfμ]
    exact Submodule.add_mem_sup (hinv w hw)
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f)))
  · rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨g, hg, -⟩ := hR f
    refine ⟨μ⁻¹ • (R f, g), G.smul_mem _ hg, ?_⟩
    change μ⁻¹ • R f = f
    rw [hfμ, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]

/-- The eigenvectors of the resolvent: the greedy sequence. -/
theorem exists_greedy [CompleteSpace E] {G : Submodule ℝ (E × F)} (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) (hc : CompactDomain G)
    (hinf : ¬ FiniteDimensional ℝ (G.map (LinearMap.snd ℝ E F))) {R : E →L[ℝ] E} (hR : IsResolvent G R) (hRc : IsCompactOperator R) :
    ∃ (f : ℕ → E) (μ : ℕ → ℝ), Orthonormal ℝ f ∧ (∀ n, 0 < μ n) ∧ (∀ n, R (f n) = μ n • f n) ∧ (∀ n, ∀ k ∈ graphKer G, inner ℝ k (f n) = 0) ∧
      ∀ n v, (∀ k ∈ graphKer G, inner ℝ k v = 0) → (∀ m < n, inner ℝ (f m) v = 0) → ‖R v‖ ≤ μ n * ‖v‖ := by
  choose! nx hnx1 hnx2 hnx3 hnx4 using fun (W : Submodule ℝ E) (hW : IsStage G R W) => hW.exists_next h0 hinf hR hRc
  let V : ℕ → Submodule ℝ E := fun n => Nat.rec (graphKer G) (fun _ W => W ⊔ Submodule.span ℝ {nx W}) n
  have hVs : ∀ n, V (n + 1) = V n ⊔ Submodule.span ℝ {nx (V n)} := fun n => rfl
  have hV : ∀ n, IsStage G R (V n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hc.finiteDimensional_ker, le_rfl, fun w hw => ?_, fun w hw => ⟨(w, 0), hw, rfl⟩⟩
      have hw' : (w, (0 : F)) ∈ G := hw
      obtain ⟨g, hg, hgp⟩ := hR w
      have h1 := hgp _ (G.sub_mem hw' hg)
      have h2 : inner ℝ (0 - g) (0 - g) + inner ℝ (w - R w) (w - R w) = (0 : ℝ) := by
        simp only [Prod.mk_sub_mk] at h1
        rw [inner_sub_right (w - R w), inner_sub_right (0 - g), inner_zero_right]; linarith
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
      have h3 : ‖w - R w‖ = 0 := by nlinarith [sq_nonneg ‖0 - g‖, sq_nonneg ‖w - R w‖]
      rw [← sub_eq_zero.1 (norm_eq_zero.1 h3)]
      exact hw
    | succ n ih => rw [hVs]; exact hnx4 _ ih
  have hmono : Monotone V := monotone_nat_of_le_succ fun n => by rw [hVs]; exact le_sup_left
  have hmem : ∀ m n, m < n → nx (V m) ∈ V n := fun m n hmn =>
    hmono hmn (by rw [Nat.succ_eq_add_one, hVs]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  choose μ hμ1 hμ2 hμ3 using fun n => hnx3 _ (hV n)
  refine ⟨fun n => nx (V n), μ, ⟨fun n => hnx2 _ (hV n), ?_⟩, hμ1, hμ2, fun n k hk => ?_, fun n v hk hv => hμ3 n v ?_⟩
  · intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact (Submodule.mem_orthogonal _ _).1 (hnx1 _ (hV n)) _ (hmem _ _ h)
    · exact (Submodule.mem_orthogonal' _ _).1 (hnx1 _ (hV m)) _ (hmem _ _ h)
  · exact (Submodule.mem_orthogonal _ _).1 (hnx1 _ (hV n)) _ ((hV n).2.1 hk)
  · refine (Submodule.mem_orthogonal _ _).2 fun w hw => ?_
    have h1 : V n ≤ (Submodule.span ℝ {v})ᗮ := by
      clear hw
      induction n with
      | zero => exact fun k hk' => (Submodule.mem_orthogonal_singleton_iff_inner_left).2 (hk k hk')
      | succ n ih =>
        rw [hVs, sup_le_iff]
        refine ⟨ih fun m hm => hv m (hm.trans (Nat.lt_succ_self n)), ?_⟩
        rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact hv n (Nat.lt_succ_self n)
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h1 hw)

/-- Orthonormal vectors are separated. -/
theorem orthonormal_separated {f : ℕ → E} (hf : Orthonormal ℝ f) {m n : ℕ} (h : m ≠ n) : 1 ≤ ‖f m - f n‖ := by
  have h1 := norm_sub_sq_real (f m) (f n)
  rw [hf.2 h, hf.1, hf.1] at h1
  nlinarith [norm_nonneg (f m - f n)]

/-- A closed operator with a compact graph domain and an infinite-dimensional range has a list of positive singular values. -/
theorem exists_singularList [CompleteSpace E] [CompleteSpace F] {G : Submodule ℝ (E × F)} (hG : IsClosed (G : Set (E × F)))
    (h0 : ∀ g, ((0 : E), g) ∈ G → g = 0) (hc : CompactDomain G)
    (hinf : ¬ FiniteDimensional ℝ (G.map (LinearMap.snd ℝ E F))) : ∃ σ, IsSingularList G σ := by
  obtain ⟨R, hR⟩ := exists_resolvent_aux hG
  have hRc : IsCompactOperator R := hc.isCompactOperator (M := 1) fun h => by
    obtain ⟨g, hg, -, h1, h2⟩ := hR.bound h
    exact ⟨g, hg, by rwa [one_mul], by rwa [one_mul]⟩
  obtain ⟨f, μ, hf, hμ, hfμ, hfk, hmax⟩ := exists_greedy h0 hc hinf hR hRc
  have hL : ∀ n, ∃ l, (f n, l) ∈ G ∧ ∀ p ∈ G, inner ℝ p.2 l = ((μ n)⁻¹ - 1) * inner ℝ p.1 (f n) := fun n => by
    obtain ⟨g, hg, hp⟩ := hR (f n)
    refine ⟨(μ n)⁻¹ • g, ?_, fun p hpG => ?_⟩
    · have h1 := G.smul_mem (μ n)⁻¹ hg
      rwa [Prod.smul_mk, hfμ, smul_smul, inv_mul_cancel₀ (hμ n).ne', one_smul] at h1
    · have h1 := hp p hpG
      rw [hfμ, inner_smul_right] at h1
      have h2 : inner ℝ p.2 g = (1 - μ n) * inner ℝ p.1 (f n) := by linarith
      rw [inner_smul_right, h2, ← mul_assoc, mul_sub, inv_mul_cancel₀ (hμ n).ne', mul_one]
  choose l hl hlp using hL
  have hll : ∀ n, ‖l n‖ ^ 2 = (μ n)⁻¹ - 1 := fun n => by
    have h1 := hlp n _ (hl n)
    simpa [hf.1 n] using h1
  have hlpos : ∀ n, 0 < ‖l n‖ := fun n => by
    rw [norm_pos_iff]
    intro hl0
    have h1 := hfk n (f n) (by have := hl n; rwa [hl0] at this)
    rw [real_inner_self_eq_norm_sq, hf.1] at h1
    norm_num at h1
  have hanti : ∀ m n, m ≤ n → μ n ≤ μ m := fun m n hmn => by
    have h1 := hmax m (f n) (hfk n) fun k hk => hf.2 (hk.trans_le hmn).ne
    rwa [hfμ, norm_smul, hf.1, mul_one, mul_one, Real.norm_of_nonneg (hμ n).le] at h1
  have hmono : Monotone fun n => ‖l n‖ := fun m n hmn => by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [hll, hll]
    exact sub_le_sub_right (inv_anti₀ (hμ n) (hanti m n hmn)) 1
  have htop : Tendsto (fun n => ‖l n‖) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone hmono fun B => ?_
    by_contra! hB
    refine hc.not_separated (q := fun n => (f n, l n)) (C := max 1 B) hl (fun n => ?_) fun m n hmn => orthonormal_separated hf hmn
    exact max_le_max (hf.1 n).le (hB n).le
  refine ⟨fun n => ‖l n‖, hmono, hlpos, htop, f, fun n => ‖l n‖⁻¹ • l n, hf, ⟨fun n => ?_, fun m n hmn => ?_⟩, fun n => ?_,
    fun n p hp => ?_, fun p hp hpf => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hlpos n).ne']
  · have h1 := hlp n _ (hl m)
    simp only [hf.2 hmn, mul_zero] at h1
    simp only [inner_smul_left, inner_smul_right, h1, mul_zero]
  · simp only [smul_smul, mul_inv_cancel₀ (hlpos n).ne', one_smul]
    exact hl n
  · have h1 := hlpos n
    rw [inner_smul_right, hlp n p hp, ← hll]
    field_simp
  · have := hc.finiteDimensional_ker
    obtain ⟨k, hk, v, hv, hkv⟩ := (graphKer G).exists_add_mem_mem_orthogonal p.1
    have hk' : (k, (0 : F)) ∈ G := hk
    have hvG : (v, p.2) ∈ G := by
      have h1 := G.sub_mem hp hk'
      have h2 : p - (k, (0 : F)) = (v, p.2) := Prod.ext (by simp [hkv]) (by simp)
      rwa [h2] at h1
    have hvk : ∀ k ∈ graphKer G, inner ℝ k v = 0 := (Submodule.mem_orthogonal _ _).1 hv
    have hvf : ∀ n, inner ℝ (f n) v = 0 := fun n => by
      have h1 := hpf n
      rw [hkv, inner_add_left, hfk n k hk, zero_add] at h1
      rw [real_inner_comm]; exact h1
    have hμ0 : Tendsto μ atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (‖l n‖ ^ 2 + 1)⁻¹) atTop (𝓝 0) :=
        ((tendsto_pow_atTop two_ne_zero).comp htop |>.atTop_add tendsto_const_nhds).inv_tendsto_atTop
      refine h1.congr fun n => ?_
      rw [hll, sub_add_cancel, inv_inv]
    have hRv : R v = 0 := by
      have h1 := ge_of_tendsto' (hμ0.mul_const ‖v‖) fun n => hmax n v hvk fun m _ => hvf m
      rw [zero_mul] at h1
      exact norm_le_zero_iff.1 h1
    obtain ⟨g, hg, hgp⟩ := hR v
    have h2 := hgp _ hvG
    rw [hRv] at hg h2
    simp only [h0 g hg, inner_zero_right, add_zero] at h2
    have h3 := inner_self_eq_zero.1 h2.symm
    rw [h3] at hvG
    exact h0 _ hvG

end HalfStrip

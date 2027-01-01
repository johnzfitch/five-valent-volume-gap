/-
Two branches that meet: the limits of their joint pairs are orthogonal joint pairs.
-/
import Separation.GroBranch

namespace Separation.Gro

open ContinuousLinearMap Module HalfStrip Filter Topology Set Separation.Fam

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
variable {Γ : ℝ → Submodule ℝ (H × H)} {t₀ : ℝ} {X Y : G →L[ℝ] H} {a b w : ℝ → H →L[ℝ] H} {Φ : Type*} [AddCommGroup Φ] [Module ℝ Φ]
variable {ι : Type*} {𝒰 : Ultrafilter ι} {η : ι → ℝ}

lemma tapp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {T : ι → E →L[ℝ] F} {T₀ : E →L[ℝ] F} {x : ι → E} {x₀ : E}
    (hT : Tendsto T l (𝓝 T₀)) (hx : Tendsto x l (𝓝 x₀)) : Tendsto (fun i => T i (x i)) l (𝓝 (T₀ x₀)) :=
  ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := E) (F := F)).continuous.tendsto (T₀, x₀)).comp (hT.prodMk_nhds hx)

/-- Compactness: unit vectors in the kernels converge along an ultrafilter. -/
lemma conv (h : Disp Γ t₀ X Y a b w) (hη : Tendsto η 𝒰 (𝓝 0)) {g : ι → G} (g1 : ∀ i, ‖g i‖ = 1) {θ : ι → ℝ} {θ₀ : ℝ} (hθ : Tendsto θ 𝒰 (𝓝 θ₀)) (h0 : θ₀ ≠ 0)
    (hk : ∀ᶠ i in 𝒰, g i ∈ Pencil.ker (aa X Y (a (η i)) (b (η i)) (w (η i))) (bb X (a (η i))) (θ i)) :
    ∃ g₀, Tendsto g 𝒰 (𝓝 g₀) ∧ ‖g₀‖ = 1 ∧ g₀ ∈ Pencil.ker (aa X Y (a 0) (b 0) (w 0)) (bb X (a 0)) θ₀ := by
  set A := fun η => aa X Y (a η) (b η) (w η) with hA
  set B := fun η => bb X (a η) with hB
  have cA : Tendsto (fun i => A (η i)) 𝒰 (𝓝 (A 0)) := h.anA.continuousAt.tendsto.comp hη
  have cB : Tendsto (fun i => B (η i)) 𝒰 (𝓝 (B 0)) := h.anB.continuousAt.tendsto.comp hη
  have A0 : A 0 = ContinuousLinearMap.id ℝ G := h.A0
  have kB : IsCompactOperator (B 0) := h.cpt.clm_comp (adjoint X ∘L a 0)
  obtain ⟨u, -, hu⟩ := (kB.isCompact_closure_image_closedBall 1).ultrafilter_le_nhds (𝒰.map fun i => B 0 (g i)) (le_principal_iff.2 (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i =>
    subset_closure ⟨g i, by simp [g1 i], rfl⟩)))
  have hu : Tendsto (fun i => B 0 (g i)) 𝒰 (𝓝 u) := hu
  have small : ∀ {D : ℝ → G →L[ℝ] G}, Tendsto (fun i => D (η i)) 𝒰 (𝓝 (D 0)) → Tendsto (fun i => D (η i) (g i) - D 0 (g i)) 𝒰 (𝓝 0) := fun {D} hD => by
    refine squeeze_zero_norm (a := fun i => ‖D (η i) - D 0‖) (fun i => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hD)
    rw [← sub_apply]
    exact (le_opNorm _ _).trans (by rw [g1 i, mul_one])
  have e1 : ∀ᶠ i in 𝒰, g i = (θ i)⁻¹ • (B 0 (g i) + (B (η i) (g i) - B 0 (g i))) - (A (η i) (g i) - A 0 (g i)) := by
    filter_upwards [hk, hθ.eventually_ne h0] with i h1 h2
    have h3 : B (η i) (g i) = θ i • A (η i) (g i) := Pencil.mem_ker.1 h1
    rw [add_sub_cancel, h3, smul_smul, inv_mul_cancel₀ h2, one_smul, sub_sub_cancel, A0]; rfl
  have lim : Tendsto g 𝒰 (𝓝 (θ₀⁻¹ • u)) := by
    have h1 := ((hθ.inv₀ h0).smul (hu.add (small cB))).sub (small cA)
    rw [add_zero, sub_zero] at h1
    exact h1.congr' (e1.mono fun i hi => hi.symm)
  refine ⟨_, lim, tendsto_nhds_unique lim.norm (by simp only [g1]; exact tendsto_const_nhds), Pencil.mem_ker.2 ?_⟩
  have c1 : ∀ {D : ℝ → G →L[ℝ] G}, Tendsto (fun i => D (η i)) 𝒰 (𝓝 (D 0)) → Tendsto (fun i => D (η i) (g i)) 𝒰 (𝓝 (D 0 (θ₀⁻¹ • u))) := fun {D} hD => by
    have := (small hD).add (((D 0).continuous.tendsto _).comp lim)
    simpa using this
  exact tendsto_nhds_unique_of_eventuallyEq (c1 cB) (hθ.smul (c1 cA)) (hk.mono fun i hi => Pencil.mem_ker.1 hi)

/-- The limits of the joint pairs on one branch, in the coordinates. -/
theorem Obs.lim {q : Φ →ₗ[ℝ] H × H} {d : ℝ → Φ → H × H} {σ₀ : ℝ} (h : Obs Γ t₀ X Y a b w q d σ₀) (hη : Tendsto η 𝒰 (𝓝 0)) {s μ : ι → ℝ} (hs : Tendsto s 𝒰 (𝓝 σ₀)) {μ₀ : ℝ}
    (hμ : Tendsto μ 𝒰 (𝓝 μ₀)) (hz : ∀ᶠ i in 𝒰, ∃ z ∈ Jo (Γ (t₀ + η i)) (s i) q (d (η i)) (μ i), z ≠ 0) :
    ∃ (g : ι → G) (g₀ : G), Tendsto g 𝒰 (𝓝 g₀) ∧ ‖g₀‖ = 1 ∧ (X g₀, Y g₀) ∈ Jo (Γ t₀) σ₀ q (d 0) μ₀ ∧
      ∀ᶠ i in 𝒰, g i ∈ Pencil.ker (aa X Y (a (η i)) (b (η i)) (w (η i))) (bb X (a (η i))) (th (s i)) := by
  classical
  have hD := h.disp
  have ct : Tendsto (fun i => th (s i)) 𝒰 (𝓝 (th σ₀)) := by
    have : Continuous th := by unfold th; exact continuous_const.div (by fun_prop) fun x => by positivity
    exact (this.tendsto _).comp hs
  -- a unit vector for each index
  have key : ∀ᶠ i in 𝒰, ∃ g : G, ‖g‖ = 1 ∧ g ∈ Pencil.ker (aa X Y (a (η i)) (b (η i)) (w (η i))) (bb X (a (η i))) (th (s i)) ∧
      ∀ φ, Fn (d (η i) φ) (X g, yy X Y (b (η i)) (w (η i)) g) = μ i * Fn (q φ) (X g, yy X Y (b (η i)) (w (η i)) g) := by
    filter_upwards [hz, hη.eventually h.mov] with i ⟨z, hz, hz0⟩ ⟨U, hU, hF⟩
    obtain ⟨g, hg, g1, g2⟩ := (eg_iff hU (s i) z).1 hz.1
    have g0 : g ≠ 0 := by
      rintro rfl
      rw [map_zero] at g1 g2
      exact hz0 (Prod.ext (U.injective (by rw [← g1]; simp)) (U.injective (by rw [← g2]; simp)))
    refine ⟨‖g‖⁻¹ • g, norm_smul_inv_norm g0, Submodule.smul_mem _ _ hg, fun φ => ?_⟩
    have h1 : (X (‖g‖⁻¹ • g), yy X Y (b (η i)) (w (η i)) (‖g‖⁻¹ • g)) = ‖g‖⁻¹ • (U z.1, U z.2) := by rw [map_smul, map_smul, g1, g2]; rfl
    rw [h1, map_smul, map_smul, (hF φ z).1, (hF φ z).2, hz.2 φ]; simp only [smul_eq_mul]; ring
  obtain ⟨i₀, k₀, hk₀, -⟩ := key.exists
  let g : ι → G := fun i => if hi : ∃ g : G, ‖g‖ = 1 ∧ g ∈ Pencil.ker (aa X Y (a (η i)) (b (η i)) (w (η i))) (bb X (a (η i))) (th (s i)) ∧
      ∀ φ, Fn (d (η i) φ) (X g, yy X Y (b (η i)) (w (η i)) g) = μ i * Fn (q φ) (X g, yy X Y (b (η i)) (w (η i)) g) then hi.choose else k₀
  have gs : ∀ᶠ i in 𝒰, g i ∈ Pencil.ker (aa X Y (a (η i)) (b (η i)) (w (η i))) (bb X (a (η i))) (th (s i)) ∧
      ∀ φ, Fn (d (η i) φ) (X (g i), yy X Y (b (η i)) (w (η i)) (g i)) = μ i * Fn (q φ) (X (g i), yy X Y (b (η i)) (w (η i)) (g i)) := key.mono fun i hi => by
    simp only [g, dite_eq_left hi]; exact hi.choose_spec.2
  have g1 : ∀ i, ‖g i‖ = 1 := fun i => by
    by_cases hi : ∃ g : G, ‖g‖ = 1 ∧ g ∈ Pencil.ker (aa X Y (a (η i)) (b (η i)) (w (η i))) (bb X (a (η i))) (th (s i)) ∧
      ∀ φ, Fn (d (η i) φ) (X g, yy X Y (b (η i)) (w (η i)) g) = μ i * Fn (q φ) (X g, yy X Y (b (η i)) (w (η i)) g)
    · simp only [g, dite_eq_left hi]; exact hi.choose_spec.1
    · simp only [g, dite_eq_right hi]; exact hk₀
  obtain ⟨g₀, l1, l2, l3⟩ := conv hD hη g1 ct (th_pos σ₀).ne' (gs.mono fun i hi => hi.1)
  refine ⟨g, g₀, l1, l2, ⟨?_, fun φ => ?_⟩, gs.mono fun i hi => hi.1⟩
  · obtain ⟨U, hU⟩ := hD.mov.self_of_nhds
    rw [h.disp.a0, h.disp.b0, h.disp.w0] at l3
    have m0 : Moved (Γ t₀) (Γ t₀) X Y (ContinuousLinearEquiv.refl ℝ H) (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) 0 :=
      ⟨hU.inn, hU.mem, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun x y => by simp⟩
    exact (eg_iff m0 σ₀ _).2 ⟨g₀, l3, rfl, by rw [yy_apply]; simp⟩
  · have ly : Tendsto (fun i => yy X Y (b (η i)) (w (η i)) (g i)) 𝒰 (𝓝 (Y g₀)) := by
      have h1 : Tendsto (fun i => yy X Y (b (η i)) (w (η i))) 𝒰 (𝓝 (yy X Y (b 0) (w 0))) := (an_yy hD.anb hD.anw).continuousAt.tendsto.comp hη
      rw [hD.y0] at h1
      exact tapp h1 l1
    have lz : Tendsto (fun i => (X (g i), yy X Y (b (η i)) (w (η i)) (g i))) 𝒰 (𝓝 (X g₀, Y g₀)) := (((X.continuous.tendsto _).comp l1)).prodMk_nhds ly
    have ld : Tendsto (fun i => d (η i) φ) 𝒰 (𝓝 (d 0 φ)) := (h.an φ).continuousAt.tendsto.comp hη
    exact tendsto_nhds_unique_of_eventuallyEq (tapp ((Fn.continuous.tendsto _).comp ld) lz) (hμ.mul (((Fn (q φ)).continuous.tendsto _).comp lz)) (gs.mono fun i hi => hi.2 φ)

/-- **Two branches that meet.** -/
theorem Obs.two {q : Φ →ₗ[ℝ] H × H} {d : ℝ → Φ → H × H} {σ₀ : ℝ} (h : Obs Γ t₀ X Y a b w q d σ₀) (hη : Tendsto η 𝒰 (𝓝 0)) (h0 : 0 < σ₀) {s s' μ μ' : ι → ℝ} (hs : Tendsto s 𝒰 (𝓝 σ₀))
    (hs' : Tendsto s' 𝒰 (𝓝 σ₀)) (hne : ∀ᶠ i in 𝒰, s i ≠ s' i) {μ₀ μ₀' : ℝ} (hμ : Tendsto μ 𝒰 (𝓝 μ₀)) (hμ' : Tendsto μ' 𝒰 (𝓝 μ₀'))
    (hz : ∀ᶠ i in 𝒰, ∃ z ∈ Jo (Γ (t₀ + η i)) (s i) q (d (η i)) (μ i), z ≠ 0) (hz' : ∀ᶠ i in 𝒰, ∃ z ∈ Jo (Γ (t₀ + η i)) (s' i) q (d (η i)) (μ' i), z ≠ 0) :
    ∃ z ∈ Jo (Γ t₀) σ₀ q (d 0) μ₀, ∃ z' ∈ Jo (Γ t₀) σ₀ q (d 0) μ₀', LinearIndependent ℝ ![z, z'] := by
  have hD := h.disp
  obtain ⟨g, g₀, l1, l2, l3, l4⟩ := h.lim hη hs hμ hz
  obtain ⟨k, k₀, m1, m2, m3, m4⟩ := h.lim hη hs' hμ' hz'
  refine ⟨_, l3, _, m3, ?_⟩
  have orth : inner ℝ g₀ k₀ = 0 := by
    have cA : Tendsto (fun i => aa X Y (a (η i)) (b (η i)) (w (η i))) 𝒰 (𝓝 (aa X Y (a 0) (b 0) (w 0))) := hD.anA.continuousAt.tendsto.comp hη
    have h1 : Tendsto (fun i => inner ℝ (aa X Y (a (η i)) (b (η i)) (w (η i)) (g i)) (k i)) 𝒰 (𝓝 (inner ℝ g₀ k₀)) := by
      have h2 := tapp cA l1
      have := Filter.Tendsto.inner (𝕜 := ℝ) h2 m1
      rwa [hD.A0] at this
    refine tendsto_nhds_unique (h1.congr' ?_) tendsto_const_nhds
    filter_upwards [l4, m4, hne, hs.eventually_const_lt h0, hs'.eventually_const_lt h0, hη.eventually hD.symA, hη.eventually hD.symB] with i a1 a2 a3 a4 a5 a6 a7
    have b1 := a7 (g i) (k i)
    rw [Pencil.mem_ker.1 a1, Pencil.mem_ker.1 a2, inner_smul_left, inner_smul_right, ← a6 (g i) (k i)] at b1
    have b2 : (th (s i) - th (s' i)) * inner ℝ (aa X Y (a (η i)) (b (η i)) (w (η i)) (g i)) (k i) = 0 := by rw [sub_mul, sub_eq_zero]; simpa using b1
    refine (mul_eq_zero.1 b2).resolve_left fun h3 => a3 ?_
    have h4 : th (s i) = th (s' i) := sub_eq_zero.1 h3
    unfold th at h4
    rw [div_eq_div_iff (by positivity) (by positivity)] at h4
    exact (pow_left_inj₀ a4.le a5.le two_ne_zero).1 (by linarith)
  rw [LinearIndependent.pair_iff]
  intro r t hrt
  have h1 : X (r • g₀ + t • k₀) = 0 ∧ Y (r • g₀ + t • k₀) = 0 := by
    rw [map_add, map_add, map_smul, map_smul, map_smul, map_smul]; exact Prod.ext_iff.1 hrt
  have h2 : r • g₀ + t • k₀ = 0 := inner_self_eq_zero.1 ((hD.inn _ _).trans (by rw [h1.1, h1.2]; simp))
  have g2 : inner ℝ g₀ g₀ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, l2, one_pow]
  have k2 : inner ℝ k₀ k₀ = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, m2, one_pow]
  have q1 := congrArg (inner ℝ g₀) h2
  have q2 := congrArg (fun v => inner ℝ v k₀) h2
  simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, orth, g2, k2, inner_zero_right, inner_zero_left, conj_trivial] at q1 q2
  constructor <;> linarith

end Separation.Gro

/-
The curves of joint pairs under an analytic displacement: near `σ₀` the joint pairs on a branch `e` with a value `μ` near `μ₀` exist for all lengths near `t₀` if they exist frequently.
-/
import Separation.GroObs

namespace Separation.Gro

open ContinuousLinearMap Module HalfStrip Filter Topology Set Separation.Fam

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
variable {Γ : ℝ → Submodule ℝ (H × H)} {t₀ : ℝ} {X Y : G →L[ℝ] H} {a b w : ℝ → H →L[ℝ] H} {Φ : Type*} [AddCommGroup Φ] [Module ℝ Φ]

/-- The observables: `q φ` are test pairs that the displacement does not move, and `d η φ` the images under the second operator. -/
structure Obs (Γ : ℝ → Submodule ℝ (H × H)) (t₀ : ℝ) (X Y : G →L[ℝ] H) (a b w : ℝ → H →L[ℝ] H) (q : Φ →ₗ[ℝ] H × H) (d : ℝ → Φ → H × H) (σ₀ : ℝ) : Prop where
  disp : Disp Γ t₀ X Y a b w
  mov : ∀ᶠ η in 𝓝 0, ∃ U, Moved (Γ t₀) (Γ (t₀ + η)) X Y U (a η) (b η) (w η) ∧ ∀ φ z, Fn (q φ) (U z.1, U z.2) = Fn (q φ) z ∧ Fn (d η φ) (U z.1, U z.2) = Fn (d η φ) z
  an : ∀ φ, AnalyticAt ℝ (fun η => d η φ) 0
  span : ∀ᶠ η in 𝓝 0, ∀ σ, 0 < σ → FiniteDimensional ℝ (Eg (Γ (t₀ + η)) σ) ∧ (Eg (Γ (t₀ + η)) σ : Set (H × H)) ⊆ Submodule.span ℝ (⋃ μ, Jo (Γ (t₀ + η)) σ q (d η) μ)
  sep : ∀ z ∈ Eg (Γ t₀) σ₀, (∀ φ, Fn (q φ) z = 0) → z = 0

/-- The pair of a vector of the fixed graph. -/
noncomputable def zz (X Y : G →L[ℝ] H) (b w : H →L[ℝ] H) : G →L[ℝ] H × H := X.prod (yy X Y b w)

/-- The facts for one displacement: the coordinates `J`, the operators `Θ`, `M`. -/
structure At {Φ : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (Γ' : Submodule ℝ (H × H)) (q : Φ → H × H) (d' : Φ → H × H) (Θ M : V →L[ℝ] V) (θ₀ ε : ℝ) : Prop where
  comm : ∀ σ, 0 < σ → |th σ - θ₀| < ε → ∀ μ, (∃ z ∈ Jo Γ' σ q d' μ, z ≠ 0) ↔ ∃ u, u ≠ 0 ∧ Θ u = th σ • u ∧ M u = μ • u
  joint : Label.Joint Θ M

/-- One displacement. -/
theorem at_of {Φ : Type*} {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] {Γ₀ Γ' : Submodule ℝ (H × H)} {a' b' w' : H →L[ℝ] H} {U : H ≃L[ℝ] H}
    (hm : Moved Γ₀ Γ' X Y U a' b' w') {q d' : Φ → H × H} (hU : ∀ φ z, Fn (q φ) (U z.1, U z.2) = Fn (q φ) z ∧ Fn (d' φ) (U z.1, U z.2) = Fn (d' φ) z)
    (hs : ∀ σ, 0 < σ → (Eg Γ' σ : Set (H × H)) ⊆ Submodule.span ℝ (⋃ μ, Jo Γ' σ q d' μ)) {J : V →L[ℝ] G} (hJ : Function.Injective J) {Θ M : V →L[ℝ] V} {θ₀ ε : ℝ}
    (hΘ : ⨆ κ : ℝ, End.eigenspace (Θ : V →ₗ[ℝ] V) κ = ⊤) (hκ : ∀ u, u ≠ 0 → ∀ θ, Θ u = θ • u → |θ - θ₀| < ε)
    (hk : ∀ θ, |θ - θ₀| < ε → ∀ g, g ∈ Pencil.ker (aa X Y a' b' w') (bb X a') θ ↔ ∃ u, Θ u = θ • u ∧ J u = g) (hε : ∀ θ, |θ - θ₀| < ε → 0 < θ ∧ θ < 1)
    (e : ι → V) (φ : ι → Φ) (hC : Function.Injective (rd e (zz X Y b' w' ∘L J) fun j => q (φ j)))
    (hM : ∀ u, rd e (zz X Y b' w' ∘L J) (fun j => q (φ j)) (M u) = rd e (zz X Y b' w' ∘L J) (fun j => d' (φ j)) u) : At Γ' q d' Θ M θ₀ ε := by
  -- the pair of `u` in the moved graph
  let ζ : V →ₗ[ℝ] H × H := ((U.symm.toLinearMap ∘ₗ X.toLinearMap).prod (U.symm.toLinearMap ∘ₗ (yy X Y b' w').toLinearMap)) ∘ₗ J.toLinearMap
  have ζ1 : ∀ u, U (ζ u).1 = X (J u) ∧ U (ζ u).2 = yy X Y b' w' (J u) := fun u => ⟨U.apply_symm_apply _, U.apply_symm_apply _⟩
  have ζF : ∀ φ u, Fn (q φ) (zz X Y b' w' (J u)) = Fn (q φ) (ζ u) ∧ Fn (d' φ) (zz X Y b' w' (J u)) = Fn (d' φ) (ζ u) := fun φ u => by
    have := hU φ (ζ u)
    rw [(ζ1 u).1, (ζ1 u).2] at this
    exact this
  have ζi : Function.Injective ζ := (injective_iff_map_eq_zero ζ).2 fun u hu => by
    obtain ⟨h1, h2⟩ := ζ1 u
    rw [hu] at h1 h2
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero] at h1 h2
    have h3 : Y (J u) = 0 := by
      rw [yy_apply, ← h1, map_zero, add_zero] at h2
      rw [← hm.ab (Y (J u)), ← h2, map_zero]
    have h4 : J u = 0 := inner_self_eq_zero.1 ((hm.inn _ _).trans (by rw [h3, ← h1]; simp))
    exact hJ (by rw [h4, map_zero])
  have eg : ∀ σ, |th σ - θ₀| < ε → ∀ z, z ∈ Eg Γ' σ ↔ ∃ u, Θ u = th σ • u ∧ ζ u = z := fun σ hσ z => by
    rw [eg_iff hm]
    constructor
    · rintro ⟨g, hg, g1, g2⟩
      obtain ⟨u, hu, rfl⟩ := (hk _ hσ g).1 hg
      refine ⟨u, hu, Prod.ext (U.injective ?_) (U.injective ?_)⟩
      · rw [(ζ1 u).1, g1]
      · rw [(ζ1 u).2, g2]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨J u, (hk _ hσ _).2 ⟨u, hu, rfl⟩, (ζ1 u).1.symm, (ζ1 u).2.symm⟩
  have mu : ∀ σ μ u, ζ u ∈ Jo Γ' σ q d' μ → M u = μ • u := fun σ μ u hu => hC (by
    rw [hM, map_smul, rd_apply, rd_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    congr 1
    show Fn (d' (φ j)) (zz X Y b' w' (J u)) = μ * Fn (q (φ j)) (zz X Y b' w' (J u))
    rw [(ζF _ u).1, (ζF _ u).2]; exact hu.2 _)
  -- every eigenvector of `Θ` is a sum of joint ones
  have dec : ∀ σ, 0 < σ → |th σ - θ₀| < ε → ∀ u, Θ u = th σ • u → u ∈ Submodule.span ℝ {s | Θ s = th σ • s ∧ ∃ μ, ζ s ∈ Jo Γ' σ q d' μ} := fun σ h0 hσ u hu => by
    have h1 := hs σ h0 ((eg σ hσ (ζ u)).2 ⟨u, hu, rfl⟩)
    have h2 : (⋃ μ, Jo Γ' σ q d' μ) ⊆ ζ '' {s | Θ s = th σ • s ∧ ∃ μ, ζ s ∈ Jo Γ' σ q d' μ} := fun z hz => by
      obtain ⟨μ, hμ⟩ := mem_iUnion.1 hz
      obtain ⟨s, hs1, rfl⟩ := (eg σ hσ z).1 hμ.1
      exact ⟨s, ⟨hs1, μ, hμ⟩, rfl⟩
    have h3 := Submodule.span_mono (R := ℝ) h2 h1
    rw [Submodule.span_image] at h3
    obtain ⟨s, hs1, hs2⟩ := h3
    rwa [← ζi hs2]
  refine ⟨fun σ h0 hσ μ => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨z, hz, hz0⟩
    obtain ⟨u, hu, rfl⟩ := (eg σ hσ z).1 hz.1
    exact ⟨u, fun h => hz0 (by rw [h, map_zero]), hu, mu σ μ u hz⟩
  · rintro ⟨u, hu0, hu, hμ⟩
    obtain ⟨s, ⟨-, κ, hs2⟩, hs0, hs3⟩ := pick_eig (M := (M : V →ₗ[ℝ] V)) (fun s hs => by
      obtain ⟨-, κ, h⟩ := hs
      exact ⟨κ, mu σ κ s h⟩) (dec σ h0 hσ u hu) hu0 hμ
    have h1 : κ • s = μ • s := (mu σ κ s hs2).symm.trans hs3
    have h2 : κ = μ := smul_left_injective ℝ hs0 h1
    exact ⟨ζ s, h2 ▸ hs2, fun h => hs0 (ζi (by rw [h, map_zero]))⟩
  · refine eq_top_iff.2 (hΘ ▸ iSup_le fun κ u hu => ?_)
    have hu : Θ u = κ • u := End.mem_eigenspace_iff.1 hu
    by_cases hu0 : u = 0
    · rw [hu0]; exact Submodule.zero_mem _
    · have h1 := hκ u hu0 κ hu
      obtain ⟨p0, p1⟩ := hε κ h1
      have h2 : 0 < si κ := Real.sqrt_pos.2 (by rw [sub_pos, lt_div_iff₀ p0]; linarith)
      have h3 : κ = th (si κ) := (si_iff p0 p1 h2).1 rfl
      rw [h3] at hu h1
      refine Submodule.span_mono ?_ (dec _ h2 h1 u hu)
      rintro s ⟨hs1, μ, hs2⟩
      exact ⟨_, μ, hs1, mu _ μ s hs2⟩

lemma inv_near {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {C : ℝ → R} (Ca : AnalyticAt ℝ C 0) (C0 : C 0 = 1) :
    AnalyticAt ℝ (fun η => Ring.inverse (C η)) 0 ∧ ∀ᶠ η in 𝓝 0, IsUnit (C η) := by
  constructor
  · have c1 : AnalyticAt ℝ Ring.inverse (C 0) := by
      rw [C0]; exact (contDiffAt_ringInverse (n := (⊤ : WithTop ℕ∞)) ℝ (1 : Rˣ)).analyticAt
    exact c1.comp_of_eq Ca rfl
  · refine Ca.continuousAt.eventually ?_
    rw [C0]; exact Units.nhds (1 : Rˣ)

/-- **The label on a branch.** -/
theorem Obs.cross {q : Φ →ₗ[ℝ] H × H} {d : ℝ → Φ → H × H} {σ₀ : ℝ} (h : Obs Γ t₀ X Y a b w q d σ₀) (h0 : 0 < σ₀) {e : ℝ → ℝ} (he : AnalyticAt ℝ e 0) (e0 : e 0 = σ₀) :
    (∀ μ₀, (∀ δ > 0, ∃ᶠ η in 𝓝[≠] 0, ∃ μ, |μ - μ₀| < δ ∧ ∃ z ∈ Jo (Γ (t₀ + η)) (e η) q (d η) μ, z ≠ 0) →
      ∀ δ > 0, ∀ᶠ η in 𝓝[≠] 0, ∃ μ, |μ - μ₀| < δ ∧ ∃ z ∈ Jo (Γ (t₀ + η)) (e η) q (d η) μ, z ≠ 0) ∧
      ∃ B : ℝ, ∀ᶠ η in 𝓝 0, ∀ μ, (∃ z ∈ Jo (Γ (t₀ + η)) (e η) q (d η) μ, z ≠ 0) → |μ| ≤ B := by
  have hD := h.disp
  have p0 := th_pos σ₀
  have p1 := th_lt h0
  set ε₁ := min (th σ₀) (1 - th σ₀) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min p0 (by linarith)
  have rng : ∀ θ, |θ - th σ₀| < ε₁ → 0 < θ ∧ θ < 1 := fun θ hθ => by
    obtain ⟨a1, a2⟩ := abs_lt.1 hθ
    exact ⟨by linarith [min_le_left (th σ₀) (1 - th σ₀)], by linarith [min_le_right (th σ₀) (1 - th σ₀)]⟩
  have hfin : ∀ᶠ η in 𝓝 0, ∀ θ, |θ - th σ₀| < ε₁ → FiniteDimensional ℝ (Pencil.ker (aa X Y (a η) (b η) (w η)) (bb X (a η)) θ) := by
    filter_upwards [h.mov, h.span] with η ⟨U, hm, _⟩ hs θ hθ
    obtain ⟨c0, c1⟩ := rng θ hθ
    have c2 : 0 < si θ := Real.sqrt_pos.2 (by rw [sub_pos, lt_div_iff₀ c0]; linarith)
    have c3 : θ = th (si θ) := (si_iff c0 c1 c2).1 rfl
    have := (hs _ c2).1
    let T : G →ₗ[ℝ] H × H := (U.symm.toLinearMap ∘ₗ X.toLinearMap).prod (U.symm.toLinearMap ∘ₗ (yy X Y (b η) (w η)).toLinearMap)
    refine FiniteDimensional.of_injective ((T.domRestrict (Pencil.ker (aa X Y (a η) (b η) (w η)) (bb X (a η)) θ)).codRestrict (Eg (Γ (t₀ + η)) (si θ)) fun g =>
      (eg_iff hm _ _).2 ⟨g, by rw [← c3]; exact g.2, (U.apply_symm_apply _).symm, (U.apply_symm_apply _).symm⟩) fun g g' hg => ?_
    have c4 : T (g - g' : G) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hg
    obtain ⟨c5, c6⟩ := Prod.ext_iff.1 c4
    have c5 : X (g - g' : G) = 0 := (map_eq_zero_iff U.symm U.symm.injective).1 c5
    have c6 : yy X Y (b η) (w η) (g - g' : G) = 0 := (map_eq_zero_iff U.symm U.symm.injective).1 c6
    have c7 : Y (g - g' : G) = 0 := by
      rw [yy_apply, c5, map_zero, add_zero] at c6
      rw [← hm.ab (Y _), c6, map_zero]
    exact Subtype.ext (sub_eq_zero.1 (inner_self_eq_zero.1 ((hm.inn _ _).trans (by rw [c5, c7]; simp))))
  have := (hD.iso p0.ne').fin
  set V := Pencil.ker (aa X Y (a 0) (b 0) (w 0)) (bb X (a 0)) (th σ₀) with hV
  obtain ⟨J, Θ, Ja, Θa, J0, ε, hε, hεle, hco⟩ := coords hD.anA hD.anB hD.symA hD.symB (hD.iso p0.ne') hD.A0 hε₁0 hfin
  -- the test pairs of a dual basis
  let bs := Module.finBasis ℝ V
  let L : Φ →ₗ[ℝ] Dual ℝ V := LinearMap.mk₂ ℝ (fun φ (u : V) => Fn (q φ) (X (u : G), Y (u : G))) (fun φ ψ u => by simp) (fun c φ u => by simp) (fun φ u v => by
    rw [← map_add]; congr 1; exact Prod.ext (map_add X _ _) (map_add Y _ _)) fun c φ u => by
      rw [← map_smul]; congr 1; exact Prod.ext (map_smul X _ _) (map_smul Y _ _)
  have Ls : Function.Surjective L := dual_all L fun u hu => by
    obtain ⟨U, hm, hU⟩ := h.mov.self_of_nhds
    rw [add_zero] at hm
    have c1 : (U.symm (X (u : G)), U.symm (Y (u : G))) ∈ Eg (Γ t₀) σ₀ := (eg_iff hm _ _).2 ⟨u, u.2, (U.apply_symm_apply _).symm, by rw [hD.y0]; exact (U.apply_symm_apply _).symm⟩
    have c2 := h.sep _ c1 fun φ => by
      rw [← (hU φ _).1]; dsimp only
      rw [U.apply_symm_apply, U.apply_symm_apply]; exact hu φ
    obtain ⟨c5, c6⟩ := Prod.ext_iff.1 c2
    have c5 : X (u : G) = 0 := (map_eq_zero_iff U.symm U.symm.injective).1 c5
    have c6 : Y (u : G) = 0 := (map_eq_zero_iff U.symm U.symm.injective).1 c6
    exact Subtype.ext (inner_self_eq_zero.1 ((hm.inn _ _).trans (by rw [c5, c6]; simp)))
  choose φ hφ using fun j => Ls (bs.coord j)
  let Z : ℝ → V →L[ℝ] H × H := fun η => (zz X Y (b η) (w η)) ∘L J η
  have Za : AnalyticAt ℝ Z 0 := by
    have c1 : AnalyticAt ℝ (fun η => yy X Y (b η) (w η)) 0 := an_yy hD.anb hD.anw
    have c2 : AnalyticAt ℝ (fun η => zz X Y (b η) (w η)) 0 := by
      have : (fun η => zz X Y (b η) (w η)) = fun η => ContinuousLinearMap.inl ℝ H H ∘L X + ContinuousLinearMap.inr ℝ H H ∘L yy X Y (b η) (w η) := by
        funext η; ext g <;> simp [zz]
      rw [this]
      exact analyticAt_const.add (an_comp analyticAt_const c1)
    exact an_comp c2 Ja
  let C : ℝ → V →L[ℝ] V := fun η => rd bs (Z η) fun j => q (φ j)
  let A : ℝ → V →L[ℝ] V := fun η => rd bs (Z η) fun j => d η (φ j)
  have Ca : AnalyticAt ℝ C 0 := rd_an bs Za fun j => analyticAt_const
  have Aa : AnalyticAt ℝ A 0 := rd_an bs Za fun j => h.an (φ j)
  have C0 : C 0 = 1 := by
    ext1 u
    show rd bs (Z 0) (fun j => q (φ j)) u = u
    rw [rd_apply]
    conv_rhs => rw [← bs.sum_repr u]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have c1 : Z 0 u = (X (u : G), Y (u : G)) := by
      show (X (J 0 u), yy X Y (b 0) (w 0) (J 0 u)) = _
      rw [J0, hD.y0]; rfl
    rw [c1]
    exact LinearMap.congr_fun (hφ j) u
  obtain ⟨inv, units⟩ := inv_near (R := V →L[ℝ] V) (C := C) Ca (C0.trans rfl)
  let M : ℝ → V →L[ℝ] V := fun η => Ring.inverse (C η) ∘L A η
  have Ma : AnalyticAt ℝ M 0 := an_comp inv Aa
  have hAt : ∀ᶠ η in 𝓝 0, At (Γ (t₀ + η)) q (d η) (Θ η) (M η) (th σ₀) ε := by
    filter_upwards [hco, units, h.mov, h.span] with η ⟨c1, c2, c3, c4⟩ c5 ⟨U, hm, hU⟩ hs
    have c6 := Ring.mul_inverse_cancel _ c5
    have c7 := Ring.inverse_mul_cancel _ c5
    refine at_of hm hU (fun σ hσ => (hs σ hσ).2) c1 c2 c3 c4 (fun θ hθ => rng θ (hθ.trans_le hεle)) bs φ (fun u v huv => ?_) fun u => ?_
    · have huv : C η u = C η v := huv
      have := congrArg (fun v => Ring.inverse (C η) v) huv
      have c8 : ∀ u, Ring.inverse (C η) (C η u) = u := fun u => DFunLike.congr_fun c7 u
      rwa [c8, c8] at this
    · exact DFunLike.congr_fun c6 (A η u)
  have thc : AnalyticAt ℝ (fun η => th (e η)) 0 := by
    unfold th
    exact analyticAt_const.div (analyticAt_const.add (he.pow 2)) (by positivity)
  have near : ∀ᶠ η in 𝓝 0, 0 < e η ∧ |th (e η) - th σ₀| < ε := by
    refine (he.continuousAt.eventually_const_lt (by rw [e0]; exact h0)).and ?_
    have := Metric.continuousAt_iff'.1 thc.continuousAt ε hε
    simpa only [Real.dist_eq, e0] using this
  have tr : ∀ μ₀ δ, ∀ᶠ η in 𝓝 0, (∃ μ, |μ - μ₀| < δ ∧ ∃ z ∈ Jo (Γ (t₀ + η)) (e η) q (d η) μ, z ≠ 0) ↔ Label.Has (Θ η) (M η) (th (e η)) μ₀ δ := fun μ₀ δ => by
    filter_upwards [hAt, near] with η c1 c2
    constructor
    · rintro ⟨μ, hμ, hz⟩
      obtain ⟨u, hu0, hu1, hu2⟩ := (c1.comm _ c2.1 c2.2 μ).1 hz
      exact ⟨u, hu0, hu1, μ, hμ, hu2⟩
    · rintro ⟨u, hu0, hu1, μ, hμ, hu2⟩
      exact ⟨μ, hμ, (c1.comm _ c2.1 c2.2 μ).2 ⟨u, hu0, hu1, hu2⟩⟩
  refine ⟨fun μ₀ hf δ hδ => ?_, ‖M 0‖ + 1, ?_⟩
  · have c1 := Label.label Θa Ma thc (hAt.mono fun η c => c.joint) μ₀ (fun δ hδ => ((hf δ hδ).and_eventually ((tr μ₀ δ).filter_mono nhdsWithin_le_nhds)).mono fun η c => c.2.1 c.1) δ hδ
    filter_upwards [c1, (tr μ₀ δ).filter_mono nhdsWithin_le_nhds] with η c2 c3 using c3.2 c2
  · have c1 : ∀ᶠ η in 𝓝 0, ‖M η‖ < ‖M 0‖ + 1 := by
      filter_upwards [Metric.continuousAt_iff'.1 Ma.continuousAt 1 one_pos] with η c
      rw [dist_eq_norm] at c
      linarith [norm_le_norm_add_norm_sub' (M η) (M 0)]
    filter_upwards [hAt, near, c1] with η c2 c3 c4 μ hz
    obtain ⟨u, hu0, -, hu2⟩ := (c2.comm _ c3.1 c3.2 μ).1 hz
    have c5 := (M η).le_opNorm u
    rw [hu2, norm_smul, Real.norm_eq_abs] at c5
    exact (le_of_mul_le_mul_right c5 (norm_pos_iff.2 hu0)).trans c4.le

end Separation.Gro

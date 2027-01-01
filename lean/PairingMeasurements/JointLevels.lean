/-
"What the Three Pairings Measure" (`digammas.tex`), the levels of the three operators `D_i` in a sector (`first_levels`): the change of the order of the outer spins carries them to
the first operator. The dimension of a sector tends to infinity (`sector_dim`).
-/
import PairingMeasurements.JointDefs
import PairingMeasurements.JointLow
import PairingMeasurements.SpecBox
import PairingMeasurements.SpecSector
import PairingMeasurements.StateOrdK
import PairingMeasurements.StateTurnC
import ThreePairings.WaveOrder

namespace PairingMeasurements.JointP

open Matrix Finset Module VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave Filter Topology PairingMeasurements.StateTurn PairingMeasurements.StateSite

variable {S : ℕ} {d : Fin 4 → ℕ}

lemma mem_sector {a : Fin 5 → ℕ} {H : ℤ} {v : EuclideanSpace ℂ (SpinIndex a)} : v ∈ sectorSpace a H ↔ v ∈ invariantSpace a ∧ act (sector a H) v = v := by
  unfold sectorSpace
  rw [Submodule.mem_inf, LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero, eq_comm (a := toEuclideanLin 1 v), Matrix.toLpLin_one]
  rfl

lemma scalar_log (a : Fin 5 → ℕ) (I K : Fin 5) (f : ℝ → ℂ) : IsScalar a (logFun a I K f) := isScalar_pairFun I K _

lemma scalar_sign (a : Fin 5 → ℕ) (I K : Fin 5) : IsScalar a (signOp a I K) := isScalar_pairFun I K _

lemma scalar_X (a : Fin 5 → ℕ) (k : Fin 3) (f : ℝ → ℂ) : IsScalar a (funX a k f) := by
  have h1 : IsScalar a (logFun a 1 2 f) := scalar_log a 1 2 f
  have h2 : IsScalar a (signOp a 2 3 * logFun a 1 3 f * signOp a 2 3) := ((scalar_sign a 2 3).mul (scalar_log a 1 3 f)).mul (scalar_sign a 2 3)
  match k with
  | 0 => exact h1
  | 1 => exact h1
  | 2 => exact h2

lemma scalar_Y (a : Fin 5 → ℕ) (L : ℝ) (k : Fin 3) (f : ℝ → ℂ) : IsScalar a (funY a L k f) := by
  have h1 : IsScalar a (logFun a 2 3 fun x => f (x - L)) := scalar_log a 2 3 _
  have h2 : IsScalar a (signOp a 1 2 * logFun a 1 3 (fun x => f (x - L)) * signOp a 1 2) := ((scalar_sign a 1 2).mul (scalar_log a 1 3 _)).mul (scalar_sign a 1 2)
  match k with
  | 0 => exact h1
  | 1 => exact h2
  | 2 => exact h1

lemma scalar_D (a : Fin 5 → ℕ) (L : ℝ) (k : Fin 3) : IsScalar a (opD a L k) := (scalar_X a k _).add (scalar_Y a L k _)

lemma D_mem {a : Fin 5 → ℕ} (L : ℝ) (k : Fin 3) {H : ℤ} {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ sectorSpace a H) : act (opD a L k) v ∈ sectorSpace a H := by
  obtain ⟨h1, h2⟩ := mem_sector.1 hv
  exact mem_sector.2 ⟨(scalar_D a L k).mem h1, by rw [← Ordered.act_move (Ordered.opD_comm L k H), h2]⟩

lemma ex_mem {a a' : Fin 5 → ℕ} {k : Fin 3} {U} (h : Ex a a' k U) {H : ℤ} {v} (hv : v ∈ sectorSpace a H) : U v ∈ sectorSpace a' H := by
  obtain ⟨h1, h2⟩ := mem_sector.1 hv
  exact mem_sector.2 ⟨h.inv v h1, (h.sec H v).trans (congrArg U h2)⟩

lemma ex_dim {a a' : Fin 5 → ℕ} {k : Fin 3} {U} (h : Ex a a' k U) (H : ℤ) : finrank ℂ (sectorSpace a H) ≤ finrank ℂ (sectorSpace a' H) := by
  have hinj : Function.Injective U := (⟨U, h.norm⟩ : EuclideanSpace ℂ (SpinIndex a) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex a')).injective
  rw [(Submodule.equivMapOfInjective U hinj (sectorSpace a H)).finrank_eq]
  exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 fun v hv => ex_mem h hv)

/-- The levels of one pairing from those of the first pairing of another order. -/
lemma ex_lowest {d' : Fin 4 → ℕ} {k : Fin 3} {b : ℕ} (h : ∃ U, Ex (spins S d b) (spins S d' b) k U) (h' : ∃ U, Ex (spins S d' b) (spins S d b) k U) (L : ℝ) (H : ℤ) (s : ℕ) :
    lowest (toEuclideanLin (opD (spins S d b) L k)) (sectorSpace (spins S d b) H) s = lowest (toEuclideanLin (opD (spins S d' b) L 0)) (sectorSpace (spins S d' b) H) s := by
  obtain ⟨U, hU⟩ := h
  obtain ⟨U', hU'⟩ := h'
  have hinj : Function.Injective U := (⟨U, hU.norm⟩ : EuclideanSpace ℂ (SpinIndex (spins S d b)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S d' b))).injective
  have hm : (sectorSpace (spins S d b) H).map U = sectorSpace (spins S d' b) H := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 fun v hv => ex_mem hU hv) ?_
    rw [← (Submodule.equivMapOfInjective U hinj (sectorSpace (spins S d b) H)).finrank_eq]
    exact ex_dim hU' H
  refine (lowest_iso hU.norm hm (fun v _ => ?_) s).symm
  unfold opD; rw [Form.act_add, Form.act_add, map_add, hU.ex, hU.wy]

lemma spins_back (σ : Equiv.Perm (Fin 4)) (hσ : ∀ x, σ (σ x) = x) (b : ℕ) : spins S d b = spins S (d ∘ σ) b ∘ extPerm σ := by
  rw [← spins_comp]; congr 1; funext x; exact (congrArg d (hσ x)).symm

/-- **The first levels** of the three operators in every sector. -/
theorem first_levels (_hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k : Fin 3) (s : ℕ) :
    Tendsto (fun b => bigL d b ^ 2 * (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s - tau d k H)) atTop
      (𝓝 (Real.pi ^ 2 * boxC d k H * (s + 1) ^ 2)) := by
  have key : ∀ (σ : Equiv.Perm (Fin 4)) (k : Fin 3), (∀ x, σ (σ x) = x) → (∀ a : Fin 5 → ℕ, ∃ U, Ex a (a ∘ extPerm σ) k U) → (∀ H, qh (d ∘ σ) 0 H = qh d k H) →
      Tendsto (fun b => bigL d b ^ 2 * (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s - tau d k H)) atTop
        (𝓝 (Real.pi ^ 2 * boxC d k H * (s + 1) ^ 2)) := fun σ k hσ hU hq => by
    have h := Spec.box (S := S) (d := d ∘ σ) (even_comp σ hd) hH s
    have e1 : tau (d ∘ σ) 0 H = tau d k H := by unfold tau; rw [hq]
    rw [e1, hq] at h
    refine h.congr fun b => ?_
    have e2 : bigL (d ∘ σ) b = bigL d b := congrArg Real.log (bigM_comp d σ b)
    rw [e2, ← ex_lowest (d := d) (d' := d ∘ σ) (k := k) (by rw [spins_comp]; exact hU _) (by
      have h1 := hU (spins S (d ∘ σ) b)
      rwa [← spins_back σ hσ] at h1)]
  match k with
  | 0 => exact Spec.box hd hH s
  | 1 => exact key (Equiv.swap 0 1) 1 (by decide) exists_ex_one (fun H => by
      have : PairingMeasurements.kap (d ∘ Equiv.swap 0 1) 0 = PairingMeasurements.kap d 1 := rfl
      unfold qh; rw [this])
  | 2 => exact key (Equiv.swap 1 2) 2 (by decide) exists_ex_two (fun H => by
      have : PairingMeasurements.kap (d ∘ Equiv.swap 1 2) 0 = PairingMeasurements.kap d 2 := rfl
      unfold qh; rw [this])

/-- The dimension of a sector is large. -/
theorem sector_dim (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (N : ℕ) : ∀ᶠ b in atTop, N ≤ finrank ℂ (sectorSpace (spins S d b) H) := by
  obtain ⟨al, be, Δ, C₀, Ct, -, -, -, -, -, h⟩ := Spec.exists_sec hd hH
  filter_upwards [h N] with b ⟨D, D', P, P', Ξ, _, hn, hi⟩
  have hinj : Function.Injective (Ξ.codRestrict (sectorSpace (spins S d b) H) hi.mem) := fun v w hvw =>
    (⟨Ξ, hi.norm⟩ : EuclideanSpace ℂ (Fin D.n) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S d b))).injective (congrArg Subtype.val hvw)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_euclideanSpace_fin] at this
  exact hn.trans this

end PairingMeasurements.JointP

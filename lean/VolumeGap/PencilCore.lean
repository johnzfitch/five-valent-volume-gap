/-
Helpers for `VolumeGap.Pencil`: the removal of the last leg, for abstract operators. `H` is the space of
four legs, `V` the space of three, `ι v = v ⊗ t₅` and `κ = ι*`. Appendix G, Steps 2 to 7.
-/
import VolumeGap.PencilLadder

namespace VolumeGap

namespace PencilAux

open Finset Module

section Series

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The series as a linear map. -/
noncomputable def serL (P M : Module.End ℂ E) (c : ℝ) (N : ℕ) : Module.End ℂ E :=
  ∑ k ∈ range N, ((chi c k : ℝ) : ℂ) • (M ^ k * P ^ k)

lemma serL_apply (P M : Module.End ℂ E) (c : ℝ) (N : ℕ) (x : E) : serL P M c N x = ser P M c N x := by
  simp [serL, ser, LinearMap.sum_apply]

lemma adj_pow {P M : Module.End ℂ E} (hadj : ∀ x y, inner ℂ (P x) y = inner ℂ x (M y)) (k : ℕ) (x y : E) :
    inner ℂ ((P ^ k) x) y = inner ℂ x ((M ^ k) y) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih => rw [psucc, hadj, ih, ← psucc']

lemma adj_symm {P M : Module.End ℂ E} (hadj : ∀ x y, inner ℂ (P x) y = inner ℂ x (M y)) (x y : E) :
    inner ℂ (M x) y = inner ℂ x (P y) := by
  rw [← inner_conj_symm, ← hadj, inner_conj_symm]

lemma ser_symm {P M : Module.End ℂ E} (hadj : ∀ x y, inner ℂ (P x) y = inner ℂ x (M y)) (c : ℝ) (N : ℕ)
    (x y : E) : inner ℂ (ser P M c N x) y = inner ℂ x (ser P M c N y) := by
  rw [ser, ser, sum_inner, inner_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, adj_pow (adj_symm hadj), adj_pow hadj,
    ← adj_pow hadj, adj_pow hadj]

end Series

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- The operators on three legs and on four legs. -/
structure Core (S n N : ℕ) (Gz Gp Gm uz up um : Module.End ℂ V) (Z P M Uz Up Um D : Module.End ℂ H)
    (ι : V →ₗ[ℂ] H) (κ : H →ₗ[ℂ] V) : Prop where
  hG : Sl2 Gz Gp Gm
  hL : Sl2 Z P M
  adjL : ∀ x y, inner ℂ (P x) y = inner ℂ x (M y)
  adjι : ∀ v h, inner ℂ (ι v) h = inner ℂ v (κ h)
  κι : ∀ v, κ (ι v) = v
  Pι : ∀ v, P (ι v) = ι (Gp v)
  Zι : ∀ v, Z (ι v) = ι (Gz v) + ((n : ℂ) / 2) • ι v
  κZ : ∀ h, κ (Z h) = Gz (κ h) + ((n : ℂ) / 2) • κ h
  κM : ∀ h, κ (M h) = Gm (κ h)
  κUz : ∀ h, κ (Uz h) = uz (κ h)
  κUp : ∀ h, κ (Up h) = up (κ h)
  κinj : ∀ h, P h = 0 → κ h = 0 → h = 0
  Deq : ∀ h, D h = Uz (Z h) + (1 / 2 : ℂ) • (Up (M h) + Um (P h))
  DZ : ∀ h, D (Z h) = Z (D h)
  DP : ∀ h, D (P h) = P (D h)
  DM : ∀ h, D (M h) = M (D h)
  Dsymm : ∀ x y, inner ℂ (D x) y = inner ℂ x (D y)
  Npos : 0 < N
  nil : ∀ v, (Gp ^ N) v = 0

namespace Core

variable {S n N : ℕ} {Gz Gp Gm uz up um : Module.End ℂ V} {Z P M Uz Up Um D : Module.End ℂ H}
    {ι : V →ₗ[ℂ] H} {κ : H →ₗ[ℂ] V}

/-- The vectors of weight `M₀ = (S - n) / 2`. -/
def wt (S n : ℕ) (Gz : Module.End ℂ V) (v : V) : Prop := Gz v = (((S : ℂ) - n) / 2) • v

variable (C : Core S n N Gz Gp Gm uz up um Z P M Uz Up Um D ι κ)

include C

lemma powι (k : ℕ) (v : V) : (P ^ k) (ι v) = ι ((Gp ^ k) v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [psucc, ih, C.Pι, ← psucc]

lemma κpow (k : ℕ) (h : H) : κ ((M ^ k) h) = (Gm ^ k) (κ h) := by
  induction k with
  | zero => simp
  | succ k ih => rw [psucc, C.κM, ih, ← psucc]

lemma κser (c : ℝ) (v : V) : κ (ser P M c N (ι v)) = ser Gp Gm c N v := by
  rw [ser, ser, map_sum]
  exact sum_congr rfl fun k _ => by rw [map_smul, C.κpow, C.powι, C.κι]

lemma wtι {v : V} (hv : wt S n Gz v) : Z (ι v) = ((S : ℂ) / 2) • ι v := by
  rw [C.Zι, hv, map_smul]; module

lemma nilι (v : V) : (P ^ N) (ι v) = 0 := by rw [C.powι, C.nil, map_zero]

/-- `R v = P ι v` is a highest-weight vector of weight `S / 2`. -/
lemma R_mem {v : V} (hv : wt S n Gz v) : P (ser P M (S + 2) N (ι v)) = 0 ∧
    Z (ser P M (S + 2) N (ι v)) = ((S : ℂ) / 2) • ser P M (S + 2) N (ι v) := by
  refine ⟨?_, C.hL.weight_ser _ _ (C.wtι hv)⟩
  rw [C.hL.raise_ser (by positivity) (C.wtι hv) (C.nilι v)]
  push_cast
  rw [show ((S : ℂ) + 2 - 2 * (S / 2) - 2) / (S + 2) = 0 by ring, zero_smul]

/-- `κ (L·U) h = (s U_z + U₊ G₋ / 2) κ h` on highest-weight vectors. -/
lemma κD {h : H} (h1 : P h = 0) (h2 : Z h = ((S : ℂ) / 2) • h) :
    κ (D h) = ((S : ℂ) / 2) • uz (κ h) + (1 / 2 : ℂ) • up (Gm (κ h)) := by
  rw [C.Deq, h1, h2]
  simp only [map_add, map_smul, map_zero, add_zero, C.κUz, C.κUp, C.κM]

lemma D_mem {h : H} (h1 : P h = 0) (h2 : Z h = ((S : ℂ) / 2) • h) :
    P (D h) = 0 ∧ Z (D h) = ((S : ℂ) / 2) • D h := by
  rw [← C.DP, ← C.DZ, h1, h2, map_zero, map_smul]; exact ⟨rfl, rfl⟩

/-- The printed form of `A` agrees with the short form. -/
lemma printed {v : V} (hv : wt S n Gz v) :
    ((S : ℂ) / 2) • uz (ser Gp Gm (S + 2) N v) + (1 / 2 : ℂ) •
        (up (Gm (ser Gp Gm (S + 2) N v)) + um (Gp (ser Gp Gm (S + 2) N v))) -
      (((n : ℂ) / 2) / ((S : ℂ) + 2)) • um (ser Gp Gm (S + 3) N (Gp v)) =
    ((S : ℂ) / 2) • uz (ser Gp Gm (S + 2) N v) + (1 / 2 : ℂ) • up (Gm (ser Gp Gm (S + 2) N v)) := by
  rw [C.hG.raise_ser (by positivity) hv (C.nil v), show (S : ℝ) + 2 + 1 = S + 3 by ring, map_smul]
  push_cast
  have : ((S : ℂ) + 2 - 2 * ((S - n) / 2) - 2) / (S + 2) = n / (S + 2) := by ring
  rw [this]
  module

/-- `⟨v, B w⟩ = ⟨R v, R w⟩`. -/
lemma gram {v w : V} (hw : wt S n Gz w) : inner ℂ v (ser Gp Gm (S + 2) N w) =
    inner ℂ (ser P M (S + 2) N (ι v)) (ser P M (S + 2) N (ι w)) := by
  rw [← C.κser, ← C.adjι, ser_symm C.adjL, ser_fix _ C.Npos (C.R_mem hw).1]

/-- `⟨v, A w⟩ = ⟨R v, (L·U) R w⟩`. -/
lemma form {v w : V} (hw : wt S n Gz w) : inner ℂ v (((S : ℂ) / 2) • uz (ser Gp Gm (S + 2) N w) +
      (1 / 2 : ℂ) • up (Gm (ser Gp Gm (S + 2) N w))) =
    inner ℂ (ser P M (S + 2) N (ι v)) (D (ser P M (S + 2) N (ι w))) := by
  have h := C.R_mem hw
  rw [← C.κser, ← C.κD h.1 h.2, ← C.adjι, ser_symm C.adjL, ser_fix _ C.Npos (C.D_mem h.1 h.2).1]

lemma form_symm {v w : V} (hv : wt S n Gz v) (hw : wt S n Gz w) :
    inner ℂ v (((S : ℂ) / 2) • uz (ser Gp Gm (S + 2) N w) +
      (1 / 2 : ℂ) • up (Gm (ser Gp Gm (S + 2) N w))) =
    inner ℂ (((S : ℂ) / 2) • uz (ser Gp Gm (S + 2) N v) +
      (1 / 2 : ℂ) • up (Gm (ser Gp Gm (S + 2) N v))) w := by
  rw [C.form hw, ← inner_conj_symm _ w, C.form hv, inner_conj_symm, C.Dsymm]

variable [FiniteDimensional ℂ H]

/-- `R` maps the vectors of weight `M₀` onto the highest-weight vectors. -/
lemma R_onto {h : H} (h1 : P h = 0) (h2 : Z h = ((S : ℂ) / 2) • h) :
    ∃ v, wt S n Gz v ∧ ser P M (S + 2) N (ι v) = h := by
  let Vz : Submodule ℂ V := LinearMap.ker (Gz - (((S : ℂ) - n) / 2) • LinearMap.id)
  have hVz : ∀ v, v ∈ Vz ↔ wt S n Gz v := fun v => by simp [Vz, wt, sub_eq_zero]
  obtain ⟨y, hy, z, hz, hyz⟩ := (Vz.map (serL P M (S + 2) N ∘ₗ ι)).exists_add_mem_mem_orthogonal h
  obtain ⟨v, hv, rfl⟩ := hy
  rw [LinearMap.comp_apply, serL_apply] at hyz
  have hv' := (hVz v).1 hv
  obtain ⟨r1, r2⟩ := C.R_mem hv'
  have hz' : z = h - ser P M (S + 2) N (ι v) := by rw [hyz]; abel
  have z1 : P z = 0 := by rw [hz', map_sub, h1, r1, sub_zero]
  have z2 : Z z = ((S : ℂ) / 2) • z := by rw [hz', map_sub, h2, r2, smul_sub]
  have z3 : wt S n Gz (κ z) := by
    have := C.κZ z
    rw [z2, map_smul] at this
    rw [wt, eq_sub_of_add_eq this.symm]; module
  have z4 : inner ℂ (ser P M (S + 2) N (ι (κ z))) z = 0 := by
    have := (Submodule.mem_orthogonal _ _).1 hz _ (Submodule.mem_map_of_mem ((hVz _).2 z3))
    rwa [LinearMap.comp_apply, serL_apply] at this
  rw [ser_symm C.adjL, ser_fix _ C.Npos z1, C.adjι, inner_self_eq_zero] at z4
  refine ⟨v, hv', ?_⟩
  rw [hyz, C.κinj z z1 z4, add_zero]

/-- The kernels of the pencil. -/
theorem finrank_pencil [FiniteDimensional ℂ V] (μ : ℂ) {B A : Module.End ℂ V}
    (hB : ∀ v, B v = ser Gp Gm (S + 2) N v)
    (hA : ∀ v, wt S n Gz v → A v = ((S : ℂ) / 2) • uz (ser Gp Gm (S + 2) N v) +
      (1 / 2 : ℂ) • up (Gm (ser Gp Gm (S + 2) N v)))
    {Vz : Submodule ℂ V} (hVz : ∀ v, v ∈ Vz ↔ wt S n Gz v)
    {Hz : Submodule ℂ H} (hHz : ∀ h, h ∈ Hz ↔ P h = 0 ∧ Z h = ((S : ℂ) / 2) • h ∧ D h = -(μ • h)) :
    finrank ℂ ↥(Vz ⊓ LinearMap.ker (A + μ • B)) =
      finrank ℂ ↥(Vz ⊓ LinearMap.ker B) + finrank ℂ ↥Hz := by
  have k1 : ∀ v, wt S n Gz v → (ser P M (S + 2) N (ι v) = 0 ↔ B v = 0) := by
    intro v hv
    rw [hB, ← C.κser]
    exact ⟨fun h => by rw [h, map_zero], C.κinj _ (C.R_mem hv).1⟩
  have k2 : ∀ v, wt S n Gz v → (ser P M (S + 2) N (ι v) ∈ Hz ↔ (A + μ • B) v = 0) := by
    intro v hv
    obtain ⟨r1, r2⟩ := C.R_mem hv
    have d := C.D_mem r1 r2
    have e : (A + μ • B) v = κ (D (ser P M (S + 2) N (ι v)) + μ • ser P M (S + 2) N (ι v)) := by
      rw [map_add, map_smul, C.κD r1 r2, C.κser, LinearMap.add_apply, LinearMap.smul_apply, hA v hv, hB]
    rw [e, hHz]
    constructor
    · rintro ⟨-, -, h3⟩; rw [h3, neg_add_cancel, map_zero]
    · intro h
      refine ⟨r1, r2, eq_neg_of_add_eq_zero_left (C.κinj _ ?_ h)⟩
      rw [map_add, map_smul, d.1, r1, smul_zero, add_zero]
  set W := Vz ⊓ LinearMap.ker (A + μ • B)
  set f := (serL P M (S + 2) N ∘ₗ ι).domRestrict W with hf
  have fa : ∀ w : W, f w = ser P M (S + 2) N (ι w) := fun w => by
    rw [hf, LinearMap.domRestrict_apply, LinearMap.comp_apply, serL_apply]
  have e1 : LinearMap.range f = Hz := by
    ext h
    constructor
    · rintro ⟨w, rfl⟩
      rw [fa, k2 _ ((hVz _).1 w.2.1)]
      exact w.2.2
    · intro hh
      obtain ⟨h1, h2, -⟩ := (hHz h).1 hh
      obtain ⟨v, hv, rfl⟩ := C.R_onto h1 h2
      exact ⟨⟨v, (hVz v).2 hv, (k2 v hv).1 hh⟩, fa _⟩
  have e2 : (LinearMap.ker f).map W.subtype = Vz ⊓ LinearMap.ker B := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hv := (hVz _).1 w.2.1
      refine ⟨w.2.1, (k1 _ hv).1 ?_⟩
      rw [← fa]; exact hw
    · rintro ⟨h1, h2⟩
      have hv := (hVz v).1 h1
      have h3 := (k1 v hv).2 h2
      refine ⟨⟨v, h1, (k2 v hv).1 ?_⟩, ?_, rfl⟩
      · rw [h3]; exact Hz.zero_mem
      · change f _ = 0
        rw [fa]; exact h3
  rw [← e2, (Submodule.equivMapOfInjective W.subtype W.injective_subtype _).finrank_eq.symm, ← e1, add_comm]
  exact (LinearMap.finrank_range_add_finrank_ker f).symm

end Core

end PencilAux

end VolumeGap

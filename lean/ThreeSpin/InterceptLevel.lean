/-
Helpers for `ThreeSpin.Intercept`: the eigenvalues of `P_ν K P_ν` by a form on `ran P_ν`; the exchange of the
weights `M` and `-M`; existence and uniqueness of the lists.
-/
import ThreeSpin.InterceptDefs
import ThreeSpin.InterceptCluster

namespace ThreeSpin

open Matrix Finset Module VolumeGap VolumeGap.PencilAux

namespace Icpt

local notation "op" => toEuclideanLin

section Form

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The vectors of `L` that are eigenvectors of the form of `K` on `L`. -/
def formS (K : E →ₗ[ℂ] E) (L : Submodule ℂ E) (x : ℂ) : Submodule ℂ E where
  carrier := {v | v ∈ L ∧ ∀ w ∈ L, inner ℂ w (K v) = x * inner ℂ w v}
  add_mem' := by
    rintro v v' ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨L.add_mem h1 h3, fun w hw => ?_⟩
    rw [map_add, inner_add_right, inner_add_right, h2 w hw, h4 w hw, mul_add]
  zero_mem' := ⟨L.zero_mem, fun w _ => by simp⟩
  smul_mem' := by
    rintro c v ⟨h1, h2⟩
    refine ⟨L.smul_mem c h1, fun w hw => ?_⟩
    rw [map_smul, inner_smul_right, inner_smul_right, h2 w hw]; ring

omit [FiniteDimensional ℂ E] in
lemma mem_formS {K : E →ₗ[ℂ] E} {L : Submodule ℂ E} {x : ℂ} {v : E} :
    v ∈ formS K L x ↔ v ∈ L ∧ ∀ w ∈ L, inner ℂ w (K v) = x * inner ℂ w v := Iff.rfl

lemma formS_eq (K : E →ₗ[ℂ] E) (L : Submodule ℂ E) (x : ℂ) :
    L ⊓ LinearMap.ker (prj L ∘ₗ K ∘ₗ prj L - x • LinearMap.id) = formS K L x := by
  have hP : ∀ v ∈ L, prj L v = v := fun v hv => Submodule.starProjection_eq_self_iff.2 hv
  ext v
  rw [Submodule.mem_inf, mem_formS, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  refine and_congr_right fun hv => ?_
  change prj L (K (prj L v)) = x • v ↔ _
  rw [hP v hv]
  constructor
  · intro h w hw
    have h1 : inner ℂ w (prj L (K v)) = inner ℂ w (K v) := by
      change inner ℂ w (L.starProjection (K v)) = _
      rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hw]
    rw [← h1, h, inner_smul_right]
  · intro h
    change L.starProjection (K v) = x • v
    refine Submodule.eq_starProjection_of_mem_orthogonal (L.smul_mem x hv) ?_
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [inner_sub_right, h w hw, inner_smul_right, sub_self]

omit [FiniteDimensional ℂ E] in
/-- The form on a subspace of a subspace. -/
lemma formS_sub {K : E →ₗ[ℂ] E} (P : Submodule ℂ E) {k : P →ₗ[ℂ] P} (hk : ∀ v, ((k v : P) : E) = K v)
    (L : Submodule ℂ P) (x : ℂ) : finrank ℂ ↥(formS k L x) = finrank ℂ ↥(formS K (L.map P.subtype) x) := by
  have : formS K (L.map P.subtype) x = (formS k L x).map P.subtype := by
    ext v
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, h⟩
      refine ⟨v, ⟨hv, fun w hw => ?_⟩, rfl⟩
      have := h w ⟨w, hw, rfl⟩
      rw [Submodule.coe_inner, Submodule.coe_inner, hk]
      exact this
    · rintro ⟨v, ⟨hv, h⟩, rfl⟩
      refine ⟨⟨v, hv, rfl⟩, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have := h w hw
      rw [Submodule.coe_inner, Submodule.coe_inner, hk] at this
      exact this
  rw [this]
  exact (Submodule.equivMapOfInjective _ P.injective_subtype _).finrank_eq

end Form

variable {a : Fin 3 → ℕ} {M : ℤ} {ν : ℝ}

lemma mem_uzLevel {v : PForm.E a} : v ∈ uzLevel a M ν ↔ v ∈ PForm.V a M ∧ op (uT a 2) v = (ν : ℂ) • v := by
  rw [uzLevel, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, uTot_eq]
  rfl

lemma level_form (x : ℝ) : finrank ℂ ↥(uzLevel a M ν ⊓ LinearMap.ker (levelK a M ν - (x : ℂ) • LinearMap.id)) =
    finrank ℂ ↥(formS (op (tripleProduct a 0 1 2)) (uzLevel a M ν) (x : ℂ)) := by
  rw [← formS_eq]; rfl

/-! ### Lists -/

lemma lists_level {m : ℕ} {κ : Fin m → ℝ} (h : ListsKappa a M ν κ) (x : ℝ) :
    #{i | κ i = x} = finrank ℂ ↥(formS (op (tripleProduct a 0 1 2)) (uzLevel a M ν) (x : ℂ)) := by
  rw [h.2.2 x trivial, level_form]

lemma lists_iff {m : ℕ} {κ : Fin m → ℝ} : ListsKappa a M ν κ ↔ Monotone κ ∧
    ∀ x : ℝ, #{i | κ i = x} = finrank ℂ ↥(formS (op (tripleProduct a 0 1 2)) (uzLevel a M ν) (x : ℂ)) :=
  ⟨fun h => ⟨h.1, lists_level h⟩, fun h => ⟨h.1, fun _ => trivial, fun x _ => by rw [h.2, ← level_form]⟩⟩

/-- The list exists and has the length `dim ran P_ν`. -/
theorem exists_lists (a : Fin 3 → ℕ) (M : ℤ) (ν : ℝ) :
    ∃ κ : Fin (finrank ℂ ↥(uzLevel a M ν)) → ℝ, ListsKappa a M ν κ := by
  have hK : (op (tripleProduct a 0 1 2)).IsSymmetric := fun x y => op_adj' PForm.K_herm x y
  obtain ⟨κ, c, h1, h2, h3⟩ := exists_list (cmp_symm hK (uzLevel a M ν))
  refine ⟨κ, lists_iff.2 ⟨h1, fun x => ?_⟩⟩
  rw [h3, cmp_eigen, formS_eq]

lemma lists_unique {m n : ℕ} {κ : Fin m → ℝ} {κ' : Fin n → ℝ} (h : ListsKappa a M ν κ) (h' : ListsKappa a M ν κ') :
    ∃ e : m = n, ∀ i, κ i = κ' (Fin.cast e i) :=
  list_unique h.1 h'.1 fun x => by rw [lists_level h, lists_level h']

lemma lists_length {m : ℕ} {κ : Fin m → ℝ} (h : ListsKappa a M ν κ) : m = finrank ℂ ↥(uzLevel a M ν) := by
  obtain ⟨κ', h'⟩ := exists_lists a M ν
  exact (lists_unique h h').1

/-! ### The weights `M` and `-M` -/

lemma theta_V {v : PForm.E a} : theta (revAll a) v ∈ PForm.V a (-M) ↔ v ∈ PForm.V a M := by
  have h := theta_op (revAll a) (X := gT a 2) (s := -1) (fun p q => by
    rw [show gT a 2 (revAll a p) (revAll a q) = -1 * gT a 2 p q from ?_]
    · rw [star_mul, show star (gT a 2 p q) = cs 2 * gT a 2 p q from gTot_conj 2 p q]; simp [cs]
    · have : ∀ I, spinOn a I 2 (revAll a p) (revAll a q) = -1 * spinOn a I 2 p q := fun I =>
        congrFun (congrFun (spinOn_rev I 2) p) q
      rw [gT, Matrix.sum_apply, Matrix.sum_apply, mul_sum]
      exact sum_congr rfl fun I _ => this I) v
  rw [PForm.mem_V, PForm.mem_V, ← (theta (revAll a)).injective.eq_iff (a := op (gT a 2) v), h, theta_smul]
  have e : (starRingEnd ℂ) ((M : ℂ) / 2) = -(((-M : ℤ) : ℂ) / 2) := by
    rw [show (M : ℂ) / 2 = ((M / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]; push_cast; ring
  rw [e, neg_one_smul, neg_smul, neg_inj]

lemma uz_theta (v : PForm.E a) : theta (revAll a) (op (uT a 2) v) = op (uT a 2) (theta (revAll a) v) := by
  have h := theta_op (revAll a) (X := uT a 2) (s := 1) (fun p q => by
    have h1 : ∀ I K, crossZ a I K (revAll a p) (revAll a q) = -crossZ a I K p q := fun I K =>
      congrFun (congrFun (crossZ_rev I K) p) q
    change star (crossZ a 0 1 _ _ + crossZ a 0 2 _ _ + crossZ a 1 2 _ _) =
      1 * (crossZ a 0 1 _ _ + crossZ a 0 2 _ _ + crossZ a 1 2 _ _)
    rw [h1, h1, h1, star_add, star_add, star_neg, star_neg, star_neg, crossZ_conj, crossZ_conj, crossZ_conj]
    ring) v
  rw [h, one_smul]

lemma k_theta (v : PForm.E a) : theta (revAll a) (op (tripleProduct a 0 1 2) v) =
    -op (tripleProduct a 0 1 2) (theta (revAll a) v) := by
  have hr : (tripleProduct a 0 1 2).submatrix (revAll a) (revAll a) = tripleProduct a 0 1 2 := by
    have hm : ∀ X Y : Matrix (SpinIndex a) (SpinIndex a) ℂ, (X * Y).submatrix (revAll a) (revAll a) =
        X.submatrix (revAll a) (revAll a) * Y.submatrix (revAll a) (revAll a) := fun X Y =>
      (submatrix_mul_equiv _ _ _ _ _).symm
    have hs : ∀ X Y : Matrix (SpinIndex a) (SpinIndex a) ℂ, (X - Y).submatrix (revAll a) (revAll a) =
        X.submatrix (revAll a) (revAll a) - Y.submatrix (revAll a) (revAll a) := fun X Y => rfl
    have ha : ∀ X Y : Matrix (SpinIndex a) (SpinIndex a) ℂ, (X + Y).submatrix (revAll a) (revAll a) =
        X.submatrix (revAll a) (revAll a) + Y.submatrix (revAll a) (revAll a) := fun X Y => rfl
    simp only [tripleProduct, Fin.sum_univ_three, ha, hm, hs, spinOn_rev]
    simp [rs]
    noncomm_ring
  have h := theta_op (revAll a) (X := tripleProduct a 0 1 2) (s := -1) (fun p q => by
    rw [show tripleProduct a 0 1 2 (revAll a p) (revAll a q) = tripleProduct a 0 1 2 p q from
      congrFun (congrFun hr p) q, tripleProduct_conj]) v
  rw [h, neg_one_smul]

lemma theta_level {v : PForm.E a} : theta (revAll a) v ∈ uzLevel a (-M) ν ↔ v ∈ uzLevel a M ν := by
  rw [mem_uzLevel, mem_uzLevel, theta_V, ← uz_theta,
    ← (theta (revAll a)).injective.eq_iff (a := op (uT a 2) v), theta_smul, Complex.conj_ofReal]

/-- The levels of `P_ν K P_ν` for `M` and `-M` are negatives of each other. -/
theorem level_reverse (x : ℝ) : finrank ℂ ↥(formS (op (tripleProduct a 0 1 2)) (uzLevel a (-M) ν) ((-x : ℝ) : ℂ)) =
    finrank ℂ ↥(formS (op (tripleProduct a 0 1 2)) (uzLevel a M ν) (x : ℂ)) := by
  symm
  refine theta_finrank (revAll a) fun v => ?_
  rw [mem_formS, mem_formS, theta_level]
  refine and_congr_right fun _ => ?_
  rw [(theta (revAll a)).surjective.forall (p := fun w => w ∈ uzLevel a (-M) ν →
    inner ℂ w (op (tripleProduct a 0 1 2) (theta (revAll a) v)) = ((-x : ℝ) : ℂ) * inner ℂ w (theta (revAll a) v))]
  refine forall_congr' fun w => ?_
  rw [theta_level]
  refine imp_congr_right fun _ => ?_
  have h := theta_inner (revAll a) w (op (tripleProduct a 0 1 2) v)
  rw [k_theta, inner_neg_right] at h
  rw [neg_eq_iff_eq_neg.1 h, theta_inner, Complex.ofReal_neg, neg_mul, neg_inj,
    show (x : ℂ) * (starRingEnd ℂ) (inner ℂ w v) = (starRingEnd ℂ) ((x : ℂ) * inner ℂ w v) by
      rw [map_mul, Complex.conj_ofReal]]
  exact (starRingEnd ℂ).injective.eq_iff

lemma lists_reverse {m : ℕ} {κ : Fin m → ℝ} (h : ListsKappa a M ν κ) :
    ListsKappa a (-M) ν fun i => -κ i.rev := by
  refine lists_iff.2 ⟨fun i j hij => neg_le_neg (h.1 (Fin.rev_le_rev.2 hij)), fun x => ?_⟩
  have := level_reverse (a := a) (M := M) (ν := ν) (-x)
  rw [neg_neg] at this
  rw [this, ← lists_level h]
  refine card_equiv Fin.revPerm fun i => ?_
  simp [neg_eq_iff_eq_neg]

end Icpt

end ThreeSpin

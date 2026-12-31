/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Appendix A, "Identities at zero", equation `eq:tower`:
`P N (X₀† N)^j P = 0` for every `j`, with `X₀ = U_z`, `N = K - (1/2)[G², U_z]`, `P` the projection onto `ker X₀` and
`X₀†` the inverse of `X₀` on the orthogonal complement of its kernel, extended by zero.
-/
import ThreeSpin.InterceptZero

namespace ThreeSpin

open Matrix Finset Module VolumeGap VolumeGap.PencilAux Filter Topology

/-! ### Definitions -/

/-- `P`, the orthogonal projection onto the kernel of `X₀ = U_z`. -/
noncomputable def uzKer (a : Fin 3 → ℕ) : End ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  ((LinearMap.ker (toEuclideanLin (uTot a 2))).starProjection :
    EuclideanSpace ℂ (SpinIndex a) →L[ℂ] EuclideanSpace ℂ (SpinIndex a))

/-- `X₀† = (X₀ + P)⁻¹ - P`. By `uzDagger_apply` it is zero on `ker X₀` and the inverse of `X₀` on the orthogonal
complement; by `uzDagger_spec` and `uzDagger_unique` it is the only operator with `X₀† X₀ = 1 - P`, `X₀† P = 0`. -/
noncomputable def uzDagger (a : Fin 3 → ℕ) : End ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  Ring.inverse (toEuclideanLin (uTot a 2) + uzKer a) - uzKer a

namespace Icpt

local notation "op" => toEuclideanLin

section Core

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]

/-- The first step: if the rank of `X + z N` is at most that of `X`, then `P N A P = 0` for every `A` with
`(1 + z D N) A = d`, `d ≠ 0`. -/
lemma tower_step {X N P D A : End ℂ E} (hXP : X * P = 0) (hXD : X * D = 1 - P) (hDX : D * X = 1 - P) {z d : ℂ}
    (hz : z ≠ 0) (hd : d ≠ 0) (hA : (1 + z • (D * N)) * A = d • 1)
    (hr : finrank ℂ (LinearMap.range (X + z • N)) ≤ finrank ℂ (LinearMap.range X)) : P * N * A * P = 0 := by
  have hPX : P * X = 0 := by
    have e : P = 1 - X * D := by rw [hXD]; abel
    calc P * X = X - X * (D * X) := by rw [e]; noncomm_ring
      _ = X * P := by rw [hDX]; noncomm_ring
      _ = 0 := hXP
  set Y := (X + z • N) * A with hY
  have hY1 : Y = d • X + z • (P * N * A) := by
    have e : X + z • N = X * (1 + z • (D * N)) + z • (P * N) := by
      have : X * (1 + z • (D * N)) = X + z • (X * D * N) := by
        rw [mul_add, mul_one, mul_smul_comm, mul_assoc]
      rw [this, hXD, sub_mul, one_mul, smul_sub]; abel
    rw [hY, e, add_mul, mul_assoc, hA, mul_smul_comm, mul_one, smul_mul_assoc]
  have hP2 : P * P = P := by
    have e : P = 1 - D * X := by rw [hDX]; abel
    calc P * P = P - D * (X * P) := by nth_rw 1 [e]; noncomm_ring
      _ = P := by rw [hXP, mul_zero, sub_zero]
  have hY2 : (1 - P) * Y = d • X := by
    rw [hY1, mul_add, mul_smul_comm, mul_smul_comm, sub_mul, hPX, one_mul, sub_zero,
      show (1 - P) * (P * N * A) = 0 by rw [mul_assoc P, ← mul_assoc, sub_mul, hP2, one_mul, sub_self, zero_mul],
      smul_zero, add_zero]
  have h1 : LinearMap.range X ≤ (LinearMap.range Y).map (1 - P) := by
    rintro _ ⟨v, rfl⟩
    refine ⟨Y (d⁻¹ • v), ⟨_, rfl⟩, ?_⟩
    change ((1 - P) * Y) (d⁻¹ • v) = X v
    rw [hY2, LinearMap.smul_apply, map_smul, smul_smul, mul_inv_cancel₀ hd, one_smul]
  have h2 : finrank ℂ (LinearMap.range Y) ≤ finrank ℂ ((LinearMap.range Y).map (1 - P)) :=
    ((Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; exact ⟨A v, rfl⟩ : LinearMap.range Y ≤ _)).trans hr).trans
      (Submodule.finrank_mono h1)
  -- `1 - P` is injective on the range of `Y`
  have h3 : ∀ y ∈ LinearMap.range Y, (1 - P) y = 0 → y = 0 := by
    let f : LinearMap.range Y →ₗ[ℂ] E := (1 - P).domRestrict _
    have hf : finrank ℂ (LinearMap.range f) = finrank ℂ ((LinearMap.range Y).map (1 - P)) := by
      rw [LinearMap.range_domRestrict]
    have := f.finrank_range_add_finrank_ker
    have hk : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    intro y hy h0
    have h : (⟨y, hy⟩ : LinearMap.range Y) ∈ LinearMap.ker f := h0
    rw [hk, Submodule.mem_bot] at h
    exact congrArg Subtype.val h
  ext u
  have h4 : Y (P u) = z • (P * N * A * P) u := by
    rw [hY1]
    change d • (X * P) u + z • (P * N * A * P) u = _
    rw [hXP]; simp
  have h5 : Y (P u) = 0 := h3 _ ⟨_, rfl⟩ (by
    change ((1 - P) * Y * P) u = 0
    rw [hY2, smul_mul_assoc, hXP, smul_zero]; rfl)
  rw [h4] at h5
  exact (smul_eq_zero.1 h5).resolve_left hz

/-- The identities for a pencil `X + z N` whose rank does not exceed that of `X`. -/
theorem tower_core {X N P D : End ℂ E} (hXP : X * P = 0) (hXD : X * D = 1 - P) (hDX : D * X = 1 - P)
    (hr : ∀ z : ℂ, z ≠ 0 → finrank ℂ (LinearMap.range (X + z • N)) ≤ finrank ℂ (LinearMap.range X)) (j : ℕ) :
    P * N * (D * N) ^ j * P = 0 := by
  classical
  let φ := LinearMap.toMatrixAlgEquiv (finBasis ℂ E)
  let B : ℂ → Matrix _ _ ℂ := fun z => 1 + z • φ (D * N)
  have hB : Continuous B := by fun_prop
  -- `φ (P N (D N)^j) adj(1 + z D N) φ P`
  let g : ℕ → ℂ → Matrix (Fin (finrank ℂ E)) (Fin (finrank ℂ E)) ℂ := fun j z =>
    φ (P * N * (D * N) ^ j) * (B z).adjugate * φ P
  have hg : ∀ j, Continuous (g j) := fun j =>
    (continuous_const.matrix_mul hB.matrix_adjugate).matrix_mul continuous_const
  have hrec : ∀ j z, g j z + z • g (j + 1) z = (B z).det • φ (P * N * (D * N) ^ j * P) := by
    intro j z
    have h1 : g j z + z • g (j + 1) z = φ (P * N * (D * N) ^ j) * (B z * (B z).adjugate) * φ P := by
      simp only [g, B, pow_succ, map_mul, add_mul, one_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [h1, mul_adjugate, mul_smul_comm, mul_one, smul_mul_assoc, ← map_mul]
  have hdet : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (B z).det ≠ 0 := by
    refine (hB.matrix_det.continuousAt.eventually_ne ?_).filter_mono nhdsWithin_le_nhds
    simp [B]
  have hne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  -- if `g j` vanishes near zero, so does its limit
  have hlim : ∀ j, (∀ᶠ z in 𝓝[≠] (0 : ℂ), g j z = 0) → φ (P * N * (D * N) ^ j * P) = 0 := by
    intro j h
    have h0 : g j 0 = 0 := tendsto_nhds_unique ((hg j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (h.mono fun z hz => hz.symm))
    have h1 := hrec j 0
    rw [h0, zero_smul, add_zero, show (B 0).det = 1 by simp [B], one_smul] at h1
    exact h1.symm
  have key : ∀ j, ∀ᶠ z in 𝓝[≠] (0 : ℂ), g j z = 0 := by
    intro j
    induction j with
    | zero =>
      filter_upwards [hdet, hne] with z h1 h2
      have hA : (1 + z • (D * N)) * φ.symm (B z).adjugate = (B z).det • 1 := by
        apply φ.injective
        rw [map_mul, AlgEquiv.apply_symm_apply, map_add, map_one, map_smul, map_smul, map_one]
        exact mul_adjugate _
      have h3 := congrArg φ (tower_step hXP hXD hDX h2 h1 hA (hr z h2))
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, map_zero] at h3
      change φ (P * N * (D * N) ^ 0) * _ * _ = 0
      rw [pow_zero, mul_one]
      exact h3
    | succ j ih =>
      filter_upwards [ih, hne] with z h1 h2
      have h3 := hrec j z
      rw [h1, hlim j ih, smul_zero, zero_add] at h3
      exact (smul_eq_zero.1 h3).resolve_left h2
  exact φ.injective ((hlim j (key j)).trans (map_zero φ).symm)

omit [FiniteDimensional ℂ E] in
/-- What commutes with `X` commutes with `P` and with `D`. -/
lemma dagger_comm {X P D G : End ℂ E} (hXP : X * P = 0) (hXD : X * D = 1 - P) (hDX : D * X = 1 - P)
    (hDP : D * P = 0) (hPD : P * D = 0) (hG : G * X = X * G) : G * P = P * G ∧ G * D = D * G := by
  have hPX : P * X = 0 := by
    have e : P = 1 - X * D := by rw [hXD]; abel
    calc P * X = X - X * (D * X) := by rw [e]; noncomm_ring
      _ = X * P := by rw [hDX]; noncomm_ring
      _ = 0 := hXP
  have h1 : (1 - P) * (G * P) = 0 := by
    rw [← hDX, mul_assoc, ← mul_assoc X, ← hG, mul_assoc G, hXP, mul_zero, mul_zero]
  have h2 : P * G * (1 - P) = 0 := by
    rw [← hXD, ← mul_assoc, mul_assoc P, hG, ← mul_assoc, hPX, zero_mul, zero_mul]
  have h3 : G * P = P * G := by
    have e1 : G * P = P * G * P := by
      rw [sub_mul, one_mul, sub_eq_zero] at h1; rw [mul_assoc]; exact h1
    have e2 : P * G = P * G * P := by
      rw [mul_sub, mul_one, sub_eq_zero] at h2; exact h2
    rw [e1, ← e2]
  refine ⟨h3, ?_⟩
  have e1 : D * G * (1 - P) = D * G := by
    rw [mul_sub, mul_one, mul_assoc D G P, h3, ← mul_assoc, hDP, zero_mul, sub_zero]
  have e2 : (1 - P) * (G * D) = G * D := by
    rw [sub_mul, one_mul, ← mul_assoc, ← h3, mul_assoc, hPD, mul_zero, sub_zero]
  calc G * D = D * (X * G) * D := by rw [← mul_assoc, hDX, mul_assoc, e2]
    _ = D * G * (X * D) := by rw [← hG]; noncomm_ring
    _ = D * G := by rw [hXD, e1]

end Core

variable {a : Fin 3 → ℕ} {M : ℤ}

/-! ### `P` and `X₀†` -/

lemma uzKer_mem (v : PForm.E a) : op (uT a 2) (uzKer a v) = 0 := by
  have h : uzKer a v ∈ LinearMap.ker (op (uTot a 2)) := Submodule.starProjection_apply_mem _ _
  rwa [LinearMap.mem_ker, uTot_eq] at h

lemma uzKer_of_mem {v : PForm.E a} (h : op (uT a 2) v = 0) : uzKer a v = v :=
  Submodule.starProjection_eq_self_iff.2 (by rw [LinearMap.mem_ker, uTot_eq]; exact h)

lemma uzKer_symm (v w : PForm.E a) : inner ℂ (uzKer a v) w = inner ℂ v (uzKer a w) :=
  Submodule.inner_starProjection_left_eq_right _ _ _

lemma X_uzKer : op (uT a 2) * uzKer a = 0 := LinearMap.ext uzKer_mem

lemma uzKer_X : uzKer a * op (uT a 2) = 0 := by
  ext1 v
  refine ext_inner_left ℂ fun w => ?_
  change inner ℂ w (uzKer a (op (uT a 2) v)) = inner ℂ w 0
  rw [← uzKer_symm, ← PForm.U_symm, uzKer_mem, inner_zero_left, inner_zero_right]

lemma uzKer_sq : uzKer a * uzKer a = uzKer a := LinearMap.ext fun v => uzKer_of_mem (uzKer_mem v)

lemma sum_unit : IsUnit (op (uT a 2) + uzKer a) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have h1 : op (uT a 2) v + uzKer a v = 0 := hv
  have h2 : uzKer a v = 0 := by
    have h := congrArg (uzKer a) h1
    rw [map_add, map_zero] at h
    change (uzKer a * op (uT a 2)) v + (uzKer a * uzKer a) v = 0 at h
    rw [uzKer_X, uzKer_sq] at h
    simpa using h
  rw [h2, add_zero] at h1
  rw [← uzKer_of_mem h1, h2]

lemma dagger_facts : uzDagger a * op (uT a 2) = 1 - uzKer a ∧ op (uT a 2) * uzDagger a = 1 - uzKer a ∧
    uzDagger a * uzKer a = 0 ∧ uzKer a * uzDagger a = 0 := by
  set X := op (uT a 2) with hX
  set P := uzKer a with hP
  have hD : uzDagger a = Ring.inverse (X + P) - P := by rw [uzDagger, uTot_eq]
  have h1 : Ring.inverse (X + P) * (X + P) = 1 := Ring.inverse_mul_cancel _ sum_unit
  have h2 : (X + P) * Ring.inverse (X + P) = 1 := Ring.mul_inverse_cancel _ sum_unit
  have hXP : X * P = 0 := X_uzKer
  have hPX : P * X = 0 := uzKer_X
  have hPP : P * P = P := uzKer_sq
  set R := Ring.inverse (X + P) with hR
  have h3 : R * P = P := by
    calc R * P = R * ((X + P) * P) := by rw [add_mul, hXP, hPP, zero_add]
      _ = P := by rw [← mul_assoc, h1, one_mul]
  have h4 : P * R = P := by
    calc P * R = P * (X + P) * R := by rw [mul_add, hPX, hPP, zero_add]
      _ = P := by rw [mul_assoc, h2, mul_one]
  rw [mul_add, h3] at h1
  rw [add_mul, h4] at h2
  rw [hD]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sub_mul, hPX, sub_zero]; exact eq_sub_of_add_eq h1
  · rw [mul_sub, hXP, sub_zero]; exact eq_sub_of_add_eq h2
  · rw [sub_mul, h3, hPP, sub_self]
  · rw [mul_sub, h4, hPP, sub_self]

/-! ### The weights -/

/-- The projection onto the weight `M/2`. -/
noncomputable def wtMap (a : Fin 3 → ℕ) (M : ℤ) : End ℂ (PForm.E a) where
  toFun := wtPart M
  map_add' v w := by
    ext p
    change (if _ then v p + w p else 0) = (if _ then v p else 0) + if _ then w p else 0
    split_ifs <;> simp
  map_smul' c v := by
    ext p
    change (if _ then c * v p else 0) = c * if _ then v p else 0
    split_ifs <;> simp

lemma wtMap_mem (v : PForm.E a) : wtMap a M v ∈ PForm.V a M := wtPart_mem M v

lemma wtMap_of_mem {v : PForm.E a} (hv : v ∈ PForm.V a M) : wtMap a M v = v := by
  rw [PForm.mem_V] at hv
  ext p
  change (if wtOf a p = M then v p else 0) = v p
  split_ifs with h
  · rfl
  · have h1 := congrArg (fun w : PForm.E a => w p) hv
    change (op (gT a 2) v) p = ((M : ℂ) / 2) * v p at h1
    rw [gz_diag] at h1
    by_contra h0
    have h2 := mul_right_cancel₀ (Ne.symm h0) h1
    exact h (by exact_mod_cast (show (wtOf a p : ℂ) = M by linear_combination 2 * h2))

lemma wtMap_sq : wtMap a M * wtMap a M = wtMap a M := LinearMap.ext fun v => wtMap_of_mem (wtMap_mem v)

lemma wtMap_comm {X : Matrix (SpinIndex a) (SpinIndex a) ℂ} (h : gT a 2 * X = X * gT a 2) :
    wtMap a M * op X = op X * wtMap a M := LinearMap.ext fun v => (wtPart_op h M v).symm

lemma range_wt (T : End ℂ (PForm.E a)) : LinearMap.range (T * wtMap a M) = (PForm.V a M).map T := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨_, wtMap_mem v, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, congrArg T (wtMap_of_mem hv)⟩

lemma wt_P_D : wtMap a M * uzKer a = uzKer a * wtMap a M ∧ wtMap a M * uzDagger a = uzDagger a * wtMap a M :=
  dagger_comm X_uzKer dagger_facts.2.1 dagger_facts.1 dagger_facts.2.2.1 dagger_facts.2.2.2 (wtMap_comm PForm.U_comm)

/-- The identities on the weight `M/2`. -/
lemma tower_wt (hN : wtMap a M * op (PForm.nM a) = op (PForm.nM a) * wtMap a M) (j : ℕ) :
    uzKer a * op (PForm.nM a) * (uzDagger a * op (PForm.nM a)) ^ j * uzKer a * wtMap a M = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := dagger_facts (a := a)
  obtain ⟨cP, cD⟩ := wt_P_D (a := a) (M := M)
  have cX : wtMap a M * op (uT a 2) = op (uT a 2) * wtMap a M := wtMap_comm PForm.U_comm
  have hXP : op (uT a 2) * uzKer a = 0 := X_uzKer
  have hrank : ∀ z : ℂ, z ≠ 0 → finrank ℂ (LinearMap.range (op (uT a 2) * wtMap a M + z • (op (PForm.nM a) * wtMap a M))) ≤
      finrank ℂ (LinearMap.range (op (uT a 2) * wtMap a M)) := by
    intro z hz
    have e : op (uT a 2) * wtMap a M + z • (op (PForm.nM a) * wtMap a M) = (z • op (PForm.lM a z⁻¹)) * wtMap a M := by
      rw [PForm.lM, map_add, map_smul, smul_add, smul_smul, mul_inv_cancel₀ hz, one_smul, add_mul, smul_mul_assoc]
    rw [e, range_wt, range_wt, Submodule.map_smul _ _ _ hz]
    exact rank_le_any a M z⁻¹
  have W2 : wtMap a M * wtMap a M = wtMap a M := wtMap_sq
  generalize op (uT a 2) = X at *
  generalize op (PForm.nM a) = N at *
  generalize uzDagger a = D at *
  generalize uzKer a = P at *
  generalize wtMap a M = W at *
  have k := tower_core (X := X * W) (N := N * W) (P := P * W + (1 - W)) (D := D * W)
    (by rw [mul_add, mul_sub, mul_one, mul_assoc X W W, W2, sub_self, add_zero, mul_assoc, ← mul_assoc W, cP,
          mul_assoc P, W2, ← mul_assoc, hXP, zero_mul])
    (by rw [mul_assoc, ← mul_assoc W, cD, mul_assoc D, W2, ← mul_assoc, h2]; noncomm_ring)
    (by rw [mul_assoc, ← mul_assoc W, cX, mul_assoc X, W2, ← mul_assoc, h1]; noncomm_ring) hrank j
  have hDN : D * W * (N * W) = D * N * W := by rw [mul_assoc, ← mul_assoc W, hN, mul_assoc N, W2, mul_assoc]
  have cDN : Commute (D * N) W := by
    change D * N * W = W * (D * N)
    rw [← mul_assoc, cD, mul_assoc, mul_assoc, hN]
  have hpow : ((D * W) * (N * W)) ^ j * W = (D * N) ^ j * W := by
    rw [hDN, cDN.mul_pow, mul_assoc, ← pow_succ, IsIdempotentElem.pow_succ_eq j W2]
  have hP' : (P * W + (1 - W)) * W = P * W := by rw [add_mul, sub_mul, one_mul, W2, sub_self, add_zero, mul_assoc, W2]
  have hW' : W * (P * W) = P * W := by rw [← mul_assoc, cP, mul_assoc, W2]
  have hcj : (D * N) ^ j * W = W * (D * N) ^ j := (cDN.pow_left j).eq
  have hPN : (P * W + (1 - W)) * (N * W) = P * N * W := by
    rw [← hN, ← mul_assoc, hP', mul_assoc, hN, ← mul_assoc]
  calc P * N * (D * N) ^ j * P * W = P * N * (D * N) ^ j * (P * W) := by rw [mul_assoc]
    _ = P * N * (W * (D * N) ^ j) * (P * W) := by
        nth_rw 1 [← hW']; rw [← hcj]; noncomm_ring
    _ = P * N * W * ((D * N) ^ j * W) * (P * W) := by
        nth_rw 1 [← hW']; noncomm_ring
    _ = (P * W + (1 - W)) * (N * W) * (((D * W) * (N * W)) ^ j * W) * ((P * W + (1 - W)) * W) := by rw [hPN, hpow, hP']
    _ = (P * W + (1 - W)) * (N * W) * ((D * W) * (N * W)) ^ j * (W * (P * W)) := by rw [hP']; noncomm_ring
    _ = (P * W + (1 - W)) * (N * W) * ((D * W) * (N * W)) ^ j * (P * W + (1 - W)) * W := by
        rw [hW', mul_assoc _ _ W, hP']
    _ = 0 := by rw [k, zero_mul]

lemma nM_comm : gT a 2 * PForm.nM a = PForm.nM a * gT a 2 := by
  have h1 := PForm.U_comm (a := a)
  have h2 : gT a 2 * PForm.sq a = PForm.sq a * gT a 2 := PForm.gsq_comm a 2
  have h3 := PForm.triple_comm a 2
  have h4 : gT a 2 * (PForm.sq a * uT a 2) = PForm.sq a * uT a 2 * gT a 2 := by
    rw [← mul_assoc, h2, mul_assoc, h1, mul_assoc]
  have h5 : gT a 2 * (uT a 2 * PForm.sq a) = uT a 2 * PForm.sq a * gT a 2 := by
    rw [← mul_assoc, h1, mul_assoc, h2, mul_assoc]
  rw [PForm.nM, mul_sub, sub_mul, h3, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, h4, h5]

lemma nMatrix_nM : nMatrix a = PForm.nM a := by rw [nMatrix, uTot_eq]; rfl

end Icpt

variable {a : Fin 3 → ℕ} {M : ℤ}

/-! ### `X₀†` is the operator of the paper -/

/-- `X₀† X₀ = X₀ X₀† = 1 - P` and `X₀† P = P X₀† = 0`. -/
theorem uzDagger_spec (a : Fin 3 → ℕ) :
    uzDagger a * toEuclideanLin (uTot a 2) = 1 - uzKer a ∧ toEuclideanLin (uTot a 2) * uzDagger a = 1 - uzKer a ∧
      uzDagger a * uzKer a = 0 ∧ uzKer a * uzDagger a = 0 := by
  rw [uTot_eq]; exact Icpt.dagger_facts

/-- Two of these four identities determine `X₀†`. -/
theorem uzDagger_unique {D : End ℂ (EuclideanSpace ℂ (SpinIndex a))}
    (h1 : D * toEuclideanLin (uTot a 2) = 1 - uzKer a) (h2 : D * uzKer a = 0) : D = uzDagger a := by
  obtain ⟨-, k2, k3, k4⟩ := uzDagger_spec a
  calc D = D * (1 - uzKer a) := by rw [mul_sub, h2, mul_one, sub_zero]
    _ = D * (toEuclideanLin (uTot a 2) * uzDagger a) := by rw [k2]
    _ = (1 - uzKer a) * uzDagger a := by rw [← mul_assoc, h1]
    _ = uzDagger a := by rw [sub_mul, k4, one_mul, sub_zero]

/-- In words: `X₀†` vanishes on `ker X₀`, and on the orthogonal complement it is the inverse of `X₀`. -/
theorem uzDagger_apply (a : Fin 3 → ℕ) :
    (∀ v ∈ LinearMap.ker (toEuclideanLin (uTot a 2)), uzDagger a v = 0) ∧
      ∀ v ∈ (LinearMap.ker (toEuclideanLin (uTot a 2)))ᗮ,
        uzDagger a v ∈ (LinearMap.ker (toEuclideanLin (uTot a 2)))ᗮ ∧
          toEuclideanLin (uTot a 2) (uzDagger a v) = v ∧ uzDagger a (toEuclideanLin (uTot a 2) v) = v := by
  obtain ⟨k1, k2, k3, k4⟩ := uzDagger_spec a
  have hP : ∀ v ∈ (LinearMap.ker (toEuclideanLin (uTot a 2)))ᗮ, uzKer a v = 0 := fun v hv =>
    (Submodule.starProjection_apply_eq_zero_iff _).2 hv
  refine ⟨fun v hv => ?_, fun v hv => ⟨?_, ?_, ?_⟩⟩
  · have h : uzKer a v = v := Submodule.starProjection_eq_self_iff.2 hv
    have := LinearMap.congr_fun k3 v
    change uzDagger a (uzKer a v) = 0 at this
    rwa [h] at this
  · exact (Submodule.starProjection_apply_eq_zero_iff _).1 (LinearMap.congr_fun k4 v)
  · have := LinearMap.congr_fun k2 v
    change _ = v - uzKer a v at this
    rwa [hP v hv, sub_zero] at this
  · have := LinearMap.congr_fun k1 v
    change _ = v - uzKer a v at this
    rwa [hP v hv, sub_zero] at this

/-- `𝓛(H) = H X₀ + N`: the operator `N` below is the one of `rank_away`. -/
theorem lMatrix_split (a : Fin 3 → ℕ) (H : ℂ) :
    toEuclideanLin (lMatrix a H) = H • toEuclideanLin (uTot a 2) + toEuclideanLin (nMatrix a) := by
  rw [lMatrix, map_add, map_smul]

/-! ### The identities -/

/-- **Identities at zero** (`eq:tower`): `P N (X₀† N)^j P = 0` for every `j ≥ 0`, for every triple, in every order of
the spins and on all weights together. -/
theorem tower_vanishes (a : Fin 3 → ℕ) (j : ℕ) :
    uzKer a * toEuclideanLin (nMatrix a) * (uzDagger a * toEuclideanLin (nMatrix a)) ^ j * uzKer a = 0 := by
  rw [Icpt.nMatrix_nM]
  ext1 v
  obtain ⟨s, hs⟩ := Icpt.sum_wtPart v
  rw [← hs, map_sum, LinearMap.zero_apply]
  refine sum_eq_zero fun M _ => ?_
  exact LinearMap.congr_fun (Icpt.tower_wt (M := M) (Icpt.wtMap_comm Icpt.nM_comm) j) v ▸ rfl

/-- The instance `j = 0`: `P N P = 0`. -/
theorem tower_zero (a : Fin 3 → ℕ) : uzKer a * toEuclideanLin (nMatrix a) * uzKer a = 0 := by
  have h := tower_vanishes a 0
  rwa [pow_zero, mul_one] at h

/-- The first instance as in the paper, `P K P = 0`: the commutator in `N` does not contribute. -/
theorem tower_first (a : Fin 3 → ℕ) :
    uzKer a * toEuclideanLin (nMatrix a) * uzKer a = uzKer a * toEuclideanLin (kTriple a) * uzKer a ∧
      uzKer a * toEuclideanLin (kTriple a) * uzKer a = 0 := by
  have h : uzKer a * toEuclideanLin (kTriple a) * uzKer a = 0 := by
    ext1 v
    refine ext_inner_left ℂ fun w => ?_
    change inner ℂ w (uzKer a (toEuclideanLin (kTriple a) (uzKer a v))) = inner ℂ w 0
    rw [← Icpt.uzKer_symm, inner_zero_right]
    exact Icpt.compression_zero (Icpt.uzKer_mem v) (Icpt.uzKer_mem w)
  exact ⟨(tower_zero a).trans h.symm, h⟩

/-- The operators preserve every weight space, so the identities are those of each weight. -/
theorem tower_invariant {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ wSpace a M) :
    toEuclideanLin (uTot a 2) v ∈ wSpace a M ∧ toEuclideanLin (nMatrix a) v ∈ wSpace a M ∧
      uzKer a v ∈ wSpace a M ∧ uzDagger a v ∈ wSpace a M := by
  have hW : ∀ T : End ℂ (EuclideanSpace ℂ (SpinIndex a)), Icpt.wtMap a M * T = T * Icpt.wtMap a M →
      T v ∈ wSpace a M := fun T h => by
    have h1 := LinearMap.congr_fun h v
    change Icpt.wtMap a M (T v) = T (Icpt.wtMap a M v) at h1
    rw [Icpt.wtMap_of_mem hv] at h1
    rw [← h1]; exact Icpt.wtMap_mem _
  rw [uTot_eq, Icpt.nMatrix_nM]
  exact ⟨hW _ (Icpt.wtMap_comm PForm.U_comm), hW _ (Icpt.wtMap_comm Icpt.nM_comm), hW _ Icpt.wt_P_D.1,
    hW _ Icpt.wt_P_D.2⟩

/-- On the weight `M/2`: `P` acts as the projection onto the kernel of `X₀` in the weight space, and with this
projection the identities hold there. -/
theorem tower_weight (a : Fin 3 → ℕ) (M : ℤ) (j : ℕ) :
    (∀ v ∈ wSpace a M, uzKer a v = levelProj a M 0 v) ∧
      ∀ v ∈ wSpace a M, levelProj a M 0 (toEuclideanLin (nMatrix a)
        (((uzDagger a * toEuclideanLin (nMatrix a)) ^ j) (levelProj a M 0 v))) = 0 := by
  have key : ∀ v ∈ wSpace a M, uzKer a v = levelProj a M 0 v := by
    intro v hv
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_).symm
    · refine ⟨(tower_invariant hv).2.2.1, ?_⟩
      have := Icpt.uzKer_mem v
      change toEuclideanLin (uTot a 2) (uzKer a v) - ((0 : ℝ) : ℂ) • uzKer a v = 0
      rw [uTot_eq]
      simpa using this
    · have hw0 : toEuclideanLin (uT a 2) w = 0 := by
        have : toEuclideanLin (uTot a 2) w - ((0 : ℝ) : ℂ) • w = 0 := hw.2
        rw [uTot_eq] at this
        simpa using this
      rw [inner_sub_left, Icpt.uzKer_symm, Icpt.uzKer_of_mem hw0, sub_self]
  have hT : ∀ (j : ℕ), ∀ v ∈ wSpace a M, ((uzDagger a * toEuclideanLin (nMatrix a)) ^ j) v ∈ wSpace a M := by
    intro j
    induction j with
    | zero => exact fun v hv => hv
    | succ j ih =>
      intro v hv
      rw [pow_succ]
      exact ih _ (tower_invariant (tower_invariant hv).2.1).2.2.2
  refine ⟨key, fun v hv => ?_⟩
  rw [← key v hv, ← key _ (tower_invariant (hT j _ (tower_invariant hv).2.2.1)).2.1]
  exact LinearMap.congr_fun (tower_vanishes a j) v

end ThreeSpin

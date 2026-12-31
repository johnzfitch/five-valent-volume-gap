/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 7, the claims of the running text: "The
intercepts" with the symmetry `M → -M` and the zero level, "A bound for moving triples", "The two extremal rays";
and the matrix printed in the proof of Theorem A.1.

The doubled spins are `a = (2B, 2C, 2A)` in this order, `M` stands for twice the weight, `S = 2s`, and
`H_s = 2s + 1 - M` is `hParam S M`. `8T` is `eightT S a₅ a` on the invariant space of `(S, 2B, 2C, 2A, a₅)`.
-/
import ThreeSpin.InterceptSeq
import ThreeSpin.InterceptExtremal
import ThreeSpin.InterceptExample

namespace ThreeSpin

open Matrix Finset Module VolumeGap Filter Topology

variable {a : Fin 3 → ℕ} {M : ℤ}

/-! ### The zero level -/

/-- **The compression of `K` to `ker U_z` is zero**, for every triple, in every order of the three spins and on all
weights together. -/
theorem compression_vanishes (a : Fin 3 → ℕ) {P : EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex a)}
    (hP : P = ((LinearMap.ker (toEuclideanLin (uTot a 2))).starProjection :
      EuclideanSpace ℂ (SpinIndex a) →L[ℂ] EuclideanSpace ℂ (SpinIndex a))) :
    P ∘ₗ toEuclideanLin (kTriple a) ∘ₗ P = 0 := by
  subst hP
  have hm : ∀ v : EuclideanSpace ℂ (SpinIndex a),
      (LinearMap.ker (toEuclideanLin (uTot a 2))).starProjection v ∈ LinearMap.ker (toEuclideanLin (uTot a 2)) :=
    fun v => Submodule.starProjection_apply_mem _ _
  ext1 v
  refine inner_self_eq_zero (𝕜 := ℂ).1 ?_
  change inner ℂ ((LinearMap.ker (toEuclideanLin (uTot a 2))).starProjection _)
    ((LinearMap.ker (toEuclideanLin (uTot a 2))).starProjection _) = 0
  rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 (hm _)]
  have h1 := hm v
  have h2 := hm (toEuclideanLin (kTriple a) ((LinearMap.ker (toEuclideanLin (uTot a 2))).starProjection v))
  rw [LinearMap.mem_ker, uTot_eq] at h1 h2
  rw [← uTot_eq] at h1 h2
  exact Icpt.compression_zero (by rw [← uTot_eq]; exact h1) (by rw [← uTot_eq]; exact h2)

/-- The same as a form: `⟨w, K v⟩ = 0` for `v`, `w` in the kernel of `U_z`. -/
theorem compression_form {v w : EuclideanSpace ℂ (SpinIndex a)} (hv : toEuclideanLin (uTot a 2) v = 0)
    (hw : toEuclideanLin (uTot a 2) w = 0) : inner ℂ w (toEuclideanLin (kTriple a) v) = 0 := by
  rw [uTot_eq] at hv hw
  exact Icpt.compression_zero hv hw

/-- The whole cluster at zero stays zero: if `H_s > R₀`, the kernel of `8T` on the invariant space has the dimension
of the kernel of `U_z` on the weight space. -/
theorem zero_cluster (ha : ∀ i, 1 ≤ a i) {S a₅ : ℕ} (hM : (a₅ : ℤ) = S - M) (hH : rZero a < hParam S M) :
    finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓ LinearMap.ker (eightT S a₅ a)) =
      finrank ℂ ↥(uzLevel a M 0) := by
  have h := Icpt.nullity_eq ha hM hH
  rw [Icpt.eigen_finrank Icpt.uV_coe] at h
  have z : eightT S a₅ a - ((4 * 0 : ℝ) : ℂ) • LinearMap.id = eightT S a₅ a := by simp
  rw [z] at h
  rw [h, uzLevel, uTot_eq]
  rfl

/-! ### The intercepts -/

/-- The eigenvalues `κ_i` of `P_ν K P_ν` on `ran P_ν` form a list of the length `dim ran P_ν`, and only one. -/
theorem kappa_list (a : Fin 3 → ℕ) (M : ℤ) (ν : ℝ) :
    (∃ κ : Fin (finrank ℂ ↥(uzLevel a M ν)) → ℝ, ListsKappa a M ν κ) ∧
      ∀ {m n : ℕ} {κ : Fin m → ℝ} {κ' : Fin n → ℝ}, ListsKappa a M ν κ → ListsKappa a M ν κ' →
        ∃ e : m = n, ∀ i, κ i = κ' (Fin.cast e i) :=
  ⟨Icpt.exists_lists a M ν, fun h h' => Icpt.lists_unique h h'⟩

/-- **The intercepts (22)**, at one level `ν > 0` whose distance from the other levels exceeds `δ`: for large `s`, the
eigenvalues of `8T` within `4 H_s δ` of `4 H_s ν` are, with multiplicities, `q_i = 4 H_s ν + 4 κ_i + O(1/H_s)`. -/
theorem intercepts_at {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (hiso : ∀ μ : ℝ, IsUzEigenvalue a M μ → μ ≠ ν → δ < |μ - ν|) {m : ℕ} {κ : Fin m → ℝ}
    (hκ : ListsKappa a M ν κ) : ∃ C : ℝ, ∃ S₀ : ℕ, 0 < C ∧ ∀ S a₅ : ℕ, (a₅ : ℤ) = S - M → S₀ ≤ S →
      rZero a < hParam S M ∧ ∃ q : Fin m → ℝ,
        ListsEigenvalues (eightT S a₅ a) (invariantSpace (pencilSpins S a₅ a))
          {x | |x - 4 * hParam S M * ν| ≤ 4 * hParam S M * δ} q ∧
        ∀ i, 0 < q i ∧ |q i - (4 * hParam S M * ν + 4 * κ i)| ≤ C / hParam S M :=
  Icpt.intercepts_level hν hδ hiso hκ

/-- **The intercepts (22)**, for all positive levels at once: the width `δ`, the constant `C` and the threshold `S₀`
depend on the triple and on the weight only. -/
theorem intercepts (a : Fin 3 → ℕ) (M : ℤ) : ∃ δ C : ℝ, ∃ S₀ : ℕ, 0 < δ ∧ 0 < C ∧
    ∀ ν : ℝ, 0 < ν → IsUzEigenvalue a M ν → ∀ (m : ℕ) (κ : Fin m → ℝ), ListsKappa a M ν κ →
      ∀ S a₅ : ℕ, (a₅ : ℤ) = S - M → S₀ ≤ S → rZero a < hParam S M ∧ ∃ q : Fin m → ℝ,
        ListsEigenvalues (eightT S a₅ a) (invariantSpace (pencilSpins S a₅ a))
          {x | |x - 4 * hParam S M * ν| ≤ 4 * hParam S M * δ} q ∧
        ∀ i, 0 < q i ∧ |q i - (4 * hParam S M * ν + 4 * κ i)| ≤ C / hParam S M := by
  classical
  set F := (Icpt.uz_finite a M).toFinset with hF
  have hmem : ∀ μ, IsUzEigenvalue a M μ → μ ∈ F := fun μ h => (Icpt.uz_finite a M).mem_toFinset.2 h
  obtain ⟨δ, hδ, hiso⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ μ ∈ F, ∀ ν ∈ F, μ ≠ ν → δ < |μ - ν| := by
    by_cases hs : ((F ×ˢ F).filter fun p => p.1 ≠ p.2).Nonempty
    · refine ⟨((F ×ˢ F).filter fun p => p.1 ≠ p.2).inf' hs (fun p => |p.1 - p.2|) / 2, ?_, fun μ hμ ν hν h => ?_⟩
      · refine half_pos ((lt_inf'_iff _).2 fun p hp => abs_pos.2 (sub_ne_zero.2 (mem_filter.1 hp).2))
      · have h1 := inf'_le (fun p : ℝ × ℝ => |p.1 - p.2|)
          (mem_filter.2 ⟨mem_product.2 ⟨hμ, hν⟩, h⟩ : (μ, ν) ∈ (F ×ˢ F).filter fun p => p.1 ≠ p.2)
        have h2 : 0 < |μ - ν| := abs_pos.2 (sub_ne_zero.2 h)
        dsimp only at h1
        linarith
    · refine ⟨1, one_pos, fun μ hμ ν hν h => absurd ⟨(μ, ν), mem_filter.2 ⟨mem_product.2 ⟨hμ, hν⟩, h⟩⟩ hs⟩
  -- the constants of each level
  have key : ∀ ν : ℝ, ∃ C : ℝ, ∃ S₀ : ℕ, 0 < C ∧ (0 < ν → IsUzEigenvalue a M ν →
      ∀ (m : ℕ) (κ : Fin m → ℝ), ListsKappa a M ν κ →
      ∀ S a₅ : ℕ, (a₅ : ℤ) = S - M → S₀ ≤ S → rZero a < hParam S M ∧ ∃ q : Fin m → ℝ,
        ListsEigenvalues (eightT S a₅ a) (invariantSpace (pencilSpins S a₅ a))
          {x | |x - 4 * hParam S M * ν| ≤ 4 * hParam S M * δ} q ∧
        ∀ i, 0 < q i ∧ |q i - (4 * hParam S M * ν + 4 * κ i)| ≤ C / hParam S M) := by
    intro ν
    by_cases h : 0 < ν ∧ IsUzEigenvalue a M ν
    · obtain ⟨κ₀, hκ₀⟩ := Icpt.exists_lists a M ν
      obtain ⟨C, S₀, hC, h1⟩ := intercepts_at h.1 hδ (fun μ hμ hne => hiso μ (hmem μ hμ) ν (hmem ν h.2) hne) hκ₀
      refine ⟨C, S₀, hC, fun _ _ m κ hκ => ?_⟩
      obtain ⟨e, he⟩ := Icpt.lists_unique hκ hκ₀
      subst e
      obtain rfl : κ = κ₀ := funext he
      exact h1
    · exact ⟨1, 0, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose C S₀ hC h using key
  refine ⟨δ, 1 + ∑ ν ∈ F, C ν, F.sup S₀, hδ, add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun ν _ => (hC ν).le),
    fun ν hν hνe m κ hκ S a₅ hM hS => ?_⟩
  obtain ⟨h1, q, h2, h3⟩ := h ν hν hνe m κ hκ S a₅ hM ((le_sup (hmem ν hνe)).trans hS)
  refine ⟨h1, q, h2, fun i => ⟨(h3 i).1, (h3 i).2.trans ?_⟩⟩
  have hH : 0 ≤ hParam S M := le_trans (by unfold rZero; positivity) h1.le
  refine div_le_div_of_nonneg_right ?_ hH
  have := single_le_sum (f := C) (fun ν _ => (hC ν).le) (hmem ν hνe)
  linarith

/-- "Counting absolute values from both signs would repeat this list twice": the spectrum of `8T` is symmetric with
multiplicities. -/
theorem eightT_symmetric (S a₅ : ℕ) (a : Fin 3 → ℕ) (x : ℝ) :
    finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓ LinearMap.ker (eightT S a₅ a - ((-x : ℝ) : ℂ) • LinearMap.id)) =
      finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓ LinearMap.ker (eightT S a₅ a - (x : ℂ) • LinearMap.id)) :=
  Icpt.eightT_neg S a₅ a x

/-! ### The weights `M` and `-M` -/

/-- **The two lists of intercepts are negatives of each other**: the list for `-M` is that for `M`, negated and in the
reverse order. -/
theorem kappa_reverse {ν : ℝ} {m : ℕ} {κ : Fin m → ℝ} (h : ListsKappa a M ν κ) :
    ListsKappa a (-M) ν fun i => -κ i.rev :=
  Icpt.lists_reverse h

/-- The comparison interchanges the two long spins `S` and `a₅ = S - M`, which keeps `H_s` fixed. -/
theorem hParam_swap {S a₅ : ℕ} (hM : (a₅ : ℤ) = S - M) : hParam a₅ (-M) = hParam S M := by
  have : (a₅ : ℝ) = S - M := by exact_mod_cast hM
  unfold hParam
  rw [this]; push_cast; ring

/-- The same for the eigenvalues of `8T`: those at `(S, a, a₅)` near `4 H_s ν` and those at `(a₅, a, S)`, in the
reverse order, lie symmetrically about `4 H_s ν` up to `O(1/H_s)`. -/
theorem intercepts_reverse {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (hiso : ∀ μ : ℝ, IsUzEigenvalue a M μ → μ ≠ ν → δ < |μ - ν|) : ∃ C : ℝ, ∃ S₀ : ℕ, 0 < C ∧
    ∀ S a₅ : ℕ, (a₅ : ℤ) = S - M → S₀ ≤ S → 0 < hParam S M ∧ ∃ q q' : Fin (finrank ℂ ↥(uzLevel a M ν)) → ℝ,
      ListsEigenvalues (eightT S a₅ a) (invariantSpace (pencilSpins S a₅ a))
        {x | |x - 4 * hParam S M * ν| ≤ 4 * hParam S M * δ} q ∧
      ListsEigenvalues (eightT a₅ S a) (invariantSpace (pencilSpins a₅ S a))
        {x | |x - 4 * hParam S M * ν| ≤ 4 * hParam S M * δ} q' ∧
      ∀ i, |(q i - 4 * hParam S M * ν) + (q' i.rev - 4 * hParam S M * ν)| ≤ C / hParam S M := by
  obtain ⟨κ, hκ⟩ := Icpt.exists_lists a M ν
  obtain ⟨C, S₀, hC, h⟩ := intercepts_at hν hδ hiso hκ
  obtain ⟨C', S₀', hC', h'⟩ := intercepts_at (M := -M) hν hδ
    (fun μ hμ => hiso μ (isUz_weight_neg.1 hμ)) (kappa_reverse hκ)
  refine ⟨C + C', max S₀ (S₀' + M.natAbs), by positivity, fun S a₅ hM hS => ?_⟩
  obtain ⟨h1, q, h2, h3⟩ := h S a₅ hM (le_of_max_le_left hS)
  obtain ⟨-, q', h5, h6⟩ := h' a₅ S (by omega) (by have := le_of_max_le_right hS; omega)
  rw [hParam_swap hM] at h5 h6
  refine ⟨lt_of_le_of_lt (by unfold rZero; positivity) h1, q, q', h2, h5, fun i => ?_⟩
  have k1 := (h3 i).2
  have k2 := (h6 i.rev).2
  rw [Fin.rev_rev] at k2
  rw [add_div]
  rw [abs_le] at k1 k2 ⊢
  constructor <;> linarith

/-- **For a simple level at weight zero the intercept vanishes.** -/
theorem kappa_zero {ν : ℝ} (h1 : finrank ℂ ↥(uzLevel a 0 ν) = 1) {m : ℕ} {κ : Fin m → ℝ} (hκ : ListsKappa a 0 ν κ)
    (i : Fin m) : κ i = 0 := by
  obtain rfl : m = 1 := (Icpt.lists_length hκ).trans h1
  obtain ⟨e, he⟩ := Icpt.lists_unique hκ (kappa_reverse (M := 0) hκ)
  have h2 := he i
  rw [show (Fin.cast e i).rev = i from Subsingleton.elim _ _] at h2
  linarith

/-- The same for `8T`: one eigenvalue, simple, near `4 H_s ν`, at the distance `O(1/H_s)`. -/
theorem intercept_zero {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ)
    (hiso : ∀ μ : ℝ, IsUzEigenvalue a 0 μ → μ ≠ ν → δ < |μ - ν|) (h1 : finrank ℂ ↥(uzLevel a 0 ν) = 1) :
    ∃ C : ℝ, ∃ S₀ : ℕ, 0 < C ∧ ∀ S : ℕ, S₀ ≤ S → ∃ q : Fin 1 → ℝ,
      ListsEigenvalues (eightT S S a) (invariantSpace (pencilSpins S S a))
        {x | |x - 4 * hParam S 0 * ν| ≤ 4 * hParam S 0 * δ} q ∧ |q 0 - 4 * hParam S 0 * ν| ≤ C / hParam S 0 := by
  obtain ⟨κ, hκ⟩ := Icpt.exists_lists a 0 ν
  have h0 := kappa_zero h1 hκ
  revert κ
  rw [h1]
  intro κ hκ h0
  obtain ⟨C, S₀, hC, h⟩ := intercepts_at hν hδ hiso hκ
  refine ⟨C, S₀, hC, fun S hS => ?_⟩
  obtain ⟨-, q, h2, h3⟩ := h S S (by simp) hS
  refine ⟨q, h2, ?_⟩
  have := (h3 0).2
  rwa [h0, mul_zero, add_zero] at this

/-! ### A bound for moving triples -/

/-- The norm bounds: `‖U_z‖ ≤ 2(AB + AC + BC) ≤ R₀²`, `‖K‖ ≤ 6ABC ≤ 2R₀³/9`, `|1 - M| ≤ 5R₀/3` for an occurring weight,
and the bound (21) is at most `R₀³`. -/
theorem norm_bounds (ha : ∀ i, 1 ≤ a i) {A B C : ℝ} (hB : B = (a 0 : ℝ) / 2) (hC : C = (a 1 : ℝ) / 2)
    (hA : A = (a 2 : ℝ) / 2) :
    (∀ v, ‖toEuclideanLin (uTot a 2) v‖ ≤ 2 * (A * B + A * C + B * C) * ‖v‖) ∧
      2 * (A * B + A * C + B * C) ≤ rZero a ^ 2 ∧
      (∀ v, ‖toEuclideanLin (kTriple a) v‖ ≤ 6 * A * B * C * ‖v‖) ∧ 6 * A * B * C ≤ 2 * rZero a ^ 3 / 9 ∧
      (wSpace a M ≠ ⊥ → |1 - (M : ℝ) / 2| ≤ 5 * rZero a / 3) ∧
      ∀ H, rZero a < H → (H - √(H ^ 2 - rZero a ^ 2)) * rZero a ^ 2 ≤ rZero a ^ 3 := by
  have a0 : (1 : ℝ) ≤ a 0 := by exact_mod_cast ha 0
  have a1 : (1 : ℝ) ≤ a 1 := by exact_mod_cast ha 1
  have a2 : (1 : ℝ) ≤ a 2 := by exact_mod_cast ha 2
  have hR : rZero a = B + C + A := by rw [hA, hB, hC, rZero]; push_cast; ring
  have pA : 0 ≤ A := by rw [hA]; positivity
  have pB : 0 ≤ B := by rw [hB]; positivity
  have pC : 0 ≤ C := by rw [hC]; positivity
  refine ⟨fun v => ?_, ?_, fun v => ?_, ?_, fun hw => ?_, fun H hH => ?_⟩
  · rw [uTot_eq]
    refine (Icpt.uz_norm a v).trans (le_of_eq ?_)
    rw [hA, hB, hC]; ring
  · rw [hR]; nlinarith [sq_nonneg A, sq_nonneg B, sq_nonneg C]
  · refine (Icpt.triple_norm 0 1 2 v).trans (le_of_eq ?_)
    rw [hA, hB, hC]; ring
  · rw [hR]
    nlinarith [mul_nonneg pA (sq_nonneg (B - C)), mul_nonneg pB (sq_nonneg (A - C)), mul_nonneg pC (sq_nonneg (A - B)),
      mul_nonneg (add_nonneg (add_nonneg pA pB) pC) (sq_nonneg (A - B)),
      mul_nonneg (add_nonneg (add_nonneg pA pB) pC) (sq_nonneg (A - C)),
      mul_nonneg (add_nonneg (add_nonneg pA pB) pC) (sq_nonneg (B - C))]
  · obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 hw
    obtain ⟨p, hp⟩ := PForm.exists_ne h0
    have h1 := PForm.wt_of_ne (a := a) (M := M) hv hp
    have h2 : ∑ I, (p I : ℕ) ≤ ∑ I, a I := sum_le_sum fun I _ => Nat.lt_succ_iff.1 (p I).2
    rw [Fin.sum_univ_three a] at h2
    have h3 : |M| ≤ ((a 0 + a 1 + a 2 : ℕ) : ℤ) := by rw [abs_le]; constructor <;> omega
    have h4 : |(M : ℝ)| ≤ ((a 0 + a 1 + a 2 : ℕ) : ℝ) := by exact_mod_cast h3
    unfold rZero
    rw [abs_le] at h4 ⊢
    push_cast at h4 ⊢
    constructor <;> linarith
  · have hR0 : 0 ≤ rZero a := by rw [hR]; positivity
    have := mul_le_mul_of_nonneg_right (Icpt.sqrt_err hR0 hH).2.2 (sq_nonneg (rZero a))
    linarith

/-- **A bound for moving triples.** For positive small spins, `2s - M ≥ R₀` and `ν` a lower bound for the moduli of the
nonzero levels of `U_z` (in the paper the least of them), every nonzero eigenvalue of `8T` has
`|q| ≥ 8 s ν - 12 R₀³`. The condition `s - M ≥ A` and the order of the small spins are not needed. -/
theorem moving_bound (ha : ∀ i, 1 ≤ a i) {S a₅ : ℕ} (hM : (a₅ : ℤ) = S - M)
    (h1 : ((a 0 + a 1 + a 2 : ℕ) : ℤ) ≤ 2 * S - M) {ν : ℝ}
    (hν : ∀ μ : ℝ, IsUzEigenvalue a M μ → μ ≠ 0 → ν ≤ |μ|) :
    (∀ q, IsLevel8T S a₅ a q → 8 * ((S : ℝ) / 2) * ν - 12 * rZero a ^ 3 ≤ |q|) ∧
      GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) a₅) (8 * ((S : ℝ) / 2) * ν - 12 * rZero a ^ 3) :=
  ⟨fun _ hq => Icpt.moving_bound_aux ha hM h1 hν hq,
    fun _ hq h0 => Icpt.moving_bound_aux ha hM h1 hν (Icpt.level8_grid.2 ⟨h0, hq⟩)⟩

section Seq

variable {a : ℕ → Fin 3 → ℕ} {M : ℕ → ℤ} {S a₅ : ℕ → ℕ} {q : ℕ → ℝ}

/-- **Moving triples, the lower limit**: if the triple and the weight vary within Theorem 1.1 and `R₀ = o(s^{1/3})`,
then `liminf |q|/s ≥ 8 ν_*` for nonzero eigenvalues `q` of `8T`, in particular for the least. -/
theorem moving_liminf (ha : ∀ n, InTheoremOne (a n) (M n)) (hS : ∀ n, 1 ≤ S n) (hM : ∀ n, (a₅ n : ℤ) = S n - M n)
    (hq : ∀ n, IsLevel8T (S n) (a₅ n) (a n) (q n))
    (ho : Tendsto (fun n => rZero (a n) / ((S n : ℝ) / 2) ^ (1 / 3 : ℝ)) atTop (𝓝 0)) :
    ((8 * slopeNu : ℝ) : EReal) ≤ liminf (fun n => ((|q n| / ((S n : ℝ) / 2) : ℝ) : EReal)) atTop :=
  Icpt.seq_liminf ha hS hM hq ho

/-- **Moving triples, the case of equality**: if moreover `|q|/s → 8 ν_*`, then eventually the triple is `1/2, 1, 1` in
some order and `|M| = 1/2`. -/
theorem moving_exceptional (ha : ∀ n, InTheoremOne (a n) (M n)) (hS : ∀ n, 1 ≤ S n)
    (hM : ∀ n, (a₅ n : ℤ) = S n - M n) (hq : ∀ n, IsLevel8T (S n) (a₅ n) (a n) (q n))
    (ho : Tendsto (fun n => rZero (a n) / ((S n : ℝ) / 2) ^ (1 / 3 : ℝ)) atTop (𝓝 0))
    (hlim : Tendsto (fun n => |q n| / ((S n : ℝ) / 2)) atTop (𝓝 (8 * slopeNu))) :
    ∀ᶠ n in atTop, RayExtremal (a n) (M n) :=
  Icpt.seq_exceptional ha hS hM hq ho hlim

end Seq

/-! ### The two extremal rays -/

/-- `q_min = 4 H_s ν + 4 κ₀ + O(1/H_s)` for the least positive level `ν` and the least `κ₀` of its list. -/
theorem qmin_intercept (ha : ∀ i, 1 ≤ a i) {ν : ℝ} (hν : 0 < ν)
    (hmin : ∀ μ : ℝ, IsUzEigenvalue a M μ → μ ≠ 0 → ν ≤ |μ|) {m : ℕ} {κ : Fin m → ℝ} (hκ : ListsKappa a M ν κ)
    (hm : 0 < m) : ∃ C : ℝ, ∃ S₀ : ℕ, 0 < C ∧ ∀ S a₅ : ℕ, (a₅ : ℤ) = S - M → S₀ ≤ S → 1 ≤ hParam S M ∧
      |qmin (gridMatrix 2 2 S (a 0) (a 1) (a 2) a₅) - (4 * hParam S M * ν + 4 * κ ⟨0, hm⟩)| ≤ C / hParam S M :=
  Icpt.qmin_intercept_aux ha hν hmin hκ hm

/-- **The two extremal rays**: at the spins `1/2, 1, 1` in any order and `M = ±1/2`,
`q_min = 4 H_s ν_* + sign(M) (1 - 1/√2)/ν_* + O(1/H_s)`. -/
theorem extremal_rays (h : RayExtremal a M) : ∃ C : ℝ, ∃ S₀ : ℕ, 0 < C ∧ ∀ S a₅ : ℕ, (a₅ : ℤ) = S - M → S₀ ≤ S →
    0 < hParam S M ∧ |qmin (gridMatrix 2 2 S (a 0) (a 1) (a 2) a₅) -
      (4 * hParam S M * slopeNu + (M.sign : ℝ) * ((1 - 1 / √2) / slopeNu))| ≤ C / hParam S M := by
  obtain ⟨⟨σ, hσ⟩, hM1⟩ := h
  have hM' : M = 1 ∨ M = -1 := eq_or_eq_neg_of_abs_eq hM1
  have hs : (M.sign : ℝ) = M := by rcases hM' with rfl | rfl <;> simp
  obtain ⟨C, S₀, hC, h⟩ := Icpt.extremal_aux hM'
  refine ⟨C, max S₀ 1, hC, fun S a₅ h1 h2 => ⟨?_, ?_⟩⟩
  · have h3 : (1 : ℝ) ≤ S := by exact_mod_cast le_of_max_le_right h2
    unfold hParam
    rcases hM' with rfl | rfl <;> push_cast <;> linarith
  have hq : qmin (gridMatrix 2 2 S (a 0) (a 1) (a 2) a₅) = qmin (gridMatrix 2 2 S 1 2 2 a₅) := by
    have hp : ∀ π : Equiv.Perm (Fin 4), qmin (gridMatrix 2 2 S ((![1, 2, 2, a₅] : Fin 4 → ℕ) (π 0))
        ((![1, 2, 2, a₅] : Fin 4 → ℕ) (π 1)) ((![1, 2, 2, a₅] : Fin 4 → ℕ) (π 2)) ((![1, 2, 2, a₅] : Fin 4 → ℕ) (π 3))) =
          qmin (gridMatrix 2 2 S 1 2 2 a₅) := by
      intro π
      unfold qmin nonzeroModuli
      congr 1
      ext r
      exact exists_congr fun μ => and_congr_left' (gridMatrix_perm 2 S ![1, 2, 2, a₅] π μ)
    have e : ∀ i, a (σ i) = ![1, 2, 2] i := fun i => congrFun hσ i
    have e' : ∀ i, a i = ![1, 2, 2] (σ⁻¹ i) := fun i => by rw [← e]; simp
    have hc : (a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 2) ∨ (a 0 = 2 ∧ a 1 = 1 ∧ a 2 = 2) ∨ (a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 1) := by
      rw [e', e', e']
      generalize σ⁻¹ = τ
      revert τ
      decide
    rcases hc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h0, h1, h2]
    · exact hp (Equiv.swap 0 1)
    · exact hp (Equiv.swap 0 2)
  rw [hq, hs]
  exact h S a₅ h1 (le_of_max_le_left h2)

/-! ### The example of Theorem A.1 -/

/-- **The printed 5×5 matrix.** At `(B, C, A) = (1, 1, 1/2)` and the weight `1/2` the monomials with the index triples
`(0,2,0), (1,1,0), (2,0,0), (0,1,1), (1,0,1)` are a basis of the weight space, `2 i ℒ(5/2)` has there the printed matrix
(the image of the `j`-th monomial is the `j`-th column), and this matrix has rank three. -/
theorem rank_example_matrix :
    LinearIndependent ℂ (fun i => monoVec ![2, 2, 1] (exampleIndex i)) ∧
      Submodule.span ℂ (Set.range fun i => monoVec ![2, 2, 1] (exampleIndex i)) = wSpace ![2, 2, 1] 1 ∧
      (∀ j, toEuclideanLin ((2 * Complex.I) • lMatrix ![2, 2, 1] (5 / 2)) (monoVec ![2, 2, 1] (exampleIndex j)) =
        ∑ i, exampleMatrix i j • monoVec ![2, 2, 1] (exampleIndex i)) ∧ exampleMatrix.rank = 3 := by
  refine ⟨Icpt.example_indep, Icpt.example_span, fun j => ?_, Icpt.example_rank⟩
  rw [lMatrix_eq]
  exact Icpt.example_columns j

end ThreeSpin

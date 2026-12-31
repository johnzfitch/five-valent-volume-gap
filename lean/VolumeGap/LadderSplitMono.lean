/-
"The Volume Gap at Five-Valent Vertices", Theorem 11.2: every singular value of the bipartite block of the
chain `J(κ)` is nondecreasing in `κ`.

`singularValues_le_of_scale` is the part of Ostrowski's inequality that the proof needs: if
`c ‖T Θ x‖² ≤ ‖T' x‖²` and `c' ‖x‖² ≤ ‖Θ x‖²` with `c c' ≥ 1`, then every singular value of `T'` is at least the
one of `T` with the same number.
-/
import VolumeGap.LadderSplitDefs
import Mathlib.Analysis.InnerProductSpace.SingularValues

namespace VolumeGap

open Matrix Finset Module

section General

variable {E F F' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']

/-- The singular value decomposition of the norm: `‖T x‖² = ∑ σ_i² ⟨b_i, x⟩²`. -/
lemma exists_singular_basis (T : E →ₗ[ℝ] F) : ∃ b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E,
    ∀ x, ‖T x‖ ^ 2 = ∑ i : Fin (finrank ℝ E), T.singularValues (i : ℕ) ^ 2 * (b.repr x i) ^ 2 := by
  refine ⟨T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl, fun x => ?_⟩
  set b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl with hb
  have h1 : ‖T x‖ ^ 2 = inner ℝ x ((LinearMap.adjoint T ∘ₗ T) x) := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [h1, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  have h2 := T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply rfl x i
  rw [← hb] at h2
  rw [T.sq_singularValues_fin rfl i]
  change b.repr _ i * b.repr x i = _
  rw [h2]
  simp only [RCLike.ofReal_real_eq_id, id]
  ring

theorem singularValues_le_of_scale (T : E →ₗ[ℝ] F) (T' : E →ₗ[ℝ] F') (Θ : E ≃ₗ[ℝ] E) {c c' : ℝ}
    (hc : 0 ≤ c) (hcc : 1 ≤ c * c') (h1 : ∀ x, c * ‖T (Θ x)‖ ^ 2 ≤ ‖T' x‖ ^ 2)
    (h2 : ∀ x, c' * ‖x‖ ^ 2 ≤ ‖Θ x‖ ^ 2) (k : ℕ) : T.singularValues k ≤ T'.singularValues k := by
  rcases Nat.lt_or_ge k (finrank ℝ E) with hk | hk
  swap
  · rw [T.singularValues_of_finrank_le hk, T'.singularValues_of_finrank_le hk]
  obtain ⟨b, hb⟩ := exists_singular_basis T
  obtain ⟨b', hb'⟩ := exists_singular_basis T'
  -- `u` in the span of `b 0, …, b k` such that `x = Θ⁻¹ u` is orthogonal to `b' 0, …, b' (k - 1)`
  let f : (Fin (k + 1) → ℝ) →ₗ[ℝ] E :=
    Fintype.linearCombination ℝ fun i : Fin (k + 1) => b ⟨i, by omega⟩
  let g : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    LinearMap.pi fun j => (LinearMap.proj ⟨j, by omega⟩ : (Fin (finrank ℝ E) → ℝ) →ₗ[ℝ] ℝ) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ E) → ℝ)).toLinearMap ∘ₗ
        b'.repr.toLinearEquiv.toLinearMap ∘ₗ Θ.symm.toLinearMap ∘ₗ f
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := g) (by simp))
  have hrep : ∀ i : Fin (finrank ℝ E), b.repr (f a) i = if h : (i : ℕ) < k + 1 then a ⟨i, h⟩ else 0 := by
    intro i
    simp only [f, Fintype.linearCombination_apply, map_sum, map_smul, b.repr_self]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Fin.ext_iff]
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨i, h⟩]
      · simp
      · intro j hj
        exact ite_eq_right fun h' => hj (Fin.ext h'.symm)
    · exact sum_eq_zero fun j _ => ite_eq_right fun h' => h (by omega)
  set u := f a with hu
  set x := Θ.symm u with hx
  have hu0 : u ≠ 0 := by
    intro h
    refine ha0 (funext fun i => ?_)
    have h3 := hrep ⟨i, by omega⟩
    rw [h, map_zero, dite_eq_left i.2] at h3
    exact h3.symm
  have hx0 : x ≠ 0 := fun h => hu0 (by rw [← Θ.apply_symm_apply u, ← hx, h, map_zero])
  have hxr : ∀ j : Fin (finrank ℝ E), (j : ℕ) < k → b'.repr x j = 0 := fun j hj =>
    congrFun (LinearMap.mem_ker.1 ha) ⟨j, hj⟩
  have norm_eq : ∀ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E) (y : E),
      ‖y‖ ^ 2 = ∑ i, (b.repr y i) ^ 2 := fun b y => by
    rw [← b.repr.norm_map y, EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have e1 : T.singularValues k ^ 2 * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2 := by
    rw [hb, norm_eq b, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : (i : ℕ) < k + 1
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T.singularValues_nonneg _)
        (T.singularValues_antitone (by omega)) 2) (sq_nonneg _)
    · rw [hrep, dite_eq_right h]; simp
  have e2 : ‖T' x‖ ^ 2 ≤ T'.singularValues k ^ 2 * ‖x‖ ^ 2 := by
    rw [hb', norm_eq b', mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : (i : ℕ) < k
    · rw [hxr i h]; simp
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (T'.singularValues_nonneg _)
        (T'.singularValues_antitone (by omega)) 2) (sq_nonneg _)
  have e3 := h1 x
  have e4 := h2 x
  rw [hx, Θ.apply_symm_apply, ← hx] at e3 e4
  have hxp : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx0; positivity
  have e5 : T.singularValues k ^ 2 * ‖x‖ ^ 2 ≤ T'.singularValues k ^ 2 * ‖x‖ ^ 2 := by
    calc T.singularValues k ^ 2 * ‖x‖ ^ 2 ≤ T.singularValues k ^ 2 * ((c * c') * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hxp.le hcc) (sq_nonneg _)
      _ = c * (T.singularValues k ^ 2 * (c' * ‖x‖ ^ 2)) := by ring
      _ ≤ c * (T.singularValues k ^ 2 * ‖u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e4 (sq_nonneg _)) hc
      _ ≤ c * ‖T u‖ ^ 2 := mul_le_mul_of_nonneg_left e1 hc
      _ ≤ _ := e3.trans e2
  exact le_of_sq_le_sq (le_of_mul_le_mul_right e5 hxp) (T'.singularValues_nonneg _)

end General

/-- Weights that decrease along each parity up to the sites `m`, `m + 1` and increase after them. -/
lemma parity_min {θ : ℕ → ℝ} {N m : ℕ} (h1 : ∀ j < m, θ (j + 2) ≤ θ j)
    (h2 : ∀ j, m ≤ j → j + 2 ≤ N → θ j ≤ θ (j + 2)) {i : ℕ} (hi : i ≤ N) :
    (i % 2 = m % 2 → θ m ≤ θ i) ∧ (i % 2 ≠ m % 2 → θ (m + 1) ≤ θ i) := by
  have up : ∀ q r : ℕ, m ≤ q → q + 2 * r ≤ N → θ q ≤ θ (q + 2 * r) := by
    intro q r hq
    induction r with
    | zero => intro _; exact le_rfl
    | succ r ih => intro h; exact (ih (by omega)).trans (h2 (q + 2 * r) (by omega) (by omega))
  have dn : ∀ q r : ℕ, q + 2 * r ≤ m + 1 → θ (q + 2 * r) ≤ θ q := by
    intro q r
    induction r with
    | zero => intro _; exact le_rfl
    | succ r ih => intro h; exact (h1 (q + 2 * r) (by omega)).trans (ih (by omega))
  constructor <;> intro hp
  · rcases Nat.le_total m i with h | h
    · obtain ⟨r, rfl⟩ : ∃ r, i = m + 2 * r := ⟨(i - m) / 2, by omega⟩
      exact up m r le_rfl hi
    · obtain ⟨r, rfl⟩ : ∃ r, m = i + 2 * r := ⟨(m - i) / 2, by omega⟩
      exact dn i r (by omega)
  · rcases Nat.le_total (m + 1) i with h | h
    · obtain ⟨r, rfl⟩ : ∃ r, i = m + 1 + 2 * r := ⟨(i - (m + 1)) / 2, by omega⟩
      exact up (m + 1) r (by omega) hi
    · obtain ⟨r, hr⟩ : ∃ r, m + 1 = i + 2 * r := ⟨(m + 1 - i) / 2, by omega⟩
      rw [hr]; exact dn i r (by omega)

/-- The proof of `ladderBlock_singularValues_mono`. -/
theorem ladderBlock_singularValues_mono_aux (N : ℕ) {κ κ' : ℝ}
    (h0 : (N : ℝ) / 2 * ((N : ℝ) / 2 - 1) / 4 < κ) (h : κ ≤ κ') (k : ℕ) :
    (toEuclideanLin (ladderBlock N κ)).singularValues k ≤
      (toEuclideanLin (ladderBlock N κ')).singularValues k := by
  classical
  -- the ratio of the links between the sites `j` and `j + 1`
  let q : ℕ → ℝ := fun j => ((j : ℝ) - N / 2) * ((j : ℝ) - N / 2 + 1) / 4
  let ρ : ℕ → ℝ := fun j => √(κ' - q j) / √(κ - q j)
  let θ : ℕ → ℝ := fun j => Nat.rec 1 (fun j x => ρ j / x) j
  have hθ : ∀ j, θ (j + 1) = ρ j / θ j := fun j => rfl
  have hq : ∀ j < N, 0 < κ - q j := by
    intro j hj
    have h1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    have h2 : (0 : ℝ) ≤ j := j.cast_nonneg
    have : 0 ≤ (j : ℝ) * (N - 1 - j) := mul_nonneg h2 (by linarith)
    simp only [q]
    nlinarith
  have hq' : ∀ j < N, 0 < κ' - q j := fun j hj => by linarith [hq j hj]
  have hρ1 : ∀ j < N, 1 ≤ ρ j := fun j hj => by
    rw [one_le_div (Real.sqrt_pos.2 (hq j hj))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hθ0 : ∀ j ≤ N, 0 < θ j := by
    intro j
    induction j with
    | zero => intro _; exact one_pos
    | succ j ih => intro hj; rw [hθ]; exact div_pos (one_pos.trans_le (hρ1 j hj)) (ih (by omega))
  have hθm : ∀ j < N, θ j * θ (j + 1) = ρ j := fun j hj => by
    rw [hθ, mul_div_cancel₀ _ (hθ0 j hj.le).ne']
  -- comparison of neighbouring ratios
  have hρc : ∀ i j, i < N → j < N → q i ≤ q j → ρ i ≤ ρ j := by
    intro i j hi hj hij
    simp only [ρ]
    rw [← Real.sqrt_div' _ (hq i hi).le, ← Real.sqrt_div' _ (hq j hj).le]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (hq i hi) (hq j hj)]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hij)]
  have hθ2 : ∀ j, j + 1 < N → θ (j + 2) = ρ (j + 1) / ρ j * θ j := fun j hj => by
    have h1 := (hθ0 j (by omega)).ne'
    have h2 := (one_pos.trans_le (hρ1 j (by omega))).ne'
    rw [show j + 2 = j + 1 + 1 from rfl, hθ, hθ]
    field_simp
  have hqs : ∀ j : ℕ, q (j + 1) - q j = ((j : ℝ) + 1 - N / 2) / 2 := fun j => by
    simp only [q]; push_cast; ring
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- no column
    subst hN
    have : IsEmpty {i : Fin (0 + 1) // ¬Even (i : ℕ)} := ⟨fun i => i.2 (by have := i.1.2; simp)⟩
    rw [LinearMap.singularValues_of_finrank_le _ (by simp), LinearMap.singularValues_of_finrank_le _ (by simp)]
  set m : ℕ := (N - 1) / 2 with hm
  have hmin : ∀ i ≤ N, (i % 2 = m % 2 → θ m ≤ θ i) ∧ (i % 2 ≠ m % 2 → θ (m + 1) ≤ θ i) := by
    intro i hi
    refine parity_min (fun j hj => ?_) (fun j hj hjN => ?_) hi
    · rw [hθ2 j (by omega)]
      refine mul_le_of_le_one_left (hθ0 j (by omega)).le
        ((div_le_one (one_pos.trans_le (hρ1 j (by omega)))).2 (hρc _ _ (by omega) (by omega) ?_))
      have h1 : 2 * ((j : ℝ) + 1) ≤ N := by exact_mod_cast (by omega)
      linarith [hqs j]
    · rw [hθ2 j (by omega)]
      refine le_mul_of_one_le_left (hθ0 j (by omega)).le
        ((one_le_div (one_pos.trans_le (hρ1 j (by omega)))).2 (hρc _ _ (by omega) (by omega) ?_))
      have h1 : (N : ℝ) ≤ 2 * ((j : ℝ) + 1) := by exact_mod_cast (by omega)
      linarith [hqs j]
  obtain ⟨c, c', hc, hc', hcc, hE, hO⟩ : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ 1 ≤ c * c' ∧
      (∀ i ≤ N, Even i → c ≤ θ i) ∧ ∀ i ≤ N, ¬Even i → c' ≤ θ i := by
    have p1 := hθ0 m (by omega)
    have p2 := hθ0 (m + 1) (by omega)
    have p3 : 1 ≤ θ m * θ (m + 1) := by rw [hθm m (by omega)]; exact hρ1 m (by omega)
    rcases Nat.even_or_odd m with hm2 | hm2
    · refine ⟨_, _, p1, p2, p3, fun i hi he => (hmin i hi).1 ?_, fun i hi he => (hmin i hi).2 ?_⟩
      · rw [Nat.even_iff] at he hm2; omega
      · rw [Nat.even_iff] at he hm2; omega
    · refine ⟨_, _, p2, p1, by rwa [mul_comm], fun i hi he => (hmin i hi).2 ?_, fun i hi he => (hmin i hi).1 ?_⟩
      · rw [Nat.odd_iff] at hm2; rw [Nat.even_iff] at he; omega
      · rw [Nat.odd_iff] at hm2; rw [Nat.even_iff] at he; omega
  -- `J(κ') = Θ J(κ) Θ`
  have hJ : ∀ i j : Fin (N + 1), ladderChain N κ' i j = θ i * ladderChain N κ i j * θ j := by
    have key : ∀ j < N, ladderLink κ' (((j + 1 : ℕ) : ℝ) - 1 - N / 2) =
        θ j * ladderLink κ (((j + 1 : ℕ) : ℝ) - 1 - N / 2) * θ (j + 1) := by
      intro j hj
      have e : ((j + 1 : ℕ) : ℝ) - 1 - N / 2 = (j : ℝ) - N / 2 := by push_cast; ring
      have e' := (Real.sqrt_pos.2 (hq j hj)).ne'
      rw [mul_right_comm, hθm j hj, e]
      simp only [ρ, ladderLink]
      exact (div_mul_cancel₀ _ e').symm
    intro i j
    simp only [ladderChain, jacobi]
    split_ifs with h1 h2
    · rw [h1]; exact key i (by omega)
    · rw [h2, key j (by omega)]; ring
    · ring
  let Θ : EuclideanSpace ℝ {i : Fin (N + 1) // ¬Even (i : ℕ)} ≃ₗ[ℝ]
      EuclideanSpace ℝ {i : Fin (N + 1) // ¬Even (i : ℕ)} :=
    LinearEquiv.ofInjectiveEndo (toEuclideanLin (diagonal fun i => θ (i : Fin (N + 1)))) (by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      refine PiLp.ext fun i => ?_
      have h1 := congrFun (congrArg WithLp.ofLp hx) i
      change ((diagonal fun i : {i : Fin (N + 1) // ¬Even (i : ℕ)} => θ (i : Fin (N + 1))) *ᵥ x.ofLp) i = 0 at h1
      rw [mulVec_diagonal] at h1
      exact (mul_eq_zero.1 h1).resolve_left (hθ0 _ (by have := i.1.2; omega)).ne')
  have hΘ : ∀ x i, (Θ x) i = θ (i : Fin (N + 1)) * x i := fun x i => by
    change ((diagonal fun i : {i : Fin (N + 1) // ¬Even (i : ℕ)} => θ (i : Fin (N + 1))) *ᵥ x.ofLp) i = _
    rw [mulVec_diagonal]
  have hns : ∀ {ι : Type} [Fintype ι] (x : EuclideanSpace ℝ ι), ‖x‖ ^ 2 = ∑ i, x i ^ 2 := fun x => by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  refine singularValues_le_of_scale _ _ Θ (c := c ^ 2) (c' := c' ^ 2) (sq_nonneg _) ?_ (fun x => ?_)
    (fun x => ?_) k
  · rw [← mul_pow]; exact one_le_pow₀ hcc
  · rw [hns, hns, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h1 : (toEuclideanLin (ladderBlock N κ') x) i =
        θ (i : Fin (N + 1)) * (toEuclideanLin (ladderBlock N κ) (Θ x)) i := by
      change ∑ j, ladderBlock N κ' i j * x j = θ (i : Fin (N + 1)) * ∑ j, ladderBlock N κ i j * (Θ x) j
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [hΘ]
      change ladderChain N κ' i j * _ = _ * (ladderChain N κ i j * _)
      rw [hJ]; ring
    rw [h1, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hE _ (by have := i.1.2; omega) i.2) 2)
      (sq_nonneg _)
  · rw [hns, hns, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [hΘ, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc'.le (hO _ (by have := i.1.2; omega) i.2) 2)
      (sq_nonneg _)

end VolumeGap

/-
Helpers for `ThreeSpin.Intercept`: the eigenvalues of `H U + K + O(1/H)` near `H ν`, as a list with
multiplicities (`cluster`).
-/
import ThreeSpin.InterceptSpec

namespace ThreeSpin

namespace Icpt

open Finset Module Module.End

/-! ### Lists -/

/-- A block of an increasing list, found from the counts. -/
lemma window {n m p₁ p₂ : ℕ} {f : Fin n → ℝ} {κ : Fin m → ℝ} (hf : Monotone f) (hκ : Monotone κ)
    (hn : p₁ + m + p₂ = n) {E D c : ℝ} (h1 : ∀ y ≤ D, p₂ + #{j | y + E < κ j} ≤ #{i | c + y < f i})
    (h2 : ∀ y, -D ≤ y → p₁ + #{j | κ j < y - E} ≤ #{i | f i < c + y}) (hE : ∀ j, |κ j| + E ≤ D)
    (hE0 : 0 ≤ E) : ∃ q : Fin m → ℝ, Monotone q ∧ (∀ x, |x - c| ≤ D → #{j | q j = x} = #{i | f i = x}) ∧
      ∀ j, |q j - c - κ j| ≤ E := by
  subst hn
  let e : Fin m → Fin (p₁ + m + p₂) := fun j => ⟨p₁ + j, by omega⟩
  have he' : ∀ j, ((e j : Fin (p₁ + m + p₂)) : ℕ) = p₁ + j := fun _ => rfl
  refine ⟨fun j => f (e j), fun i j hij => hf (Fin.mk_le_mk.2 (by have : (i : ℕ) ≤ j := hij; omega)), ?_, ?_⟩
  · intro x hx
    rw [abs_le] at hx
    refine card_bij (fun j _ => e j) (fun j hj => by simpa using hj)
      (fun i _ j _ hij => Fin.ext (by have := congrArg Fin.val hij; simp only [e] at this; omega)) fun i hi => ?_
    have hi' : f i = x := by simpa using hi
    have a1 : p₁ ≤ i := by
      by_contra hlt
      have k1 := h2 (-D) le_rfl
      have k2 : #{i' | f i' < c + -D} ≤ #(Iio i) := card_le_card fun i' h' => by
        rw [mem_filter] at h'
        rw [mem_Iio]
        by_contra hge
        have := hf (not_lt.1 hge)
        linarith [h'.2]
      rw [Fin.card_Iio] at k2
      omega
    have a2 : (i : ℕ) < p₁ + m := by
      by_contra hlt
      have k1 := h1 D le_rfl
      have k2 : #{i' | c + D < f i'} ≤ #(Ioi i) := card_le_card fun i' h' => by
        rw [mem_filter] at h'
        rw [mem_Ioi]
        by_contra hge
        have := hf (not_lt.1 hge)
        linarith [h'.2]
      rw [Fin.card_Ioi] at k2
      omega
    refine ⟨⟨i - p₁, by omega⟩, ?_, Fin.ext (by simp only [e]; omega)⟩
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [← hi']
    exact congrArg f (Fin.ext (by change p₁ + ((i : ℕ) - p₁) = i; omega))
  · intro j
    have hj := j.2
    have hκj := abs_le.1 (show |κ j| ≤ D - E by linarith [hE j])
    rw [abs_le]
    constructor
    · by_contra hlt
      have k1 := h1 (f (e j) - c) (by linarith)
      have k2 : #{i' | c + (f (e j) - c) < f i'} ≤ #(Ioi (e j)) := card_le_card fun i' h' => by
        rw [mem_filter] at h'
        rw [mem_Ioi]
        by_contra hge
        have := hf (not_lt.1 hge)
        linarith [h'.2]
      have k3 : #(Ici j) ≤ #{j' | f (e j) - c + E < κ j'} := card_le_card fun j' h' => by
        rw [mem_Ici] at h'
        rw [mem_filter]
        exact ⟨mem_univ _, by have := hκ h'; linarith⟩
      rw [Fin.card_Ioi] at k2
      rw [Fin.card_Ici] at k3
      rw [he'] at k2
      omega
    · by_contra hlt
      have k1 := h2 (f (e j) - c) (by linarith)
      have k2 : #{i' | f i' < c + (f (e j) - c)} ≤ #(Iio (e j)) := card_le_card fun i' h' => by
        rw [mem_filter] at h'
        rw [mem_Iio]
        by_contra hge
        have := hf (not_lt.1 hge)
        linarith [h'.2]
      have k3 : #(Iic j) ≤ #{j' | κ j' < f (e j) - c - E} := card_le_card fun j' h' => by
        rw [mem_Iic] at h'
        rw [mem_filter]
        exact ⟨mem_univ _, by have := hκ h'; linarith⟩
      rw [Fin.card_Iio] at k2
      rw [Fin.card_Iic] at k3
      rw [he'] at k2
      omega

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The eigenvalues of a symmetric operator in increasing order. -/
lemma exists_list {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) : ∃ (f : Fin (finrank ℂ V) → ℝ)
    (d : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V), Monotone f ∧ (∀ i, T (d i) = (f i : ℂ) • d i) ∧
      ∀ x : ℝ, #{i | f i = x} = finrank ℂ ↥(eigenspace T (x : ℂ)) := by
  refine ⟨fun i => hT.eigenvalues rfl i.rev, (hT.eigenvectorBasis rfl).reindex Fin.revPerm,
    fun i j hij => hT.eigenvalues_antitone rfl (Fin.rev_le_rev.2 hij), fun i => ?_, fun x => ?_⟩
  · rw [OrthonormalBasis.reindex_apply]
    exact hT.apply_eigenvectorBasis rfl _
  · rw [← hT.card_filter_eigenvalues_eq rfl]
    refine card_equiv Fin.revPerm fun i => ?_
    simp

/-! ### The compression -/

/-- The projection onto `L` as a linear map. -/
noncomputable abbrev prj (L : Submodule ℂ V) : V →ₗ[ℂ] V := (L.starProjection : V →L[ℂ] V)

/-- `P K P` on the range of `P`. -/
noncomputable def cmp (K : V →ₗ[ℂ] V) (L : Submodule ℂ V) : L →ₗ[ℂ] L :=
  (L.orthogonalProjectionOnto : V →ₗ[ℂ] L) ∘ₗ K ∘ₗ L.subtype

lemma cmp_coe (K : V →ₗ[ℂ] V) (L : Submodule ℂ V) (v : L) : ((cmp K L v : L) : V) = prj L (K v) := rfl

lemma cmp_inner (K : V →ₗ[ℂ] V) (L : Submodule ℂ V) (v w : L) :
    inner ℂ v (cmp K L w) = inner ℂ (v : V) (K w) := by
  rw [Submodule.coe_inner, cmp_coe]
  change inner ℂ (v : V) (L.starProjection (K w)) = _
  rw [← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 v.2]

lemma cmp_symm {K : V →ₗ[ℂ] V} (hK : K.IsSymmetric) (L : Submodule ℂ V) : (cmp K L).IsSymmetric := by
  intro v w
  rw [cmp_inner, ← inner_conj_symm, cmp_inner, inner_conj_symm, hK]

lemma cmp_eigen (K : V →ₗ[ℂ] V) (L : Submodule ℂ V) (x : ℂ) : finrank ℂ ↥(eigenspace (cmp K L) x) =
    finrank ℂ ↥(L ⊓ LinearMap.ker (prj L ∘ₗ K ∘ₗ prj L - x • LinearMap.id)) := by
  have e : (eigenspace (cmp K L) x).map L.subtype =
      L ⊓ LinearMap.ker (prj L ∘ₗ K ∘ₗ prj L - x • LinearMap.id) := by
    have hP : ∀ v ∈ L, prj L v = v := fun v hv => Submodule.starProjection_eq_self_iff.2 hv
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w.2, ?_⟩
      have h1 := congrArg Subtype.val (mem_eigenspace_iff.1 hw)
      rw [cmp_coe] at h1
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      change prj L (K (prj L (w : V))) = x • (w : V)
      rw [hP _ w.2, h1]; rfl
    · rintro ⟨h1, h2⟩
      refine ⟨⟨v, h1⟩, mem_eigenspace_iff.2 (Subtype.ext ?_), rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
      change prj L (K (prj L v)) = x • v at h2
      rw [hP _ h1] at h2
      rw [cmp_coe]; exact h2
  rw [← e]
  exact (Submodule.equivMapOfInjective _ L.injective_subtype _).finrank_eq

/-! ### The cluster -/

lemma exists_bound (K : V →ₗ[ℂ] V) : ∃ N : ℝ, 0 ≤ N ∧ ∀ v, ‖K v‖ ≤ N * ‖v‖ :=
  ⟨‖LinearMap.toContinuousLinearMap K‖, norm_nonneg _, fun v => (LinearMap.toContinuousLinearMap K).le_opNorm v⟩

/-- A gap a little larger than `δ`. -/
lemma exists_gap {n : ℕ} {μ : Fin n → ℝ} {ν δ : ℝ} (h : ∀ i, μ i ≠ ν → δ < |μ i - ν|) :
    ∃ g, δ < g ∧ ∀ i, μ i ≠ ν → g ≤ |μ i - ν| := by
  by_cases hs : (univ.filter fun i => μ i ≠ ν).Nonempty
  · refine ⟨(univ.filter fun i => μ i ≠ ν).inf' hs fun i => |μ i - ν|, ?_, fun i hi => ?_⟩
    · rw [lt_inf'_iff]
      exact fun i hi => h i (mem_filter.1 hi).2
    · exact inf'_le (fun i => |μ i - ν|) (mem_filter.2 ⟨mem_univ _, hi⟩)
  · refine ⟨δ + 1, by linarith, fun i hi => absurd ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩⟩ hs⟩

/-- **The cluster of eigenvalues near `H ν`.** `κ` lists the eigenvalues of `P K P` on the range of the
projection `P` onto the eigenspace of `U` at `ν`; no other eigenvalue of `U` has a distance `≤ δ` from `ν`. -/
theorem cluster {U K : V →ₗ[ℂ] V} (hU : U.IsSymmetric) (hK : K.IsSymmetric) {ν δ : ℝ} (hδ : 0 < δ)
    (hiso : ∀ μ : ℝ, HasEigenvalue U (μ : ℂ) → μ ≠ ν → δ < |μ - ν|) {m : ℕ} {κ : Fin m → ℝ} (hκ : Monotone κ)
    (hκc : ∀ x : ℝ, #{i | κ i = x} = finrank ℂ ↥(eigenspace U (ν : ℂ) ⊓ LinearMap.ker
      (prj (eigenspace U (ν : ℂ)) ∘ₗ K ∘ₗ prj (eigenspace U (ν : ℂ)) - (x : ℂ) • LinearMap.id)))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧ ∀ H, H₀ ≤ H → ∀ h : V →ₗ[ℂ] V, h.IsSymmetric →
      (∀ v, ‖h v - (H : ℂ) • U v - K v‖ ≤ C₀ / H * ‖v‖) → ∃ q : Fin m → ℝ, Monotone q ∧
        (∀ i, |q i - H * ν| ≤ δ * H) ∧
        (∀ x : ℝ, |x - H * ν| ≤ δ * H → #{i | q i = x} = finrank ℂ ↥(eigenspace h (x : ℂ))) ∧
        ∀ i, |q i - H * ν - κ i| ≤ C / H := by
  obtain ⟨μ, b, hμ, hb, hμc⟩ := exists_list hU
  obtain ⟨κ', c, hκ', hc, hκc'⟩ := exists_list (cmp_symm hK (eigenspace U (ν : ℂ)))
  obtain ⟨e, he⟩ := list_unique hκ hκ' fun x => by rw [hκc, hκc', cmp_eigen]
  have hμe : ∀ i, HasEigenvalue U (μ i : ℂ) := fun i =>
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 (hb i), b.orthonormal.ne_zero i⟩
  obtain ⟨g, hg, hg'⟩ := exists_gap (μ := μ) (ν := ν) (δ := δ) fun i => hiso _ (hμe i)
  obtain ⟨N, hN0, hN⟩ := exists_bound K
  obtain ⟨B, hB⟩ : ∃ B, ∀ j, |κ j| ≤ B := by
    refine ⟨∑ j, |κ j|, fun j => single_le_sum (f := fun j => |κ j|) (fun _ _ => abs_nonneg _) (mem_univ j)⟩
  set γ := g - δ with hγ
  have hγ0 : 0 < γ := sub_pos.2 hg
  set C := C₀ + 2 * N ^ 2 / γ + 1 with hC
  have hCpos : 0 < C := by positivity
  refine ⟨C, 1 + 2 * (N + C₀) / γ + (|B| + C) / δ, hCpos, by positivity, fun H hH h hh hε => ?_⟩
  have p1 : 0 ≤ 2 * (N + C₀) / γ := by positivity
  have p2 : 0 ≤ (|B| + C) / δ := by positivity
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hH2 : 2 * (N + C₀) ≤ H * γ := by
    have : 2 * (N + C₀) / γ ≤ H := by linarith
    rwa [div_le_iff₀ hγ0] at this
  have hH3 : |B| + C ≤ H * δ := by
    have : (|B| + C) / δ ≤ H := by linarith
    rwa [div_le_iff₀ hδ] at this
  have hCH : C / H ≤ C := div_le_self hCpos.le hH1
  have hC₀H : C₀ / H ≤ C₀ := div_le_self hC₀ hH1
  have hlt : C₀ / H < C / H := by
    refine div_lt_div_of_pos_right ?_ hH0
    have : 0 ≤ 2 * N ^ 2 / γ := by positivity
    linarith
  have hgap : N ^ 2 < (C / H - C₀ / H) * (H * (g - δ) - N - C₀ / H) := by
    have k1 : H * γ / 2 ≤ H * (g - δ) - N - C₀ / H := by rw [← hγ]; linarith
    have k2 : C / H - C₀ / H = (2 * N ^ 2 / γ + 1) / H := by rw [← sub_div]; congr 1; rw [hC]; ring
    calc N ^ 2 < N ^ 2 + γ / 2 := by linarith
      _ = (C / H - C₀ / H) * (H * γ / 2) := by rw [k2]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left k1 (by linarith)
  obtain ⟨f, d, hf, hd, hfc⟩ := exists_list hh
  have hup : ∀ i, ν < μ i → ν + g ≤ μ i := fun i hi => by
    have := hg' i hi.ne'
    rw [abs_of_pos (by linarith)] at this; linarith
  have hlo : ∀ i, μ i < ν → μ i ≤ ν - g := fun i hi => by
    have := hg' i hi.ne
    rw [abs_of_neg (by linarith)] at this; linarith
  have hcount : #{i | μ i < ν} + m + #{i | ν < μ i} = finrank ℂ V := by
    have k1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (finrank ℂ V)))) fun i => μ i < ν
    have k2 := card_filter_add_card_filter_not (s := univ.filter fun i : Fin (finrank ℂ V) => ¬μ i < ν)
      fun i => ν < μ i
    rw [filter_filter, filter_filter] at k2
    have k3 : (univ.filter fun i : Fin (finrank ℂ V) => ¬μ i < ν ∧ ν < μ i) = univ.filter fun i => ν < μ i :=
      filter_congr fun i _ => ⟨fun h => h.2, fun h => ⟨not_lt.2 h.le, h⟩⟩
    have k4 : (univ.filter fun i : Fin (finrank ℂ V) => ¬μ i < ν ∧ ¬ν < μ i) = univ.filter fun i => μ i = ν :=
      filter_congr fun i _ => ⟨fun h => le_antisymm (not_lt.1 h.2) (not_lt.1 h.1),
        fun h => ⟨h.not_lt, h.not_gt⟩⟩
    rw [k3, k4, hμc, ← e] at k2
    rw [card_univ, Fintype.card_fin] at k1
    omega
  have hcast : ∀ p : ℝ → Prop, ∀ [DecidablePred p], #{j | p (κ j)} = #{j | p (κ' j)} := by
    intro p _
    subst e
    refine congrArg card (filter_congr fun j _ => ?_)
    rw [he j]; rfl
  obtain ⟨q, q1, q2, q3⟩ := window (E := C / H) (D := δ * H) (c := H * ν) hf hκ hcount
    (fun y hy => by
      rw [hcast fun t => y + C / H < t]
      exact compare_gt hU hK hh b hb (cmp_symm hK _) (cmp_inner K _) c hc d hd hH0.le hup hN hε hy hlt hgap)
    (fun y hy => by
      rw [hcast fun t => t < y - C / H]
      exact compare_lt hU hK hh b hb (cmp_symm hK _) (cmp_inner K _) c hc d hd hH0.le hlo hN hε hy hlt hgap)
    (fun j => by linarith [hB j, le_abs_self B]) (by positivity)
  refine ⟨q, q1, fun i => ?_, fun x hx => (q2 x hx).trans (hfc x), q3⟩
  have k1 := q3 i
  have k2 := hB i
  have k3 := le_abs_self B
  calc |q i - H * ν| = |(q i - H * ν - κ i) + κ i| := by congr 1; ring
    _ ≤ |q i - H * ν - κ i| + |κ i| := abs_add_le _ _
    _ ≤ δ * H := by linarith

end Icpt

end ThreeSpin

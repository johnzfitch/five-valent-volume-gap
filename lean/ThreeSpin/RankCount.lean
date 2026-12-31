/-
Helper for Proposition 2.2: the dimension of the kernel on the sources, for every matrix which is
`D (X ⊗ 1 + 1 ⊗ Y) D` in the indices of the two chains, and the nullity.

* `GridModel.ext`: the vector `D w` as a function of the two indices;
* `GridModel.finrank_classKer`: the dimension is `0` for mixed parities and `w - (A - min(B, C))`
  otherwise, `w` the number of the sources in the row `ℓ = m` (natural subtraction).
-/
import ThreeSpin.RankMarch
import ThreeSpin.RankNull

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

/-- The indices `j` of the sources in the first row. -/
def rowWindow (b c a : ℕ) (M : ℤ) : Finset ℕ :=
  (range (a + 1)).filter fun j => (0, j) ∈ idxSites b c a M ∧ idxCol b c a M (0, j) = false

/-- The factors `-node l - node k` vanish exactly for `k + l = (a + min(b, c))/2`. -/
lemma nodeProd_eq_zero_iff {b c a l : ℕ} :
    nodeProd (idxN b c) (-starkNode (a + 1) l) = 0 ↔ ∃ k ≤ min b c, 2 * k + 2 * l = a + min b c := by
  unfold nodeProd
  rw [prod_eq_zero_iff]
  have e : ∀ k : ℕ, -starkNode (a + 1) l - starkNode (idxN b c) k = 0 ↔ 2 * k + 2 * l = a + min b c :=
    fun k => by
      have : -starkNode (a + 1) l - starkNode (idxN b c) k =
          ((a + min b c : ℕ) : ℝ) - ((2 * k + 2 * l : ℕ) : ℝ) := by
        unfold starkNode idxN; push_cast; ring
      rw [this, sub_eq_zero, Nat.cast_inj]
      exact eq_comm
  refine exists_congr fun k => ?_
  rw [e, mem_range]
  exact and_congr_left' Nat.lt_succ_iff

namespace GridModel

variable {b c a : ℕ} {M : ℤ} {y : ℕ → ℝ} {A : Finset (ℤ × ℤ)} {T : Matrix A A ℝ}
  {pt : ℕ → ℕ → ℤ × ℤ} {D : ℤ × ℤ → ℝ}

/-- `D w` as a function of the two indices. -/
def ext (_ : GridModel b c a M y A T pt D) (w : A → ℝ) (i j : ℕ) : ℝ :=
  if h : pt i j ∈ A then D (pt i j) * w ⟨pt i j, h⟩ else 0

variable (G : GridModel b c a M y A T pt D)

include G

lemma ext_of_mem (w : A → ℝ) {i j : ℕ} (h : pt i j ∈ A) : G.ext w i j = D (pt i j) * w ⟨pt i j, h⟩ :=
  dite_eq_left h

lemma ext_of_notMem (w : A → ℝ) {i j : ℕ} (h : pt i j ∉ A) : G.ext w i j = 0 := dite_eq_right h

lemma mulVec_apply (w : A → ℝ) {i j : ℕ} (h : pt i j ∈ A) :
    (T *ᵥ w) ⟨pt i j, h⟩ = D (pt i j) * idxOp (idxN b c) (idxM b c) y (G.ext w) i j := G.op w i j h

/-- Every function on the retained indices comes from a vector. -/
lemma exists_ext {f : ℕ → ℕ → ℝ} (hf : ∀ i j, f i j ≠ 0 → (i, j) ∈ idxSites b c a M) :
    ∃ w : A → ℝ, G.ext w = f := by
  choose I J hIJ using G.surj
  refine ⟨fun p => f (I p p.2) (J p p.2) / D p, funext fun i => funext fun j => ?_⟩
  by_cases h : pt i j ∈ A
  · rw [G.ext_of_mem _ h]
    obtain ⟨e1, e2⟩ := G.inj _ _ _ _ (hIJ _ h)
    have := (G.pos _ h).ne'
    simp only [e1, e2]
    field_simp
  · rw [G.ext_of_notMem _ h]
    by_contra h0
    exact h ((G.mem i j).2 (hf i j (Ne.symm h0)))

lemma ext_injective {w w' : A → ℝ} (h : G.ext w = G.ext w') : w = w' := by
  funext ⟨p, hp⟩
  obtain ⟨i, j, rfl⟩ := G.surj p hp
  have := congrFun (congrFun h i) j
  rw [G.ext_of_mem _ hp, G.ext_of_mem _ hp] at this
  exact mul_left_cancel₀ (G.pos _ hp).ne' this

/-- A vector on the sources, in the indices. -/
lemma ext_src {col : A → Bool} (hcol : ∀ i j h, col ⟨pt i j, h⟩ = idxCol b c a M (i, j)) {w : A → ℝ}
    (hw : ∀ p, col p = true → w p = 0) : IdxSrc b c a M (G.ext w) := fun i j h0 => by
  by_cases h : pt i j ∈ A
  · refine ⟨(G.mem i j).1 h, ?_⟩
    rw [← hcol i j h]
    by_contra h1
    rw [G.ext_of_mem _ h, hw _ (by simpa using h1), mul_zero] at h0
    exact h0 rfl
  · exact absurd (G.ext_of_notMem w h) h0

/-- The extension as a linear map. -/
lemma ext_linear : ∃ L : (A → ℝ) →ₗ[ℝ] (ℕ → ℕ → ℝ), ∀ w, L w = G.ext w :=
  ⟨{ toFun := G.ext
     map_add' := fun w w' => by
       funext i j
       by_cases h : pt i j ∈ A
       · simp only [Pi.add_apply, G.ext_of_mem _ h]; ring
       · simp only [Pi.add_apply, G.ext_of_notMem _ h]; ring
     map_smul' := fun r w => by
       funext i j
       by_cases h : pt i j ∈ A
       · simp only [Pi.smul_apply, G.ext_of_mem _ h, smul_eq_mul, RingHom.id_apply]; ring
       · simp only [Pi.smul_apply, G.ext_of_notMem _ h, smul_eq_mul, RingHom.id_apply]; ring },
    fun _ => rfl⟩

/-- **The dimension of the kernel on the sources.** -/
theorem finrank_classKer (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0) (hy : NodeChain a y)
    {col : A → Bool} (hcol : ∀ i j h, col ⟨pt i j, h⟩ = idxCol b c a M (i, j)) :
    Module.finrank ℝ (classKer T col) =
      if (a + b) % 2 = 1 then 0 else (rowWindow b c a M).card - (a - min b c) / 2 := by
  obtain ⟨hy0, χ, h1, h2, h3⟩ := hy
  obtain ⟨L, hL⟩ := G.ext_linear
  let R : classKer T col →ₗ[ℝ] (Fin (a + 1) → ℝ) :=
    { toFun := fun w j => L w.1 0 j
      map_add' := fun w w' => by funext j; simp
      map_smul' := fun r w => by funext j; simp }
  have hRe : ∀ w j, R w j = G.ext w.1 0 j := fun w j => by rw [← hL]; rfl
  have hsrc : ∀ w : classKer T col, IdxSrc b c a M (G.ext w.1) := fun w => G.ext_src hcol w.2.1
  have hsol : ∀ w : classKer T col, ∀ i j, i < idxN b c → j < a + 1 →
      idxOp (idxN b c) (idxM b c) y (G.ext w.1) i j = 0 := fun w i j hi hj => by
    by_cases h : (i, j) ∈ idxSites b c a M ∧ idxCol b c a M (i, j) = true
    · have hp := (G.mem i j).2 h.1
      have e := G.mulVec_apply w.1 hp
      rw [w.2.2] at e
      exact (mul_eq_zero.1 e.symm).resolve_left (G.pos _ hp).ne'
    · exact idxOp_eq_zero_of_not_target hbc hM (hsrc w) hi hj h
  have hinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    refine Subtype.ext (G.ext_injective ?_)
    have h0 := solution_unique h1 h3 (hsrc w) (hsol w) fun j => by rw [← hRe, hw]; rfl
    funext i j
    rw [h0 i j]
    by_cases h : pt i j ∈ A
    · rw [G.ext_of_mem _ h]; simp
    · rw [G.ext_of_notMem _ h]
  have hrange : ∀ φ, φ ∈ LinearMap.range R ↔ RowData b c a M χ φ := fun φ => by
    constructor
    · rintro ⟨w, rfl⟩
      have := rowData_of_solution h1 (hsrc w) (hsol w)
      have e : (fun j : Fin (a + 1) => G.ext w.1 0 j) = R w := funext fun j => (hRe w j).symm
      rwa [e] at this
    · intro hφ
      obtain ⟨f, hf, f1, f2⟩ := march_solution hbc hM h1 h3 hφ
      obtain ⟨w, hw⟩ := G.exists_ext fun i j h => (hf i j h).1
      refine ⟨⟨w, fun ⟨p, hp⟩ hc => ?_, funext fun ⟨p, hp⟩ => ?_⟩, funext fun j => ?_⟩
      · obtain ⟨i, j, rfl⟩ := G.surj p hp
        have e := G.ext_of_mem w hp
        rw [hw] at e
        have : f i j = 0 := by
          by_contra h0
          have := (hf i j h0).2
          rw [← hcol i j hp, hc] at this
          exact absurd this (by simp)
        rw [this] at e
        exact (mul_eq_zero.1 e.symm).resolve_left (G.pos _ hp).ne'
      · obtain ⟨i, j, rfl⟩ := G.surj p hp
        have := (mem_idxSites.1 ((G.mem i j).1 hp)).1
        rw [G.mulVec_apply w hp, hw, f2 i j this.1 this.2, mul_zero]; rfl
      · rw [hRe]; dsimp only; rw [hw, f1]
  rw [← LinearMap.finrank_range_of_inj hinj]
  split_ifs with hpar
  · have hbot : LinearMap.range R = ⊥ := by
      rw [eq_bot_iff]
      intro φ hφ
      have hφ := ((hrange φ).1 hφ).2
      have : ∀ l, χ l ⬝ᵥ φ = 0 := fun l => hφ l fun h => by
        obtain ⟨k, -, hk⟩ := nodeProd_eq_zero_iff.1 h
        omega
      refine (Submodule.mem_bot ℝ).2 (funext fun i => ?_)
      rw [expand_of_complete h3 φ i]; simp [this]
    rw [hbot, finrank_bot]
  · have hw : LinearMap.range R = windowSpace χ (rowWindow b c a M) ((a - min b c) / 2) := by
      ext φ
      rw [hrange]
      refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun l => ?_)
      · have : (j : ℕ) ∈ rowWindow b c a M ↔
            (0, (j : ℕ)) ∈ idxSites b c a M ∧ idxCol b c a M (0, (j : ℕ)) = false := by
          unfold rowWindow
          rw [mem_filter, mem_range]
          exact and_iff_right j.2
        rw [this]
      · have : nodeProd (idxN b c) (-starkNode (a + 1) l) ≠ 0 ↔
            ((l : ℕ) < (a - min b c) / 2 ∨ a < l + (a - min b c) / 2) := by
          rw [Ne, nodeProd_eq_zero_iff]
          have hl := l.2
          constructor
          · intro h
            by_contra hcon
            exact h ⟨(a + min b c) / 2 - l, by omega, by omega⟩
          · rintro h ⟨k, hk, hk'⟩
            omega
        rw [this]
    rw [hw]
    refine finrank_windowSpace hy0 h1 h2 h3 (by omega) (lo := (a + M - |(b : ℤ) - c|) / 2)
      (hi := (a + M + |(b : ℤ) - c|) / 2) (ρ := ((a + M + |(b : ℤ) - c|) / 2 + 1) % 2) fun j => ?_
    unfold rowWindow
    rw [mem_filter, mem_range, mem_idxSites]
    simp only [idxCol, decide_eq_false_iff_not]
    unfold idxL idxG idxN
    have := abs_cases ((b : ℤ) - c)
    constructor
    · rintro ⟨h1, ⟨⟨h2, h3⟩, h4, h5⟩, h6⟩
      refine ⟨h1, ?_, ?_, ?_⟩ <;> omega
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, ⟨⟨?_, h1⟩, ?_, ?_⟩, ?_⟩ <;> omega

/-- The two nullities of Proposition 2.2 are equal: the nullity of a grid matrix does not depend on
the links, only on the nodes of the second chain. -/
theorem nullity (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0) (hy : NodeChain a y)
    {col : A → Bool} (hcol : ∀ i j h, col ⟨pt i j, h⟩ = idxCol b c a M (i, j))
    (hT : ∀ p q, col p = col q → T p q = 0) :
    Module.finrank ℝ (LinearMap.ker (toLin' T)) +
      ((idxSites b c a M).filter fun q => idxCol b c a M q = false).card =
      ((idxSites b c a M).filter fun q => idxCol b c a M q = true).card + 2 *
        if (a + b) % 2 = 1 then 0 else (rowWindow b c a M).card - (a - min b c) / 2 := by
  have h := nullity_of_class G.symm hT
  rw [G.finrank_classKer hbc hM hy hcol] at h
  have e : ∀ s : Bool, Fintype.card {p // col p = s} =
      ((idxSites b c a M).filter fun q => idxCol b c a M q = s).card := fun s => by
    rw [← Fintype.card_coe]
    refine (Fintype.card_of_bijective (f := fun q : ((idxSites b c a M).filter
      fun q => idxCol b c a M q = s) => (⟨⟨pt q.1.1 q.1.2, (G.mem _ _).2 (mem_filter.1 q.2).1⟩, by
        rw [hcol]; exact (mem_filter.1 q.2).2⟩ : {p // col p = s})) ⟨fun q q' h => ?_, ?_⟩).symm
    · have := congrArg (fun p => p.1.1) h
      obtain ⟨h1, h2⟩ := G.inj _ _ _ _ this
      exact Subtype.ext (Prod.ext h1 h2)
    · rintro ⟨⟨p, hp⟩, hs⟩
      obtain ⟨i, j, rfl⟩ := G.surj p hp
      exact ⟨⟨(i, j), mem_filter.2 ⟨(G.mem i j).1 hp, by rw [← hcol i j hp]; exact hs⟩⟩, rfl⟩
  rwa [e, e] at h

end GridModel

end ThreeSpin

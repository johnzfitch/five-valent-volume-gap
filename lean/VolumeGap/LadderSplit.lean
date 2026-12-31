/-
"The Volume Gap at Five-Valent Vertices", **Theorem 11.2 (the su(2) ladder without defect)**
(`sec11_open.tex`, label `thm:ladderA`; proof in `appI_ladder.tex`).

`V_{-s}, …, V_s` are `ℝ^{n 0}, …, ℝ^{n (t+1)}` with `2s = t + 1 ≥ 1`, so `V_d` has the number `k = d + s`; a finite-dimensional
real inner-product space is such a space in an orthonormal basis. `M k : V_k → V_{k+1}`. Any `n k` may be
`0`. The hypotheses `hM`, `h0`, `h1` are those of the paper, with `d = k + 1 - s` in `hM`.

* `su_two_ladder_split`: `W` is an orthogonal sum of chains `J_x(S)`, `S ≤ s - 1`, `S ≡ s (mod 1)`, and of
  chains `J(κ)`, `κ ≥ s(s + 1)/4`.
* `ladderBlock_singularValues_mono`: the monotonicity in `κ`.
* `ladderChain_bottom`: `J(s(s + 1)/4) = J_x(s)`.
* `su_two_ladder_gap`: the two bounds, for the eigenvalues of the matrix `W`.
* `su_two_ladder_sharp`: both bounds are attained, for every `s`.
-/
import VolumeGap.LadderSplitMono
import VolumeGap.LadderSplitSharp

namespace VolumeGap

open Matrix Finset Module.End

/-- The matrix of a family of chains in an adapted orthonormal family. -/
lemma chain_entry {ι P : Type*} [Fintype ι] [DecidableEq P] {M : Matrix ι ι ℝ} {L : P → ℕ}
    {A : P → ℕ → ℝ} {E : P → ℕ → ι → ℝ}
    (ort : ∀ i j p q, i ≤ L p → j ≤ L q → E p i ⬝ᵥ E q j = if p = q ∧ i = j then 1 else 0)
    (up : ∀ p, ∀ j < L p, M *ᵥ E p j = √(A p j) • E p (j + 1)) (top : ∀ p, M *ᵥ E p (L p) = 0)
    (p q : P) (i j : ℕ) (hi : i ≤ L p) (hj : j ≤ L q) :
    E p i ⬝ᵥ ((M + Mᵀ) *ᵥ E q j) =
      if p = q then (if j = i + 1 then √(A p (j - 1)) else if i = j + 1 then √(A p (i - 1)) else 0) else 0 := by
  have key : ∀ p q i j, i ≤ L p → j ≤ L q →
      E p i ⬝ᵥ (M *ᵥ E q j) = if p = q ∧ i = j + 1 then √(A q j) else 0 := by
    intro p q i j hi hj
    rcases Nat.lt_or_ge j (L q) with h | h
    · rw [up q j h, dotProduct_smul, ort i (j + 1) p q hi h, smul_eq_mul, mul_ite, mul_one, mul_zero]
    · obtain rfl : j = L q := by omega
      rw [top, dotProduct_zero]
      refine (ite_eq_right ?_).symm
      rintro ⟨rfl, h⟩
      omega
  rw [add_mulVec, dotProduct_add, key p q i j hi hj, ← dot_mulVec_transpose, dotProduct_comm,
    key q p j i hj hi]
  by_cases hpq : p = q
  · subst hpq
    simp only [true_and, ite_true]
    split_ifs with h1 h2 <;> first | omega | simp [*]
  · rw [ite_eq_right hpq, ite_eq_right (fun h => hpq h.1), ite_eq_right (fun h => hpq h.1.symm), add_zero]

section Ladder

variable {t : ℕ} {n : ℕ → ℕ} (M : ∀ k, Matrix (Fin (n (k + 1))) (Fin (n k)) ℝ)

/-- **Theorem 11.2 (the su(2) ladder without defect), the splitting.** Let `2s = t + 1`,
`M_dᵀ M_d - M_{d-1} M_{d-1}ᵀ = -d/2` on `V_d` for `-s < d < s`, `M_{-s}ᵀ M_{-s} ⪰ s/2` on `V_{-s}` and
`M_{s-1} M_{s-1}ᵀ ⪰ s/2` on `V_s`. Then there is an orthogonal matrix `U`, whose columns are the vectors of
an orthonormal basis of `⊕ V_d`, that carries `W = ∑ (M_d + M_dᵀ)` to the direct sum of the chains
`J_x(σ i / 2)`, `i ∈ I`, with `σ i / 2 ≤ s - 1` and `σ i / 2 ≡ s (mod 1)`, and of the chains `J(κ i)` on
`d = -s, …, s`, `i ∈ K`, with `κ i ≥ s(s + 1)/4`. The basis is adapted to the grading: the vector that
belongs to the site `d` of a chain lies in `V_d` (for `J_x(σ i / 2)` the site number `j` is
`d = j - σ i / 2`, which is the number `d + s` in the list `V_0, …, V_{t+1}`). -/
theorem su_two_ladder_split
    (hM : ∀ k < t, (M (k + 1))ᵀ * M (k + 1) - M k * (M k)ᵀ =
      (-(((k : ℝ) + 1 - ((t : ℝ) + 1) / 2) / 2)) • (1 : Matrix (Fin (n (k + 1))) (Fin (n (k + 1))) ℝ))
    (h0 : Matrix.PosSemidef ((M 0)ᵀ * M 0 - (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ)))
    (h1 : Matrix.PosSemidef (M t * (M t)ᵀ -
      (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin (n (t + 1))) (Fin (n (t + 1))) ℝ))) :
    ∃ (I K : Type) (_ : Fintype I) (_ : Fintype K) (_ : DecidableEq I) (_ : DecidableEq K)
      (σ : I → ℕ) (κ : K → ℝ)
      (U : Matrix (Σ k : Fin (t + 2), Fin (n k)) ((Σ i : I, Fin (σ i + 1)) ⊕ (Σ _ : K, Fin (t + 1 + 1))) ℝ),
      (∀ i, σ i + 2 ≤ t + 1 ∧ σ i % 2 = (t + 1) % 2) ∧
      (∀ i, ((t : ℝ) + 1) / 2 * (((t : ℝ) + 1) / 2 + 1) / 4 ≤ κ i) ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * ladderMatrix M * U =
        fromBlocks (blockDiagonal' fun i => jxChain (σ i)) 0 0
          (blockDiagonal' fun i => ladderChain (t + 1) (κ i)) ∧
      (∀ x i j, U x (Sum.inl ⟨i, j⟩) ≠ 0 → 2 * (x.1 : ℕ) + σ i = 2 * j + (t + 1)) ∧
      ∀ x i j, U x (Sum.inr ⟨i, j⟩) ≠ 0 → (x.1 : ℕ) = j := by
  classical
  set R := ladderRaise (t := t) M with hR
  have hgr : ∀ x y, R x y ≠ 0 → (x.1 : ℕ) = y.1 + 1 := ladderRaise_level
  have hc : ∀ k, 0 < k → k < t + 1 → ∀ w,
      OnLevel (fun x : Σ k : Fin (t + 2), Fin (n k) => (x.1 : ℕ)) k w →
      Rᵀ *ᵥ (R *ᵥ w) = R *ᵥ (Rᵀ *ᵥ w) + (-(((k : ℝ) - ((t : ℝ) + 1) / 2) / 2)) • w := by
    intro k hk hk' w hw
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    funext ⟨⟨l, hl⟩, i⟩
    by_cases hlj : l = j + 1
    · subst hlj
      rw [Pi.add_apply, Pi.smul_apply, hR, ladderRaise_transpose_mulVec _ _ (by omega),
        ladderRaise_mulVec_succ]
      simp only [ladderRaise_mulVec_succ, ladderRaise_transpose_mulVec _ _ hl]
      have h2 := congrFun (congrArg (· *ᵥ fun a => w ⟨⟨j + 1, hl⟩, a⟩) (hM j (by omega))) i
      simp only [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, Pi.sub_apply, Pi.smul_apply] at h2
      push_cast
      exact sub_eq_iff_eq_add'.1 h2
    · rw [Pi.add_apply, Pi.smul_apply, hw _ hlj, ((hw.up hgr).down hgr) _ hlj, ((hw.down hgr).up hgr) _ hlj,
        smul_zero, add_zero]
  have h0' : ∀ w, OnLevel (fun x : Σ k : Fin (t + 2), Fin (n k) => (x.1 : ℕ)) 0 w →
      ((t : ℝ) + 1) / 4 * (w ⬝ᵥ w) ≤ (R *ᵥ w) ⬝ᵥ (R *ᵥ w) := by
    intro w hw
    rw [dot_of_level (by omega) hw, dot_of_level (by omega) (hw.up hgr)]
    simp only [hR, ladderRaise_mulVec_succ]
    have h2 := h0.dotProduct_mulVec_nonneg fun a => w ⟨⟨0, by omega⟩, a⟩
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← mulVec_mulVec, ← dot_transpose] at h2
    exact sub_nonneg.1 h2
  have h1' : ∀ w, OnLevel (fun x : Σ k : Fin (t + 2), Fin (n k) => (x.1 : ℕ)) (t + 1) w →
      ((t : ℝ) + 1) / 4 * (w ⬝ᵥ w) ≤ (Rᵀ *ᵥ w) ⬝ᵥ (Rᵀ *ᵥ w) := by
    intro w hw
    rw [dot_of_level (by omega) hw, dot_of_level (by omega) (hw.down hgr)]
    simp only [hR, ladderRaise_transpose_mulVec _ _ (Nat.lt_succ_self (t + 1))]
    have h2 := h1.dotProduct_mulVec_nonneg fun a => w ⟨⟨t + 1, by omega⟩, a⟩
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← mulVec_mulVec] at h2
    have h3 := dot_transpose (M t)ᵀ (fun a => w ⟨⟨t + 1, by omega⟩, a⟩)
      ((M t)ᵀ *ᵥ fun a => w ⟨⟨t + 1, by omega⟩, a⟩)
    rw [transpose_transpose] at h3
    rw [← h3] at h2
    exact sub_nonneg.1 h2
  obtain ⟨P, _, _, k, L, A, E, kind, lev, ort, up, down, bot, top, com⟩ :=
    ladder_core hgr (fun x => by have := x.1.2; omega) hc h0' h1'
  -- the two kinds of runs
  have kI : ∀ p : {p // k p ≠ 0}, 2 * k p + L p = t + 1 ∧ ∀ j : ℕ, A p j = ((j : ℝ) + 1) * (L p - j) / 4 :=
    fun p => by
      rcases kind p with h | h
      · exact h.2
      · exact absurd h.1 p.2
  have kK : ∀ p : {p // k p = 0}, L p = t + 1 ∧
      ∃ δ, 0 ≤ δ ∧ ∀ j : ℕ, A p j = δ + ((j : ℝ) + 1) * ((t : ℝ) + 1 - j) / 4 := fun p => by
    rcases kind p with h | h
    · exact absurd p.2 h.1.ne'
    · exact h.2
  choose kK1 δ hδ hδA using kK
  let F : ((Σ i : {p // k p ≠ 0}, Fin (L i + 1)) ⊕ (Σ _ : {p // k p = 0}, Fin (t + 1 + 1))) →
      (Σ k : Fin (t + 2), Fin (n k)) → ℝ := Sum.elim (fun q => E q.1 q.2) fun q => E q.1 q.2
  have entry := chain_entry ort up top
  have hU : (Matrix.of F) * (Matrix.of F)ᵀ = 1 := by
    ext (⟨p, i⟩ | ⟨p, i⟩) (⟨q, j⟩ | ⟨q, j⟩)
    · refine (ort i j p q (by omega) (by omega)).trans ?_
      rw [Matrix.one_apply]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨h2, h3⟩
        obtain rfl := Subtype.ext h2
        rw [Fin.ext h3]
      · intro h2
        rw [Sum.inl.injEq, Sigma.mk.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        exact ⟨rfl, by rw [eq_of_heq h2]⟩
    · refine (ort i j p q (by omega) (by rw [kK1 q]; omega)).trans ?_
      rw [Matrix.one_apply_ne (by simp), ite_eq_right fun h => p.2 (by rw [h.1]; exact q.2)]
    · refine (ort i j p q (by rw [kK1 p]; omega) (by omega)).trans ?_
      rw [Matrix.one_apply_ne (by simp), ite_eq_right fun h => q.2 (by rw [← h.1]; exact p.2)]
    · refine (ort i j p q (by rw [kK1 p]; omega) (by rw [kK1 q]; omega)).trans ?_
      rw [Matrix.one_apply]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨h2, h3⟩
        obtain rfl := Subtype.ext h2
        rw [Fin.ext h3]
      · intro h2
        rw [Sum.inr.injEq, Sigma.mk.injEq] at h2
        obtain ⟨rfl, h2⟩ := h2
        exact ⟨rfl, by rw [eq_of_heq h2]⟩
  have hW : ∀ a b, ((Matrix.of F) * ladderMatrix (t := t) M * (Matrix.of F)ᵀ) a b =
      F a ⬝ᵥ ((R + Rᵀ) *ᵥ F b) := fun a b => by
    rw [Matrix.mul_assoc]
    rfl
  refine ⟨{p // k p ≠ 0}, {p // k p = 0}, inferInstance, inferInstance, inferInstance, inferInstance,
    fun p => L p, fun p => δ p + ((t : ℝ) + 1) / 2 * (((t : ℝ) + 1) / 2 + 1) / 4, (Matrix.of F)ᵀ, fun p => ?_,
    fun p => by linarith [hδ p], hU, ?_, ?_, ?_, ?_⟩
  · have h2 := (kI p).1
    have h3 := Nat.pos_of_ne_zero p.2
    dsimp only
    omega
  · -- completeness
    rw [transpose_transpose]
    refine ext_of_mulVec_single fun i => ?_
    set x : (Σ k : Fin (t + 2), Fin (n k)) → ℝ := Pi.single i 1
    have h2 : x - ((Matrix.of F)ᵀ * Matrix.of F) *ᵥ x = 0 := by
      have h3 : Matrix.of F *ᵥ (x - ((Matrix.of F)ᵀ * Matrix.of F) *ᵥ x) = 0 := by
        rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, hU, Matrix.one_mul, sub_self]
      refine com _ fun p j hj => ?_
      by_cases hp : k p = 0
      · exact congrFun h3 (Sum.inr ⟨⟨p, hp⟩, ⟨j, by rw [kK1 ⟨p, hp⟩] at hj; omega⟩⟩)
      · exact congrFun h3 (Sum.inl ⟨⟨p, hp⟩, ⟨j, by dsimp only; omega⟩⟩)
    rw [one_mulVec]
    exact (sub_eq_zero.1 h2).symm
  · rw [transpose_transpose]
    ext (⟨p, i⟩ | ⟨p, i⟩) (⟨q, j⟩ | ⟨q, j⟩)
    · rw [hW, fromBlocks_apply₁₁, blockDiagonal'_apply]
      refine (entry p q i j (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2)).trans ?_
      by_cases hpq : p = q
      · subst hpq
        have e : ∀ m : ℕ, √(A p m) = jxLink ((L p : ℝ) / 2) (((m + 1 : ℕ) : ℝ) - 1 - (L p : ℝ) / 2) := by
          intro m
          rw [(kI p).2, jxLink, Real.sqrt_div' _ (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
          congr 2; push_cast; ring
        rw [ite_eq_left rfl, dite_eq_left rfl]
        simp only [cast_eq, jxChain, jacobi]
        split_ifs with h2 h3
        · rw [e, Nat.sub_add_cancel (by omega)]
        · rw [e, Nat.sub_add_cancel (by omega)]
        · rfl
      · rw [ite_eq_right (fun h => hpq (Subtype.ext h)), dite_eq_right hpq]
    · rw [hW]
      refine (entry p q i j (Nat.le_of_lt_succ i.2) (by rw [kK1 q]; omega)).trans ?_
      rw [ite_eq_right fun h => p.2 (by rw [h]; exact q.2)]; rfl
    · rw [hW]
      refine (entry p q i j (by rw [kK1 p]; omega) (Nat.le_of_lt_succ j.2)).trans ?_
      rw [ite_eq_right fun h => q.2 (by rw [← h]; exact p.2)]; rfl
    · rw [hW, fromBlocks_apply₂₂, blockDiagonal'_apply]
      refine (entry p q i j (by rw [kK1 p]; omega) (by rw [kK1 q]; omega)).trans ?_
      by_cases hpq : p = q
      · subst hpq
        have e : ∀ m : ℕ, √(A p m) = ladderLink (δ p + ((t : ℝ) + 1) / 2 * (((t : ℝ) + 1) / 2 + 1) / 4)
            (((m + 1 : ℕ) : ℝ) - 1 - ((t + 1 : ℕ) : ℝ) / 2) := by
          intro m
          rw [hδA, ladderLink]
          congr 1; push_cast; ring
        rw [ite_eq_left rfl, dite_eq_left rfl]
        simp only [cast_eq, ladderChain, jacobi]
        split_ifs with h2 h3
        · rw [e, Nat.sub_add_cancel (by omega)]
        · rw [e, Nat.sub_add_cancel (by omega)]
        · rfl
      · rw [ite_eq_right (fun h => hpq (Subtype.ext h)), dite_eq_right hpq]
  · intro x p j h
    have h2 : (x.1 : ℕ) = k p + j := by
      by_contra hne
      exact h (lev p j x hne)
    have := (kI p).1
    dsimp only
    omega
  · intro x p j h
    have h2 : (x.1 : ℕ) = k p + j := by
      by_contra hne
      exact h (lev p j x hne)
    have := p.2
    omega

/-- **Theorem 11.2, the bounds**, for the matrix `W`: if `s = (t + 1)/2` is a half-integer, every
eigenvalue has modulus at least `1/2`; if `s` is an integer, every nonzero eigenvalue has modulus at
least `1`. -/
theorem su_two_ladder_gap
    (hM : ∀ k < t, (M (k + 1))ᵀ * M (k + 1) - M k * (M k)ᵀ =
      (-(((k : ℝ) + 1 - ((t : ℝ) + 1) / 2) / 2)) • (1 : Matrix (Fin (n (k + 1))) (Fin (n (k + 1))) ℝ))
    (h0 : Matrix.PosSemidef ((M 0)ᵀ * M 0 - (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ)))
    (h1 : Matrix.PosSemidef (M t * (M t)ᵀ -
      (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin (n (t + 1))) (Fin (n (t + 1))) ℝ))) :
    (Odd (t + 1) → ∀ μ, HasEigenvalue (toLin' (ladderMatrix (t := t) M)) μ → 1 / 2 ≤ |μ|) ∧
      (Even (t + 1) → GapAtLeast (ladderMatrix (t := t) M) 1) := by
  have key : ∀ μ, HasEigenvalue (toLin' (ladderMatrix (t := t) M)) μ →
      (Even t → 1 / 2 ≤ |μ|) ∧ (Odd t → μ = 0 ∨ 1 ≤ |μ|) := by
    intro μ hμ
    obtain ⟨x, hx, he⟩ := hasEigenvalue_iff_mulVec.1 hμ
    let y : ∀ k, Fin (n k) → ℝ := fun k i => if h : k < t + 2 then x ⟨⟨k, h⟩, i⟩ else 0
    have hy : ∀ k (h : k < t + 2), y k = fun i => x ⟨⟨k, h⟩, i⟩ := fun k h =>
      funext fun i => dite_eq_left h
    have he' : ∀ k (h : k < t + 2) (i : Fin (n k)), (ladderRaise M *ᵥ x) ⟨⟨k, h⟩, i⟩ +
        ((ladderRaise M)ᵀ *ᵥ x) ⟨⟨k, h⟩, i⟩ = μ * x ⟨⟨k, h⟩, i⟩ := fun k h i => by
      have := congrFun he ⟨⟨k, h⟩, i⟩
      rwa [ladderMatrix, add_mulVec] at this
    refine su_two_ladder M hM h0 h1 (μ := μ) (x := y) ?_ ?_ (fun k hk => ?_) ?_
    · obtain ⟨⟨⟨k, hk⟩, i⟩, hi⟩ := Function.ne_iff.1 hx
      exact ⟨k, by omega, fun h => hi (by rw [hy k hk] at h; exact congrFun h i)⟩
    · funext i
      have := he' 0 (by omega) i
      rw [ladderRaise_mulVec_zero, ladderRaise_transpose_mulVec _ _ (by omega), zero_add] at this
      rw [hy 1 (by omega), hy 0 (by omega)]
      exact this
    · funext i
      have := he' (k + 1) (by omega) i
      rw [ladderRaise_mulVec_succ, ladderRaise_transpose_mulVec _ _ (by omega)] at this
      rw [hy k (by omega), hy (k + 2) (by omega), hy (k + 1) (by omega)]
      exact this
    · funext i
      have := he' (t + 1) (by omega) i
      rw [ladderRaise_mulVec_succ, ladderRaise_transpose_mulVec_top, add_zero] at this
      rw [hy t (by omega), hy (t + 1) (by omega)]
      exact this
  refine ⟨fun ht μ hμ => (key μ hμ).1 ?_, fun ht μ hμ hne => ((key μ hμ).2 ?_).resolve_left hne⟩
  · rcases Nat.even_or_odd t with h | h
    · exact h
    · exact absurd h.add_one (Nat.not_even_iff_odd.2 ht)
  · rcases Nat.even_or_odd t with h | h
    · exact absurd ht (Nat.not_even_iff_odd.2 h.add_one)
    · exact h

end Ladder

/-- **Theorem 11.2, the lowest chain**: `J(s(s + 1)/4) = J_x(s)`, `s = N/2`. -/
theorem ladderChain_bottom (N : ℕ) :
    ladderChain N ((N : ℝ) / 2 * ((N : ℝ) / 2 + 1) / 4) = jxChain N := ladderChain_bottom_aux N

/-- **Theorem 11.2, the monotonicity.** Every singular value of the bipartite block of `J(κ)` is
nondecreasing in `κ`, for all `κ > s(s - 1)/4`, `s = N/2`, where all links are positive. This contains
the range `κ ≥ s(s + 1)/4` of the theorem (for `s > 0`). The singular values are numbered from `0` in
decreasing order, and continued by `0`. -/
theorem ladderBlock_singularValues_mono (N : ℕ) {κ κ' : ℝ}
    (h0 : (N : ℝ) / 2 * ((N : ℝ) / 2 - 1) / 4 < κ) (h : κ ≤ κ') (k : ℕ) :
    (toEuclideanLin (ladderBlock N κ)).singularValues k ≤
      (toEuclideanLin (ladderBlock N κ')).singularValues k :=
  ladderBlock_singularValues_mono_aux N h0 h k

/-- **Theorem 11.2, the sharpness.** For every `s = (t + 1)/2` there is a ladder that satisfies the three
hypotheses, namely `W = J_x(s)` with one-dimensional spaces, that has the eigenvalue `1/2` if `s` is a
half-integer, and the eigenvalue `1` if `s` is an integer. -/
theorem su_two_ladder_sharp (t : ℕ) :
    ∃ M : ∀ _ : ℕ, Matrix (Fin 1) (Fin 1) ℝ,
      (∀ k < t, (M (k + 1))ᵀ * M (k + 1) - M k * (M k)ᵀ =
        (-(((k : ℝ) + 1 - ((t : ℝ) + 1) / 2) / 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      Matrix.PosSemidef ((M 0)ᵀ * M 0 - (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      Matrix.PosSemidef (M t * (M t)ᵀ - (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (ladderMatrix (t := t) (n := fun _ => 1) M).submatrix (fun i => ⟨i, 0⟩) (fun i => ⟨i, 0⟩) =
        jxChain (t + 1) ∧
      (Odd (t + 1) → HasEigenvalue (toLin' (ladderMatrix (t := t) (n := fun _ => 1) M)) (1 / 2)) ∧
      (Even (t + 1) → HasEigenvalue (toLin' (ladderMatrix (t := t) (n := fun _ => 1) M)) 1) := by
  let l : ℕ → ℝ := fun k => jxLink (((t + 1 : ℕ) : ℝ) / 2) (((k + 1 : ℕ) : ℝ) - 1 - ((t + 1 : ℕ) : ℝ) / 2)
  have hl : ∀ k ≤ t, l k * l k = ((k : ℝ) + 1) * ((t : ℝ) + 1 - k) / 4 := by
    intro k hk
    have hk' : (k : ℝ) ≤ t := by exact_mod_cast hk
    have h2 : 0 ≤ ((k : ℝ) + 1) * ((t : ℝ) + 1 - k) := mul_nonneg (by positivity) (by linarith)
    simp only [l, jxLink]
    rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_le_of_eq h2 (by push_cast; ring))]
    push_cast; ring
  let M : ∀ _ : ℕ, Matrix (Fin 1) (Fin 1) ℝ := fun k => Matrix.of fun _ _ => l k
  have hsub : (ladderMatrix (t := t) (n := fun _ => 1) M).submatrix (fun i => ⟨i, 0⟩) (fun i => ⟨i, 0⟩) =
      jxChain (t + 1) := by
    ext i j
    simp only [submatrix_apply, ladderMatrix, Matrix.add_apply, transpose_apply, ladderRaise, jxChain, jacobi, M, l, of_apply]
    by_cases h1 : (j : ℕ) = i + 1
    · rw [ite_eq_left h1, dite_eq_right (by omega), dite_eq_left h1, zero_add, h1]
    · by_cases h2 : (i : ℕ) = j + 1
      · rw [ite_eq_right h1, ite_eq_left h2, dite_eq_left h2, dite_eq_right h1, add_zero, h2]
      · rw [ite_eq_right h1, ite_eq_right h2, dite_eq_right h2, dite_eq_right h1, add_zero]
  let e : Fin (t + 1 + 1) ≃ (Σ _ : Fin (t + 2), Fin 1) :=
    { toFun := fun i => ⟨i, 0⟩, invFun := fun x => x.1, left_inv := fun _ => rfl
      right_inv := fun x => Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)) }
  have hev : ∀ μ, HasEigenvalue (toLin' (jxChain (t + 1))) μ →
      HasEigenvalue (toLin' (ladderMatrix (t := t) (n := fun _ => 1) M)) μ := by
    intro μ hμ
    obtain ⟨x, hx, h2⟩ := hasEigenvalue_iff_mulVec.1 hμ
    refine hasEigenvalue_iff_mulVec.2 ⟨x ∘ e.symm, fun h => hx ?_, ?_⟩
    · funext i
      have := congrFun h (e i)
      simpa using this
    · have h3 : (ladderMatrix (t := t) (n := fun _ => 1) M).submatrix e e *ᵥ x = μ • x := by
        rw [← h2]; exact congrArg (· *ᵥ x) hsub
      rw [submatrix_mulVec_equiv] at h3
      funext y
      have := congrFun h3 (e.symm y)
      simpa using this
  have hdiag : ∀ a b : ℝ, a = b → Matrix.PosSemidef
      ((Matrix.of fun _ _ => a : Matrix (Fin 1) (Fin 1) ℝ) - b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rintro a _ rfl
    have : ((Matrix.of fun _ _ => a : Matrix (Fin 1) (Fin 1) ℝ) - a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 0 := by
      ext i j; rw [Subsingleton.elim i j]; simp
    rw [this]; exact PosSemidef.zero
  have hmul : ∀ a b : ℝ, (Matrix.of fun _ _ => a : Matrix (Fin 1) (Fin 1) ℝ) * (Matrix.of fun _ _ => b : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of fun _ _ => a * b := fun a b => by ext i j; simp [Matrix.mul_apply]
  have htr : ∀ k, (M k)ᵀ = M k := fun k => rfl
  refine ⟨M, fun k hk => ?_, ?_, ?_, hsub, fun ht => ?_, fun ht => ?_⟩
  · rw [htr, htr]
    simp only [M, hmul]
    rw [hl k hk.le, hl (k + 1) hk]
    ext i j
    rw [Subsingleton.elim i j]
    simp
    ring
  · rw [htr]
    simp only [M, hmul]
    exact hdiag _ _ (by rw [hl 0 (Nat.zero_le _)]; push_cast; ring)
  · rw [htr]
    simp only [M, hmul]
    exact hdiag _ _ (by rw [hl t le_rfl]; ring)
  · obtain ⟨m, hm⟩ := ht
    have h2 := jxChain_hasEigenvalue (m + 1) m
    rw [show m + 1 + m = t + 1 by omega] at h2
    refine hev _ ?_
    convert h2 using 1
    push_cast; ring
  · obtain ⟨m, hm⟩ := ht
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h2 := jxChain_hasEigenvalue (m + 2) m
    rw [show m + 2 + m = t + 1 by omega] at h2
    refine hev _ ?_
    convert h2 using 1
    push_cast; ring

end VolumeGap

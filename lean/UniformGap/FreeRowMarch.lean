/-
Helper for `FreeRow`: the march (16) in indices. `march_exists` gives, for unit data at the site `j₀` of the first row, the solution of
`(L_x ⊗ 1 + 1 ⊗ L_y) f = 0` on all rows but the last, together with the vanishing of the last residual
and the support condition of the proof of Lemma 3.2.
-/
import UniformGap.FreeRowChain

namespace UniformGap.FreeRowAux

open VolumeGap Finset Matrix Polynomial

/-- The entries of an eigenvector relative to the bottom label, as functions of the eigenvalue. -/
noncomputable def bottomPoly (N : ℕ) (m : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  if i < N then (monoPoly (starkS (m + N) m) i).eval x / linkProd (starkLink N m) i else 0

lemma chainOp_bottomPoly {N : ℕ} {m : ℝ} (hm : 0 ≤ m) {i : ℕ} (hi : i < N) (x : ℝ) :
    chainOp (starkLink N m) (fun i => bottomPoly N m i x) i = x * bottomPoly N m i x -
      if i + 1 = N then nodeProd N x / linkProd (starkLink N m) (N - 1) else 0 := by
  have hc := starkLink_ne_zero (N := N) hm
  have hsq : ∀ j, 1 ≤ j → j < N → starkLink N m j ^ 2 = starkS (m + N) m j := fun j h1 hj =>
    Real.sq_sqrt (starkSq_pos hm h1 hj).le
  have hL : linkProd (starkLink N m) i ≠ 0 := linkProd_ne_zero hc hi
  -- the forward term
  have hf : starkLink N m (i + 1) * bottomPoly N m (i + 1) x =
      (monoPoly (starkS (m + N) m) (i + 1)).eval x / linkProd (starkLink N m) i -
        if i + 1 = N then nodeProd N x / linkProd (starkLink N m) (N - 1) else 0 := by
    unfold bottomPoly
    by_cases h : i + 1 < N
    · rw [ite_eq_left h, ite_eq_right (by omega), linkProd_succ]
      have := hc (i + 1) (by omega) h
      field_simp
      ring
    · have h' : i + 1 = N := by omega
      rw [ite_eq_right h, ite_eq_left h', ← h', Nat.add_sub_cancel, mul_zero, h', nodeProd,
        ← monoPoly_eq_prod N hm]
      ring
  unfold chainOp
  simp only
  rw [hf]
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · simp [bottomPoly, hi, monoPoly]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hLj : linkProd (starkLink N m) j ≠ 0 := linkProd_ne_zero hc (by omega)
    have hcj := hc (j + 1) (by omega) hi
    rw [ite_eq_right (by omega), eval_monoPoly_add_two, ← hsq (j + 1) (by omega) hi,
      Nat.add_sub_cancel]
    unfold bottomPoly
    rw [ite_eq_left (by omega), ite_eq_left hi, linkProd_succ]
    field_simp
    ring

lemma chainOp_sum {ι : Type*} (s : Finset ι) (c : ℕ → ℝ) (F : ι → ℕ → ℝ) (w : ι → ℝ) (i : ℕ) :
    chainOp c (fun i => ∑ l ∈ s, F l i * w l) i = ∑ l ∈ s, chainOp c (F l) i * w l := by
  unfold chainOp
  simp_rw [add_mul, sum_add_distrib, mul_sum, mul_assoc]
  congr 1
  split_ifs
  · simp
  · simp_rw [mul_assoc]

lemma bottomPoly_neg {N : ℕ} {m : ℝ} (i : ℕ) (x : ℝ) :
    bottomPoly N m i (-x) = (-1) ^ i * bottomPoly N m i x := by
  have := congrArg (fun q => q.eval x) (monoPoly_comp_neg (starkS (m + N) m) i)
  simp only [eval_comp, eval_neg, eval_X, eval_mul, eval_pow, eval_one] at this
  unfold bottomPoly
  split_ifs
  · rw [this]; ring
  · simp

/-- Case `p₀ > p₁`: the nodes of the second chain are nodes of the first. -/
lemma nodeProd_eq_zero {N' r l : ℕ} (hl : l < N') : nodeProd (N' + 2 * r) (-starkNode N' l) = 0 := by
  refine prod_eq_zero (mem_range.2 (show N' - 1 - l + r < N' + 2 * r by omega)) ?_
  have : ((N' - 1 - l : ℕ) : ℝ) = N' - 1 - l := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  unfold starkNode
  push_cast
  rw [this]; ring

/-- Case `p₀ < p₁`: the node product over `D_{p₁}` alternates. -/
lemma nodeProd_alternates {N₁ N' : ℕ} {n : ℝ} (hn : 0 ≤ n) (h : n = ((N₁ : ℝ) - N') / 2) {l : ℕ}
    (hl : l < N') : nodeProd N₁ (-starkNode N' l) / starkDt N' n l =
      (-1) ^ l * (nodeProd N₁ (-starkNode N' 0) / starkDt N' n 0) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, mul_assoc, mul_comm (-1 : ℝ), ← mul_assoc, ← ih (by omega)]
    have hl' : (l : ℝ) + 2 ≤ N' := by exact_mod_cast hl
    have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hs := nodeProd_shift N₁ (-starkNode N' l)
    rw [show -starkNode N' l - 2 = -starkNode N' (l + 1) by unfold starkNode; push_cast; ring] at hs
    have g1 : Real.Gamma (n + 1 + (l + 1 : ℕ)) = (n + 1 + l) * Real.Gamma (n + 1 + l) := by
      rw [← Real.Gamma_add_one (by linarith)]; congr 1; push_cast; ring
    have g2 : Real.Gamma (n + N' - l) = (n + N' - l - 1) * Real.Gamma (n + N' - (l + 1 : ℕ)) := by
      rw [show n + N' - (l + 1 : ℕ) = n + N' - l - 1 by push_cast; ring,
        ← Real.Gamma_add_one (by linarith)]; congr 1; ring
    have p1 : 0 < Real.Gamma (n + 1 + l) := Real.Gamma_pos_of_pos (by linarith)
    have p2 : 0 < Real.Gamma (n + N' - (l + 1 : ℕ)) :=
      Real.Gamma_pos_of_pos (by push_cast; linarith)
    have q1 : 0 < n + 1 + l := by linarith
    have q2 : 0 < n + N' - l - 1 := by linarith
    unfold starkDt
    rw [g1, g2]
    generalize Real.Gamma (n + 1 + l) = A at *
    generalize Real.Gamma (n + N' - (l + 1 : ℕ)) = B at *
    generalize nodeProd N₁ (-starkNode N' (l + 1)) = u at *
    generalize nodeProd N₁ (-starkNode N' l) = v at *
    have hs' : u * (n + N' - l - 1) = -(v * (n + 1 + l)) := by
      unfold starkNode at hs
      rw [h]
      linear_combination hs / 2
    field_simp
    linear_combination hs'

/-- Case `p₀ < p₁`: the last residual vanishes at the high labels, as a finite difference. -/
theorem residual_high {N₁ N' r : ℕ} {n : ℝ} (hn : 0 ≤ n) (h : n = ((N₁ : ℝ) - N') / 2) (hN' : 1 ≤ N')
    {χ : Fin N' → Fin N' → ℝ} {c : ℝ}
    (htop : ∀ k, χ k ⟨N' - 1, Nat.sub_one_lt_of_lt hN'⟩ ^ 2 =
      c * (1 / (starkDq N' k * starkDt N' n k)))
    {p : ℕ → ℝ[X]} (hp : ∀ i, (p i).natDegree = i)
    (hχ : ∀ k (i : Fin N'), χ k i =
      χ k ⟨N' - 1, Nat.sub_one_lt_of_lt hN'⟩ * (p (N' - 1 - i)).eval (starkNode N' k / 2))
    (j j₀ : Fin N') (hj : 2 * r + N' ≤ j + j₀) :
    ∑ l : Fin N', nodeProd (N₁ + 2 * r) (-starkNode N' l) * (χ l j * χ l j₀) = 0 := by
  set Q : ℝ[X] := (∏ t ∈ range r, (C 4 * X ^ 2 - C (((N₁ : ℝ) + 2 * t + 1) ^ 2))) *
    (p (N' - 1 - j) * p (N' - 1 - j₀)) with hQ
  set F : ℝ[X] := Q.comp (X - C (((N' : ℝ) - 1) / 2)) with hF
  have hdQ : Q.natDegree ≤ 2 * r + ((N' - 1 - j) + (N' - 1 - j₀)) := by
    refine natDegree_mul_le.trans (add_le_add ?_ ?_)
    · refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 2 fun t _ => ?_).trans ?_)
      · compute_degree
      · simp [mul_comm]
    · exact natDegree_mul_le.trans (by rw [hp, hp])
  have hdF : F.natDegree < N' - 1 := by
    rw [hF, natDegree_comp, natDegree_X_sub_C, mul_one]
    have := j.2; have := j₀.2
    omega
  have hz := alternating_sum_eq_zero F hdF
  rw [Nat.sub_add_cancel hN', ← Fin.sum_univ_eq_sum_range (fun l => (-1 : ℝ) ^ l *
    (1 / ((l.factorial : ℝ) * ((N' - 1 - l).factorial : ℝ))) * F.eval (l : ℝ))] at hz
  rw [← mul_zero (c * (nodeProd N₁ (-starkNode N' 0) / starkDt N' n 0)), ← hz, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have hF' : F.eval (l : ℝ) = (∏ t ∈ range r, ((-starkNode N' l) ^ 2 - ((N₁ : ℝ) + 2 * t + 1) ^ 2)) *
      ((p (N' - 1 - j)).eval (starkNode N' l / 2) * (p (N' - 1 - j₀)).eval (starkNode N' l / 2)) := by
    have e : (l : ℝ) - ((N' : ℝ) - 1) / 2 = starkNode N' l / 2 := by unfold starkNode; ring
    rw [hF, eval_comp, eval_sub, eval_X, eval_C, e, hQ, eval_mul, eval_mul, eval_prod]
    congr 1
    refine prod_congr rfl fun t _ => ?_
    simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have ha := nodeProd_alternates hn h l.2
  have hw := htop l
  rw [hχ l j, hχ l j₀, nodeProd_add, hF']
  generalize χ l ⟨N' - 1, Nat.sub_one_lt_of_lt hN'⟩ = b at *
  generalize ∏ t ∈ range r, ((-starkNode N' l) ^ 2 - ((N₁ : ℝ) + 2 * t + 1) ^ 2) = R at *
  generalize (p (N' - 1 - j)).eval (starkNode N' l / 2) = A at *
  generalize (p (N' - 1 - j₀)).eval (starkNode N' l / 2) = B at *
  calc _ = nodeProd N₁ (-starkNode N' l) * R * A * B * b ^ 2 := by ring
    _ = c * (1 / starkDq N' l) * R * A * B *
        (nodeProd N₁ (-starkNode N' l) / starkDt N' n l) := by rw [hw]; ring
    _ = _ := by rw [ha]; unfold starkDq; ring

/-- Integral `J`: the support condition at the far wall, by orthogonality. -/
theorem support_low {N' r s : ℕ} {m n : ℝ} (hm : 0 ≤ m) (h : n = r + m + s) (hN' : 1 ≤ N')
    {χ : Fin N' → Fin N' → ℝ} {c : ℝ}
    (hbot : ∀ k, χ k ⟨0, hN'⟩ ^ 2 = c * (starkDt N' n k / starkDq N' k))
    {p : ℕ → ℝ[X]} (hp : ∀ i, (p i).natDegree = i)
    (hχ : ∀ k (i : Fin N'), χ k i = χ k ⟨0, hN'⟩ * (p i).eval (starkNode N' k / 2))
    (j j₀ : Fin N') {i : ℕ} (hi : i < N' + 2 * r) (hj : j + j₀ + 2 * (r + s) < i) :
    ∑ l : Fin N', bottomPoly (N' + 2 * r) m i (-starkNode N' l) * (χ l j * χ l j₀) = 0 := by
  set N := N' + 2 * r with hN
  obtain ⟨ψ, h1, h2, ⟨c₁, hc₁, hb⟩, -⟩ := stark_eigenbasis (N := N) (by omega) hm
  obtain ⟨ψ, h1, h3, hb⟩ : ∃ ψ : Fin N → Fin N → ℝ, (∀ k, stark N m *ᵥ ψ k = starkNode N k • ψ k) ∧
      (∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0) ∧
      ∀ k, ψ k ⟨0, by omega⟩ ^ 2 = c₁ * (starkDt N m k / starkDq N k) := by
    refine ⟨ψ, h1, fun i j => ?_, hb⟩
    have e : (Matrix.of ψ) * (Matrix.of ψ)ᵀ = 1 := by
      ext k l; rw [Matrix.mul_apply, Matrix.one_apply]; exact h2 k l
    have e' := mul_eq_one_comm.1 e
    have := congrFun (congrFun e' i) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  set q₁ : ℝ := ((N' : ℝ) - 1) / 2 with hq₁
  set T : ℝ[X] := (∏ t ∈ range r, (C ((q₁ + 1 + t) ^ 2) - X ^ 2)) *
    ∏ t ∈ range s, (C ((q₁ + r + m + 1 + t) ^ 2) - X ^ 2) with hT
  have hdT : T.natDegree ≤ 2 * (r + s) := by
    refine natDegree_mul_le.trans ?_
    rw [mul_add]
    refine add_le_add ?_ ?_ <;>
    · refine (natDegree_prod_le _ _).trans ((sum_le_card_nsmul _ _ 2 fun t _ => ?_).trans ?_)
      · compute_degree
      · simp [mul_comm]
  have hTe : ∀ v, T.eval v = (∏ t ∈ range r, ((q₁ + 1 + t) ^ 2 - v ^ 2)) *
      ∏ t ∈ range s, ((q₁ + r + m + 1 + t) ^ 2 - v ^ 2) := fun v => by
    rw [hT, eval_mul, eval_prod, eval_prod]; simp
  clear_value T
  set F : ℝ[X] := T * (p j * p j₀) with hF
  have hdF : F.natDegree < i := by
    refine lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add hdT natDegree_mul_le)) ?_
    rw [hp, hp]; omega
  set G : ℕ → ℝ := fun k => starkDt N m k / starkDq N k * bottomPoly N m i (starkNode N k) *
    F.eval (starkNode N k / 2) with hG
  -- the sum over the first chain vanishes
  have hsum : ∑ k ∈ range N, G k = 0 := by
    have hz := chain_moment (by omega) h1 h3 F ⟨i, hi⟩ hdF
    rw [← Fin.sum_univ_eq_sum_range G]
    have : ∀ k : Fin N, G k = 1 / c₁ *
        (ψ k ⟨0, by omega⟩ * ψ k ⟨i, hi⟩ * F.eval (starkNode N k / 2)) := fun k => by
      have e : ψ k ⟨i, hi⟩ * linkProd (starkLink N m) i = ψ k ⟨0, by omega⟩ *
          (monoPoly (fun j => starkLink N m j ^ 2) i).eval (starkNode N k) :=
        jacobi_eigenvector_entry (by omega) (h1 k) ⟨i, hi⟩
      rw [monoPoly_starkLink hm hi.le] at e
      have hL : linkProd (starkLink N m) i ≠ 0 := linkProd_ne_zero (starkLink_ne_zero hm) hi
      have e2 : ψ k ⟨i, hi⟩ = ψ k ⟨0, by omega⟩ * bottomPoly N m i (starkNode N k) := by
        unfold bottomPoly
        rw [ite_eq_left hi, ← mul_div_assoc, eq_div_iff hL]; exact e
      rw [hG, e2]
      simp only
      have := hb k
      have e3 : starkDt N m k / starkDq N k = 1 / c₁ * ψ k ⟨0, by omega⟩ ^ 2 := by
        rw [this]; field_simp
      rw [e3]; ring
    rw [sum_congr rfl fun k _ => this k, ← mul_sum, hz, mul_zero]
  -- the factor `T` vanishes at the nodes that the second chain does not have
  have hzero : ∀ k, k < r ∨ (r + N' ≤ k ∧ k < N) → G k = 0 := by
    intro k hk
    have : T.eval (starkNode N k / 2) = 0 := by
      rw [hTe]
      refine mul_eq_zero_of_left ?_ _
      rcases hk with hk | ⟨hk, hk2⟩
      · refine prod_eq_zero (mem_range.2 (show r - 1 - k < r by omega)) ?_
        have : ((r - 1 - k : ℕ) : ℝ) = r - 1 - k := by
          rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
        rw [this]; unfold starkNode; rw [hN, hq₁]; push_cast; ring
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
        refine prod_eq_zero (mem_range.2 (show t < r by omega)) ?_
        unfold starkNode; rw [hN, hq₁]; push_cast; ring
    rw [hG]; simp only
    rw [hF, eval_mul, this]; ring
  have hsplit : ∑ k ∈ range N, G k = ∑ l ∈ range N', G (r + l) := by
    rw [show N = r + (N' + r) by omega, sum_range_add, sum_range_add,
      sum_eq_zero (s := range r) (fun k hk => hzero k (Or.inl (mem_range.1 hk))), zero_add,
      sum_eq_zero (s := range r) (fun k hk => hzero _ (Or.inr ?_)), add_zero]
    have := mem_range.1 hk
    omega
  rw [hsplit, ← Fin.sum_univ_eq_sum_range (fun l => G (r + l))] at hsum
  rw [← mul_zero (c * (-1) ^ i), ← hsum, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have hnode : starkNode N (r + l) = starkNode N' l := by
    unfold starkNode; rw [hN]; push_cast; ring
  have hl : (l : ℝ) + 1 ≤ N' := by exact_mod_cast l.2
  have h0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hw : starkDt N' n l / starkDq N' l =
      starkDt N m (r + l) / starkDq N (r + l) * T.eval (starkNode N' l / 2) := by
    rw [starkDt_eq, starkDq_eq l.2, starkDt_eq, starkDq_eq (by omega), hnode, hTe]
    have v1 : -(q₁ + 1) < starkNode N' l / 2 := by unfold starkNode; rw [hq₁]; linarith
    have v2 : starkNode N' l / 2 < q₁ + 1 := by unfold starkNode; rw [hq₁]; linarith
    generalize starkNode N' l / 2 = v at *
    have e1 : ((N : ℝ) - 1) / 2 = q₁ + r := by rw [hN, hq₁]; push_cast; ring
    have e2 : ((N' : ℝ) - 1) / 2 + n = q₁ + r + m + s := by rw [h]; ring
    rw [e1, e2, ← hq₁, gammaPair_add (t := q₁ + r + m) (by linarith) (by linarith),
      gammaPair_add v1 v2 r]
    have g1 := gammaPair_pos v1 v2
    have g2 : (∏ t ∈ range r, ((q₁ + 1 + t) ^ 2 - v ^ 2)) ≠ 0 := by
      refine prod_ne_zero_iff.2 fun t _ => ?_
      have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      nlinarith
    field_simp
  rw [bottomPoly_neg, hχ l j, hχ l j₀]
  simp only [hG]
  rw [hnode, hF, eval_mul, eval_mul]
  calc _ = (-1) ^ i * bottomPoly N m i (starkNode N' l) * ((p j).eval (starkNode N' l / 2) *
        (p j₀).eval (starkNode N' l / 2)) * χ l ⟨0, hN'⟩ ^ 2 := by ring
    _ = _ := by rw [hbot, hw]; ring

/-- **The march.** Unit data at the site `j₀` of the first row extend to a solution on all rows but
the last; the last residual vanishes in the cases of the paper, and so does the solution beyond the
far wall. -/
theorem march_exists {N N' : ℕ} {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hN : 1 ≤ N) {j₀ : ℕ}
    (hj₀ : j₀ < N') :
    ∃ f : ℕ → ℕ → ℝ, (∀ i j, N ≤ i ∨ N' ≤ j → f i j = 0) ∧
      (∀ j, f 0 j = if j = j₀ then 1 else 0) ∧
      (∀ i j, i < N → j < N' →
        (i + 1 < N ∨ (∃ r, N = N' + 2 * r) ∨
          ∃ N₁ r : ℕ, N = N₁ + 2 * r ∧ n = ((N₁ : ℝ) - N') / 2 ∧ 2 * r + N' ≤ j + j₀) →
        chainOp (starkLink N m) (fun i => f i j) i + chainOp (starkLink N' n) (f i) j = 0) ∧
      (∀ r s : ℕ, N = N' + 2 * r → n = r + m + s → ∀ i j, j + j₀ + 2 * (r + s) < i →
        f i j = 0) := by
  have hN' : 1 ≤ N' := by omega
  obtain ⟨χ, h1, h2, ⟨c, hc, hbot⟩, ⟨c', hc', htop⟩, ⟨p, hp, hχ⟩, ⟨p', hp', hχ'⟩⟩ :=
    stark_eigenbasis hN' hn
  have h3 : ∀ i j, ∑ k, χ k i * χ k j = if i = j then 1 else 0 := fun i j => by
    have e : (Matrix.of χ) * (Matrix.of χ)ᵀ = 1 := by
      ext k l; rw [Matrix.mul_apply, Matrix.one_apply]; exact h2 k l
    have e' := mul_eq_one_comm.1 e
    have := congrFun (congrFun e' i) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  set Y : Fin N' → ℕ → ℝ := fun l j => if h : j < N' then χ l ⟨j, h⟩ else 0 with hY
  have hY0 : ∀ l k, N' ≤ k → Y l k = 0 := fun l k hk => by
    simp only [hY]; rw [dite_eq_right (by omega)]
  have hYχ : ∀ l (j : Fin N'), Y l j = χ l j := fun l j => by simp [hY]
  have hYop : ∀ l j, j < N' → chainOp (starkLink N' n) (Y l) j = starkNode N' l * Y l j := by
    intro l j hj
    rw [← stark_mulVec (hY0 l) ⟨j, hj⟩, hYχ l ⟨j, hj⟩]
    simp_rw [hYχ]
    exact congrFun (h1 l) ⟨j, hj⟩
  refine ⟨fun i j => ∑ l : Fin N', bottomPoly N m i (-starkNode N' l) * (Y l j * Y l j₀), ?_, ?_, ?_, ?_⟩
  · rintro i j (h | h)
    · exact sum_eq_zero fun l _ => by
        rw [bottomPoly, ite_eq_right (by omega), zero_mul]
    · exact sum_eq_zero fun l _ => by rw [hY0 l j h]; ring
  · intro j
    have e : ∀ x, bottomPoly N m 0 x = 1 := fun x => by
      rw [bottomPoly, ite_eq_left (by omega)]; simp
    simp only [e, one_mul]
    by_cases hj : j < N'
    · have := h3 ⟨j, hj⟩ ⟨j₀, hj₀⟩
      simp only [Fin.mk.injEq] at this
      rw [← this]
      exact sum_congr rfl fun l _ => by rw [← hYχ, ← hYχ]
    · rw [ite_eq_right (by omega)]
      exact sum_eq_zero fun l _ => by rw [hY0 l j (by omega)]; ring
  · intro i j hi hj hcase
    have e1 : chainOp (starkLink N m) (fun i => ∑ l : Fin N', bottomPoly N m i (-starkNode N' l) *
        (Y l j * Y l j₀)) i = ∑ l : Fin N', chainOp (starkLink N m)
          (fun i => bottomPoly N m i (-starkNode N' l)) i * (Y l j * Y l j₀) :=
      chainOp_sum univ _ (fun (l : Fin N') i => bottomPoly N m i (-starkNode N' l)) _ i
    have e2 : chainOp (starkLink N' n) (fun j => ∑ l : Fin N', bottomPoly N m i (-starkNode N' l) *
        (Y l j * Y l j₀)) j = ∑ l : Fin N', chainOp (starkLink N' n) (Y l) j *
          (bottomPoly N m i (-starkNode N' l) * Y l j₀) := by
      rw [← chainOp_sum]
      congr 1
      funext j
      exact sum_congr rfl fun l _ => by ring
    rw [e1]
    refine (congrArg _ e2).trans ?_
    rw [← sum_add_distrib]
    have e3 : ∀ l : Fin N', chainOp (starkLink N m) (fun i => bottomPoly N m i (-starkNode N' l)) i *
        (Y l j * Y l j₀) + chainOp (starkLink N' n) (Y l) j *
          (bottomPoly N m i (-starkNode N' l) * Y l j₀) =
        -(if i + 1 = N then 1 / linkProd (starkLink N m) (N - 1) else 0) *
          (nodeProd N (-starkNode N' l) * (Y l j * Y l j₀)) := fun l => by
      rw [chainOp_bottomPoly hm hi, hYop l j hj]
      split_ifs <;> ring
    rw [sum_congr rfl fun l _ => e3 l, ← mul_sum]
    rcases hcase with h | ⟨r, rfl⟩ | ⟨N₁, r, rfl, h, h'⟩
    · rw [ite_eq_right (by omega)]; ring
    · rw [sum_eq_zero fun l _ => by rw [nodeProd_eq_zero l.2, zero_mul], mul_zero]
    · have := residual_high hn h hN' htop (fun i => (hp' i).1) hχ' ⟨j, hj⟩ ⟨j₀, hj₀⟩ h'
      simp_rw [← hYχ] at this
      rw [this, mul_zero]
  · rintro r s rfl h i j hij
    simp only
    by_cases hi : i < N' + 2 * r
    · by_cases hj : j < N'
      · have := support_low hm h hN' hbot (fun i => (hp i).1) hχ ⟨j, hj⟩ ⟨j₀, hj₀⟩ hi hij
        simp_rw [← hYχ] at this
        exact this
      · exact sum_eq_zero fun l _ => by rw [hY0 l j (by omega)]; ring
    · exact sum_eq_zero fun l _ => by rw [bottomPoly, ite_eq_right hi, zero_mul]

end UniformGap.FreeRowAux

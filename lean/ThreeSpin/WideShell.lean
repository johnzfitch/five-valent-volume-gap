/-
Helper for Lemma 6.2 of "The Three-Spin Limit of the Five-Valent Volume Operator": the polynomials of
the test, as real polynomials given by their recurrence coefficients.

* `monicOP_pv`: `monicOP` is `pv` of the quotients of the norms;
* `monicOP_chain`: for the weight of a chain, `monicOP` is `pv` of the squared links;
* `opB`, `op_orth`, `op_pos`: orthogonality and positivity on the nodes `-a, …, a`;
* `op_span`: `pv s j` is in the span of the `pv s' r` with `r ≤ j` of the parity of `j`;
* `spin_rev`: reading the second chain from its other end;
* `op_cross`: the alternating binomial sum, orthogonality of the two ends.
-/
import ThreeSpin.WideSpin
import ThreeSpin.InverseRow

namespace ThreeSpin

open Matrix Finset VolumeGap UniformGap UniformGap.FreeRowAux Polynomial

lemma pv_neg (s : ℕ → ℝ) (i : ℕ) (x : ℝ) : pv s i (-x) = (-1) ^ i * pv s i x := by
  have := congrArg (Polynomial.eval x) (monoPoly_comp_neg s i)
  simpa [pv, eval_comp] using this

/-- The quotients of the norms. -/
noncomputable def opS (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else ((normOP N W i : ℚ) : ℝ) / ((normOP N W (i - 1) : ℚ) : ℝ)

theorem monicOP_pv (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) (y : ℤ) :
    ((monicOP N W i y : ℚ) : ℝ) = pv (opS N W) i y := by
  induction i using Nat.twoStepInduction with
  | zero => rw [pv_zero]; simp [monicOP]
  | one => rw [pv_one]; simp [monicOP]
  | more i h0 h1 =>
    rw [pv_succ (by simp [opS]), Nat.add_sub_cancel, ← h0, ← h1, opS, ite_eq_right (by omega),
      Nat.add_sub_cancel]
    change (((y : ℚ) * monicOP N W (i + 1) y - normOP N W (i + 1) / normOP N W i *
      monicOP N W i y : ℚ) : ℝ) = _
    push_cast; rfl

/-- The polynomials of a chain. -/
theorem monicOP_chain {N : Finset ℤ} {W : ℤ → ℚ} {s L : ℕ → ℝ} {κ : ℝ} {n : ℕ} (hκ : κ ≠ 0)
    (h0 : s 0 = 0) (hn : ∀ i ≤ n, ∑ y ∈ N, ((W y : ℚ) : ℝ) * pv s i y ^ 2 = κ * L i ^ 2)
    (hL : ∀ i ≤ n, L i ≠ 0) (hs : ∀ i < n, s (i + 1) * L i ^ 2 = L (i + 1) ^ 2) (i : ℕ)
    (hi : i ≤ n) : (∀ y : ℤ, ((monicOP N W i y : ℚ) : ℝ) = pv s i y) ∧
      ((normOP N W i : ℚ) : ℝ) = κ * L i ^ 2 := by
  have norm : ∀ i ≤ n, (∀ y : ℤ, ((monicOP N W i y : ℚ) : ℝ) = pv s i y) →
      ((normOP N W i : ℚ) : ℝ) = κ * L i ^ 2 := fun i hi h => by
    rw [← hn i hi]; unfold normOP; push_cast
    exact sum_congr rfl fun y _ => by rw [h y]
  induction i using Nat.twoStepInduction with
  | zero =>
    have : ∀ y : ℤ, ((monicOP N W 0 y : ℚ) : ℝ) = pv s 0 y := fun y => by
      rw [pv_zero]; simp [monicOP]
    exact ⟨this, norm 0 hi this⟩
  | one =>
    have : ∀ y : ℤ, ((monicOP N W 1 y : ℚ) : ℝ) = pv s 1 y := fun y => by
      rw [pv_one]; simp [monicOP]
    exact ⟨this, norm 1 hi this⟩
  | more i k0 k1 =>
    obtain ⟨a0, b0⟩ := k0 (by omega)
    obtain ⟨a1, b1⟩ := k1 (by omega)
    have : ∀ y : ℤ, ((monicOP N W (i + 2) y : ℚ) : ℝ) = pv s (i + 2) y := fun y => by
      rw [pv_succ h0, Nat.add_sub_cancel, ← a0, ← a1]
      change (((y : ℚ) * monicOP N W (i + 1) y - normOP N W (i + 1) / normOP N W i *
        monicOP N W i y : ℚ) : ℝ) = _
      push_cast
      rw [b0, b1, ← hs i (by omega)]
      have := hL i (by omega)
      field_simp
    exact ⟨this, norm _ hi this⟩

section OP

variable {a : ℕ} {w : Fin (a + 1) → ℝ} {s : ℕ → ℝ}

/-- The pairing of two polynomials on the nodes. -/
noncomputable def opB (w : Fin (a + 1) → ℝ) (s : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ l, w l * (pv s i (nd a l) * pv s j (nd a l))

lemma opB_comm (i j : ℕ) : opB w s i j = opB w s j i := sum_congr rfl fun l _ => by ring

lemma nd_rev (l : Fin (a + 1)) : nd a l.rev = -nd a l := by
  have : ((l.rev : ℕ) : ℝ) = a - l := by
    rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
  unfold nd; rw [this]; ring

theorem op_pos (hw : ∀ l, 0 < w l) {n : ℕ} (hn : n ≤ a) : 0 < opB w s n n := by
  have h0 : ∀ l ∈ (univ : Finset (Fin (a + 1))), 0 ≤ w l * (pv s n (nd a l) * pv s n (nd a l)) :=
    fun l _ => mul_nonneg (hw l).le (mul_self_nonneg _)
  refine lt_of_le_of_ne (sum_nonneg h0) fun h => ?_
  have h1 := (sum_eq_zero_iff_of_nonneg h0).1 h.symm
  obtain ⟨m1, m2⟩ := monoPoly_monic_natDegree s n
  have hinj : Function.Injective fun l : Fin (a + 1) => nd a l := fun k l h => by
    unfold nd at h
    exact Fin.ext (by exact_mod_cast (by linarith : (k : ℝ) = l))
  refine m1.ne_zero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj (fun l => ?_) (by
    rw [m2, Fintype.card_fin]; omega))
  have := h1 l (mem_univ l)
  exact mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (hw l).ne')

theorem op_orth (hr : ∀ l : Fin (a + 1), w l.rev = w l) (h0 : s 0 = 0)
    (hs : ∀ i, i < a → s (i + 1) * opB w s i i = opB w s (i + 1) (i + 1)) (n : ℕ) (hn : n ≤ a) :
    ∀ i < n, opB w s i n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have odd : ∀ k, ∑ l, w l * (nd a l * (pv s k (nd a l) * pv s k (nd a l))) = 0 := fun k => by
      have h : ∑ l, w l * (nd a l * (pv s k (nd a l) * pv s k (nd a l))) =
          -∑ l, w l * (nd a l * (pv s k (nd a l) * pv s k (nd a l))) := by
        nth_rw 1 [← Equiv.sum_comp Fin.revPerm]
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun l _ => ?_
        rw [Fin.revPerm_apply, hr, nd_rev, pv_neg]
        have : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
        linear_combination -(w l * nd a l * pv s k (nd a l) ^ 2) * this
      linarith
    have e1 : opB w s i (n + 1) = ∑ l, w l * (nd a l * (pv s i (nd a l) * pv s n (nd a l))) -
        s n * opB w s i (n - 1) := by
      unfold opB
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun l _ => by rw [pv_succ h0]; ring
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · have e2 : ∑ l, w l * (nd a l * (pv s i (nd a l) * pv s n (nd a l))) =
          opB w s (i + 1) n + s i * opB w s (i - 1) n := by
        unfold opB
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun l _ => ?_
        have := pv_succ h0 i (nd a l)
        linear_combination -(w l * pv s n (nd a l)) * this
      rw [e1, e2, ih n (by omega) (by omega) (i - 1) (by omega), mul_zero, add_zero]
      rcases Nat.lt_or_ge (i + 1) n with h' | h'
      · rw [ih n (by omega) (by omega) (i + 1) h', ih (n - 1) (by omega) (by omega) i (by omega)]
        ring
      · obtain rfl : n = i + 1 := by omega
        rw [Nat.add_sub_cancel, hs i (by omega)]; ring
    · rw [e1, odd]
      rcases Nat.eq_zero_or_pos i with rfl | h
      · rw [h0]; ring
      · rw [opB_comm, ih i (by omega) (by omega) (i - 1) (by omega)]; ring

/-- The polynomials of degree at most `R` and of the parity of `R`, on the nodes. -/
noncomputable def opU (a : ℕ) (s : ℕ → ℝ) (R : ℕ) : Submodule ℝ (Fin (a + 1) → ℝ) :=
  Submodule.span ℝ {f | ∃ r ≤ R, r % 2 = R % 2 ∧ f = fun l : Fin (a + 1) => pv s r (nd a l)}

theorem op_span {s' : ℕ → ℝ} (h0 : s 0 = 0) (h0' : s' 0 = 0) (j : ℕ) :
    (fun l : Fin (a + 1) => pv s j (nd a l)) ∈ opU a s' j := by
  have gen : ∀ {r R}, r ≤ R → r % 2 = R % 2 → (fun l : Fin (a + 1) => pv s' r (nd a l)) ∈ opU a s' R :=
    fun h1 h2 => Submodule.subset_span ⟨_, h1, h2, rfl⟩
  have mulx : ∀ R, ∀ f ∈ opU a s' R, (fun l : Fin (a + 1) => nd a l * f l) ∈ opU a s' (R + 1) := fun R f hf => by
    refine Submodule.span_induction (p := fun f _ => (fun l : Fin (a + 1) => nd a l * f l) ∈ opU a s' (R + 1))
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨r, h1, h2, rfl⟩
      have : (fun l : Fin (a + 1) => nd a l * pv s' r (nd a l)) =
          (fun l : Fin (a + 1) => pv s' (r + 1) (nd a l)) +
            s' r • fun l : Fin (a + 1) => pv s' (r - 1) (nd a l) := by
        funext l
        have := pv_succ h0' r (nd a l)
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
      rw [this]
      refine Submodule.add_mem _ (gen (by omega) (by omega)) ?_
      rcases Nat.eq_zero_or_pos r with rfl | h
      · rw [h0', zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (gen (by omega) (by omega))
    · convert Submodule.zero_mem (opU a s' (R + 1)) using 1; funext l; simp
    · intro f g _ _ hf hg
      convert Submodule.add_mem _ hf hg using 1; funext l; simp [mul_add]
    · intro c f _ hf
      convert Submodule.smul_mem _ c hf using 1; funext l; simp [mul_left_comm]
  have mono : ∀ R, opU a s' R ≤ opU a s' (R + 2) := fun R =>
    Submodule.span_mono fun f ⟨r, h1, h2, h3⟩ => ⟨r, by omega, by omega, h3⟩
  induction j using Nat.twoStepInduction with
  | zero => simp only [pv_zero]; have := gen (R := 0) le_rfl rfl; simpa only [pv_zero] using this
  | one => simp only [pv_one]; have := gen (R := 1) le_rfl rfl; simpa only [pv_one] using this
  | more j k0 k1 =>
    have : (fun l : Fin (a + 1) => pv s (j + 2) (nd a l)) =
        (fun l : Fin (a + 1) => nd a l * pv s (j + 1) (nd a l)) -
          s (j + 1) • fun l : Fin (a + 1) => pv s j (nd a l) := by
      funext l; rw [pv_succ h0]; rfl
    rw [this]
    exact Submodule.sub_mem _ (mulx _ _ k1) (Submodule.smul_mem _ _ (mono _ k0))

end OP

section Rev

variable {a : ℕ} {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}

lemma spinS_zero : spinS a 0 = 0 := by simp [spinS]

/-- **The second chain read from its other end.** -/
theorem spin_rev (hχ : EigBasis (jacobi (a + 1) (spinLink a)) (fun k => nd a k) χ)
    (h0 : ∀ k, 0 < χ k 0) (ha : 1 ≤ a) : ∃ ρ : Fin (a + 1) → ℝ, (∀ l, ρ l ^ 2 = 1) ∧
      (∀ l j, χ l j.rev = ρ l * χ l j) ∧ ∀ l, ρ l = (-1) ^ (l : ℕ) * ρ 0 := by
  have hrev : jacobi (a + 1) (fun j => spinLink a (a + 1 - j)) = jacobi (a + 1) (spinLink a) :=
    jacobi_congr fun k hk hk' => by
      unfold spinLink
      rw [Nat.cast_sub (by omega)]
      congr 1; push_cast; ring
  have hev : ∀ l, jacobi (a + 1) (spinLink a) *ᵥ χ l = nd a l • χ l := fun l => by
    funext i
    have h1 := congrFun (congrFun hχ.eig l) i
    rw [diagonal_mul, Matrix.mul_apply] at h1
    rw [Pi.smul_apply, smul_eq_mul, ← h1]
    change ∑ k, jacobi (a + 1) (spinLink a) i k * χ l k = _
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm]
    congr 1
    exact congrFun (congrFun hχ.symm k) i
  set ρ : Fin (a + 1) → ℝ := fun l => χ l (Fin.last a) / χ l 0 with hρ
  have h2 : ∀ l j, χ l j.rev = ρ l * χ l j := fun l j => by
    have h := jacobi_reverse (hev l)
    rw [hrev] at h
    have e1 := jacobi_eigenvector_entry (by omega) h j
    have e2 := jacobi_eigenvector_entry (by omega) (hev l) j
    have hL := spin_link_ne j
    have h3 := (h0 l).ne'
    change χ l j.rev * _ = χ l (Fin.rev 0) * _ at e1
    change χ l j * _ = χ l 0 * _ at e2
    rw [Fin.rev_zero] at e1
    refine mul_right_cancel₀ hL ?_
    rw [e1, hρ]; dsimp only
    rw [mul_assoc, e2]; field_simp
  refine ⟨ρ, fun l => ?_, h2, ?_⟩
  · have o := eig_orth hχ l l
    rw [ite_eq_left rfl] at o
    have o' := o
    rw [← Equiv.sum_comp Fin.revPerm] at o'
    simp only [Fin.revPerm_apply, h2] at o'
    calc ρ l ^ 2 = ρ l ^ 2 * ∑ i, χ l i * χ l i := by rw [o, mul_one]
      _ = ∑ i, ρ l * χ l i * (ρ l * χ l i) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = 1 := o'
  · set P : ℕ → ℝ := fun k => pv (spinS a) a (nd a k) with hP
    have hrec : ∀ k : ℕ, ((a : ℝ) - k) * P (k + 1) + k * (if k = 0 then 0 else P (k - 1)) =
        -a * P k := fun k => by
      have hd := spin_dual a a (nd a k)
      change (a : ℝ) * pv (spinS a) a (nd a k) - (a - nd a k) / 2 * pv (spinS a) a (nd a k + 2) -
        (a + nd a k) / 2 * pv (spinS a) a (nd a k - 2) = 2 * a * pv (spinS a) a (nd a k) at hd
      have e4 : ((a : ℝ) - nd a k) / 2 = a - k := by unfold nd; ring
      have e5 : ((a : ℝ) + nd a k) / 2 = k := by unfold nd; ring
      rw [e4, e5, nd_add_two] at hd
      split_ifs with h
      · rw [h] at hd ⊢; push_cast at hd ⊢; simp only [hP]; linarith
      · have := nd_add_two a (k - 1)
        rw [Nat.sub_add_cancel (by omega)] at this
        rw [← this, add_sub_cancel_right, this] at hd
        simp only [hP]; linarith
    have hh : ∀ n < a, P (n + 1) = -P n := fun n => by
      induction n with
      | zero =>
        intro _
        have h5 := hrec 0
        have ha' : (a : ℝ) ≠ 0 := by positivity
        refine mul_left_cancel₀ ha' ?_
        simp at h5 ⊢; linarith
      | succ n ihn =>
        intro hn
        have h5 := hrec (n + 1)
        rw [ite_eq_right (by omega), Nat.add_sub_cancel] at h5
        have h6 := ihn (by omega)
        have h7 : (0 : ℝ) < (a : ℝ) - (n + 1 : ℕ) := by
          have : ((n + 1 : ℕ) : ℝ) + 1 ≤ a := by exact_mod_cast hn
          linarith
        refine mul_left_cancel₀ h7.ne' ?_
        have h8 : P n = -P (n + 1) := by linarith
        rw [h8] at h5
        linarith
    have halt : ∀ k ≤ a, P k = (-1) ^ k * P 0 := fun k => by
      induction k with
      | zero => intro _; simp
      | succ k ih => intro hk; rw [hh k (by omega), ih (by omega), pow_succ]; ring
    have hval : ∀ l : Fin (a + 1), ρ l * linkProd (spinLink a) a = P l := fun l => by
      have := spin_entry hχ l (Fin.last a)
      rw [Fin.val_last] at this
      have h3 := (h0 l).ne'
      rw [hρ]; dsimp only
      rw [div_mul_eq_mul_div, this, mul_div_cancel_left₀ _ h3]
    intro l
    have hL := spin_link_ne (Fin.last a)
    rw [Fin.val_last] at hL
    refine mul_right_cancel₀ hL ?_
    rw [hval, halt l (by omega), mul_assoc, hval]; rfl

/-- **The two ends are orthogonal**: an alternating binomial sum. -/
theorem op_cross {b m r r' : ℕ} (s s' : ℕ → ℝ) (h : 2 * m + r + r' < a) :
    ∑ l : Fin (a + 1), (-1 : ℝ) ^ (l : ℕ) * (Nat.choose a l : ℝ) * wR b m (nd a l) *
      (pv s r (nd a l) * pv s' r' (nd a l)) = 0 := by
  set y : ℝ[X] := C 2 * X - C (a : ℝ) with hy
  have hyd : y.natDegree ≤ 1 := by rw [hy]; compute_degree
  set G : ℝ[X] := (∏ j ∈ Icc 1 m, (C (((b : ℝ) + 2 * j) ^ 2) - y ^ 2)) *
    ((monoPoly s r).comp y * (monoPoly s' r').comp y) with hG
  have hd : G.natDegree < a := by
    have d1 : (∏ j ∈ Icc 1 m, (C (((b : ℝ) + 2 * j) ^ 2) - y ^ 2)).natDegree ≤ 2 * m := by
      refine (natDegree_prod_le _ _).trans ?_
      calc _ ≤ ∑ j ∈ Icc 1 m, 2 := sum_le_sum fun j _ => by
            refine (natDegree_sub_le _ _).trans (max_le ((natDegree_C _).le.trans (by omega)) ?_)
            exact natDegree_pow_le.trans (by omega)
        _ = 2 * m := by simp [mul_comm]
    have d2 : ∀ (t : ℕ → ℝ) (n : ℕ), ((monoPoly t n).comp y).natDegree ≤ n := fun t n => by
      refine natDegree_comp_le.trans ?_
      rw [(monoPoly_monic_natDegree t n).2]
      exact (Nat.mul_le_mul_left n hyd).trans (by omega)
    have d3 := natDegree_mul_le (p := ∏ j ∈ Icc 1 m, (C (((b : ℝ) + 2 * j) ^ 2) - y ^ 2))
      (q := (monoPoly s r).comp y * (monoPoly s' r').comp y)
    have d4 := natDegree_mul_le (p := (monoPoly s r).comp y) (q := (monoPoly s' r').comp y)
    have := d2 s r; have := d2 s' r'
    rw [hG]; omega
  have key := alternating_sum_eq_zero G hd
  rw [← Fin.sum_univ_eq_sum_range (fun l => (-1 : ℝ) ^ l *
    (1 / ((l.factorial : ℝ) * ((a - l).factorial : ℝ))) * G.eval (l : ℝ))] at key
  have ha : (a.factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_zero (a.factorial : ℝ), ← key, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  have e1 : (a.choose l : ℝ) = a.factorial / ((l : ℕ).factorial * (a - l).factorial) :=
    Nat.cast_choose ℝ (by omega)
  have e2 : G.eval ((l : ℕ) : ℝ) = wR b m (nd a l) * (pv s r (nd a l) * pv s' r' (nd a l)) := by
    have : y.eval ((l : ℕ) : ℝ) = nd a l := by rw [hy]; simp [nd]
    rw [hG, eval_mul, eval_mul, eval_comp, eval_comp, this, eval_prod]
    unfold wR pv
    congr 1
    exact prod_congr rfl fun j _ => by simp only [eval_sub, eval_pow, eval_C, this]
  rw [e2, e1]
  field_simp

end Rev

end ThreeSpin

/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): the two endpoint
weights for every label `n = (d - a)/2`, integral or half-integral, and Theorem 1.3 for them.

* `spin_entries`: the entries of an eigenbasis in terms of `orthoOP`, and the quotients of the norms;
* `spinNm`, `spinNp`: rational weights proportional to `D_D/D_A` and `1/(D_D D_A)`;
* `spin_weights`: Theorem 1.3 for both, without a condition on the parity of `d - a`.
-/
import LowerDegrees.SimMain
import SharpSlope.FiniteEnds

namespace LowerDegrees

open Matrix Finset Module.End UniformGap ThreeSpin SharpSlope UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

/-- An orthogonal matrix whose rows are the values of the orthonormal polynomials of `ν` at the nodes, times
the first entries `f`. -/
structure SpinEnd (a : ℕ) (η : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ) (f : Fin (a + 1) → ℝ) (ν : ℤ → ℚ)
    (C : ℝ) : Prop where
  row : ∀ l l', ∑ j, η l j * η l' j = if l = l' then 1 else 0
  even : EvenW (nodes a) ν
  pos : 0 < C
  wt : ∀ l : Fin (a + 1), ((ν (2 * (l : ℕ) - a) : ℚ) : ℝ) = C * f l ^ 2
  entry : ∀ l j : Fin (a + 1), η l j = √C * f l * orthoOP (nodes a) ν j (2 * (l : ℕ) - a)

theorem spin_nd (a l : ℕ) : (((2 * (l : ℤ) - a : ℤ)) : ℝ) = nd a l := by unfold nd; push_cast; ring

theorem spin_sum_nodes (a : ℕ) (g : ℤ → ℝ) : ∑ y ∈ nodes a, g y = ∑ l : Fin (a + 1), g (2 * (l : ℕ) - a) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => g (2 * i - a))]
  symm
  refine sum_nbij' (fun i : ℕ => 2 * (i : ℤ) - a) (fun y => ((y + a) / 2).toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [nodes, mem_filter, mem_Icc, mem_range] at *; omega
  · intro y hy; simp only [nodes, mem_filter, mem_Icc, mem_range] at *; omega
  · intro i hi; omega
  · intro y hy; simp only [nodes, mem_filter, mem_Icc] at hy; omega
  · intro i _; rfl

/-- **The entries of an eigenbasis.** -/
theorem spin_entries {a : ℕ} {η : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ} {f : Fin (a + 1) → ℝ} {ν : ℤ → ℚ}
    {C : ℝ} {y s : ℕ → ℝ} (row : ∀ l l', ∑ j, η l j * η l' j = if l = l' then 1 else 0)
    (col : ∀ i j, ∑ l, η l i * η l j = if i = j then 1 else 0) (hy : ∀ j, 1 ≤ j → j ≤ a → 0 < y j)
    (h0 : s 0 = 0) (hs : ∀ j, 1 ≤ j → j ≤ a → s j = y j ^ 2)
    (he : ∀ l j : Fin (a + 1), η l j * linkProd y j = f l * pv s j (nd a l)) (even : EvenW (nodes a) ν)
    (hC : 0 < C) (wt : ∀ l : Fin (a + 1), ((ν (2 * (l : ℕ) - a) : ℚ) : ℝ) = C * f l ^ 2) :
    SpinEnd a η f ν C ∧ ∀ j < a, ((normOP (nodes a) ν (j + 1) / normOP (nodes a) ν j : ℚ) : ℝ) = y (j + 1) ^ 2 := by
  have hL : ∀ i ≤ a, 0 < linkProd y i := fun i hi => prod_pos fun j hj => hy _ (by omega) (by
    have := mem_range.1 hj; omega)
  have hn : ∀ i ≤ a, ∑ x ∈ nodes a, ((ν x : ℚ) : ℝ) * pv s i x ^ 2 = C * linkProd y i ^ 2 := fun i hi => by
    rw [spin_sum_nodes a fun x => ((ν x : ℚ) : ℝ) * pv s i x ^ 2]
    have h1 := col ⟨i, by omega⟩ ⟨i, by omega⟩
    rw [ite_eq_left rfl] at h1
    calc _ = C * linkProd y i ^ 2 * ∑ l, η l ⟨i, by omega⟩ * η l ⟨i, by omega⟩ := by
          rw [mul_sum]
          refine sum_congr rfl fun l _ => ?_
          rw [wt, spin_nd]
          have := he l ⟨i, by omega⟩
          dsimp only at this
          linear_combination (-C * (f l * pv s i (nd a l) + η l ⟨i, by omega⟩ * linkProd y i)) * this
      _ = _ := by rw [h1, mul_one]
  have ch := monicOP_chain (N := nodes a) (W := ν) (s := s) (L := linkProd y) (n := a) hC.ne' h0 hn
    (fun i hi => (hL i hi).ne') fun i hi => by rw [hs _ (by omega) hi, linkProd_succ]; ring
  refine ⟨⟨row, even, hC, wt, fun l j => ?_⟩, fun j hj => ?_⟩
  · have hj := Nat.lt_succ_iff.1 j.2
    obtain ⟨c1, c2⟩ := ch j hj
    have p := hL j hj
    unfold orthoOP
    rw [c1, c2, spin_nd, Real.sqrt_mul hC.le, Real.sqrt_sq p.le]
    have := Real.sqrt_pos.2 hC
    have := he l j
    field_simp
    linarith
  · push_cast
    rw [(ch (j + 1) hj).2, (ch j hj.le).2, linkProd_succ]
    have := hL j hj.le
    field_simp

/-! ### The weights -/

/-- `∏_{t < l} (n + 1 + t)`. -/
def spinP (n : ℚ) (l : ℕ) : ℚ := ∏ t ∈ range l, (n + 1 + t)

theorem spinP_pos {n : ℚ} (hn : 0 ≤ n) (l : ℕ) : 0 < spinP n l := prod_pos fun t _ => by positivity

theorem spinP_gamma {n : ℚ} (hn : 0 ≤ n) (l : ℕ) :
    Real.Gamma ((n : ℝ) + 1 + l) = Real.Gamma ((n : ℝ) + 1) * (spinP n l : ℝ) := by
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  induction l with
  | zero => simp [spinP]
  | succ l ih =>
    rw [show (n : ℝ) + 1 + ((l + 1 : ℕ) : ℝ) = n + 1 + l + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), ih, spinP, spinP, prod_range_succ]
    push_cast; ring

/-- The weight at the bottom, `D_D/D_A`. -/
def spinNm (a : ℕ) (n : ℚ) (y : ℤ) : ℚ := spinP n ((a + y) / 2).toNat * spinP n ((a - y) / 2).toNat /
  ((((a + y) / 2).toNat.factorial : ℚ) * (((a - y) / 2).toNat.factorial : ℚ))
/-- The weight at the top, `1/(D_D D_A)`. -/
def spinNp (a : ℕ) (n : ℚ) (y : ℤ) : ℚ := 1 / (spinP n ((a + y) / 2).toNat * spinP n ((a - y) / 2).toNat *
  ((((a + y) / 2).toNat.factorial : ℚ) * (((a - y) / 2).toNat.factorial : ℚ)))

theorem spinNm_even (a : ℕ) {n : ℚ} (hn : 0 ≤ n) : EvenW (nodes a) (spinNm a n) := by
  refine ⟨(evenW_rayW a 0).neg_mem, fun y _ => ?_, fun y _ => ?_⟩
  · unfold spinNm
    rw [show (a : ℤ) + -y = a - y by ring, show (a : ℤ) - -y = a + y by ring]; ring
  · unfold spinNm
    have := spinP_pos hn ((a + y) / 2).toNat
    have := spinP_pos hn ((a - y) / 2).toNat
    positivity

theorem spinNp_even (a : ℕ) {n : ℚ} (hn : 0 ≤ n) : EvenW (nodes a) (spinNp a n) := by
  refine ⟨(evenW_rayW a 0).neg_mem, fun y _ => ?_, fun y _ => ?_⟩
  · unfold spinNp
    rw [show (a : ℤ) + -y = a - y by ring, show (a : ℤ) - -y = a + y by ring]; ring
  · unfold spinNp
    have := spinP_pos hn ((a + y) / 2).toNat
    have := spinP_pos hn ((a - y) / 2).toNat
    positivity

theorem spin_dt {a : ℕ} {n : ℚ} (hn : 0 ≤ n) {l : ℕ} (hl : l ≤ a) : starkDt (a + 1) n l =
    Real.Gamma ((n : ℝ) + 1) ^ 2 * ((spinP n l : ℝ) * (spinP n (a - l) : ℝ)) := by
  unfold starkDt
  have : (n : ℝ) + ((a + 1 : ℕ) : ℝ) - l = n + 1 + ((a - l : ℕ) : ℝ) := by
    rw [Nat.cast_sub hl]; push_cast; ring
  rw [this, spinP_gamma hn, spinP_gamma hn]; ring

theorem spin_idx {a l : ℕ} (hl : l ≤ a) : (((a : ℤ) + (2 * (l : ℤ) - a)) / 2).toNat = l ∧
    (((a : ℤ) - (2 * (l : ℤ) - a)) / 2).toNat = a - l := by omega

theorem spinNm_val {a : ℕ} {n : ℚ} (hn : 0 ≤ n) {l : ℕ} (hl : l ≤ a) :
    ((spinNm a n (2 * (l : ℤ) - a) : ℚ) : ℝ) =
      1 / Real.Gamma ((n : ℝ) + 1) ^ 2 * (starkDt (a + 1) n l / starkDq (a + 1) l) := by
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < n + 1)).ne'
  unfold spinNm
  rw [(spin_idx hl).1, (spin_idx hl).2, spin_dt hn hl, starkDq, Nat.add_sub_cancel]
  push_cast
  field_simp

theorem spinNp_val {a : ℕ} {n : ℚ} (hn : 0 ≤ n) {l : ℕ} (hl : l ≤ a) :
    ((spinNp a n (2 * (l : ℤ) - a) : ℚ) : ℝ) =
      Real.Gamma ((n : ℝ) + 1) ^ 2 * (1 / (starkDq (a + 1) l * starkDt (a + 1) n l)) := by
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have := (Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < n + 1)).ne'
  have := (spinP_pos hn l).ne'
  have := (spinP_pos hn (a - l)).ne'
  unfold spinNp
  rw [(spin_idx hl).1, (spin_idx hl).2, spin_dt hn hl, starkDq, Nat.add_sub_cancel]
  push_cast
  field_simp

/-- The two ends of the second chain, with the links of the two weights. -/
theorem spin_ends {a : ℕ} {n : ℚ} (hn : 1 ≤ n) {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}
    (hχ : EigBasis (jacobi (a + 1) (starkLink (a + 1) n)) (fun k => nd a k) χ) {C C' : ℝ} (hC : 0 < C)
    (hC' : 0 < C') (f0 : ∀ k, χ k 0 ^ 2 = C * (starkDt (a + 1) n k / starkDq (a + 1) k))
    (g0 : ∀ k, χ k (Fin.last a) ^ 2 = C' * (1 / (starkDq (a + 1) k * starkDt (a + 1) n k))) :
    (∃ C₁, SpinEnd a χ (fun l => χ l 0) (spinNm a n) C₁) ∧
    (∃ C₂, SpinEnd a (Matrix.of fun l j => χ l j.rev) (fun l => χ l (Fin.last a)) (spinNp a n) C₂) ∧
    (∀ j < a, ((normOP (nodes a) (spinNm a n) (j + 1) / normOP (nodes a) (spinNm a n) j : ℚ) : ℝ) =
      starkSq (n + (a + 1 : ℕ)) n (n + (j + 1 : ℕ))) ∧
    ∀ j < a, ((normOP (nodes a) (spinNp a n) (j + 1) / normOP (nodes a) (spinNp a n) j : ℚ) : ℝ) =
      starkSq (n + (a + 1 : ℕ)) n (n + (a - j : ℕ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℚ) ≤ n := zero_le_one.trans hn
  have G := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < n + 1)
  have r1 := eig_orth hχ
  have c1 := eig_col_orth hχ
  have lp : ∀ j, 1 ≤ j → j ≤ a → 0 < starkSq (n + (a + 1 : ℕ)) n (n + j) := fun j h1 h2 =>
    starkSq_pos (by linarith) h1 (by omega)
  obtain ⟨e1, l1⟩ := spin_entries (η := χ) (f := fun l => χ l 0) (ν := spinNm a n)
    (C := 1 / Real.Gamma ((n : ℝ) + 1) ^ 2 / C) (y := starkLink (a + 1) n)
    (s := starkS (n + (a + 1 : ℕ)) n) r1 c1 (fun j h1 h2 => Real.sqrt_pos.2 (lp j h1 h2))
    (by unfold starkS; push_cast; rw [add_zero]; exact starkSq_self _ _)
    (fun j h1 h2 => (Real.sq_sqrt (lp j h1 h2).le).symm) (fun l j => fin_entry hn' hχ l j)
    (spinNm_even a hn0) (by positivity) (fun l => by
      rw [spinNm_val hn0 (Nat.lt_succ_iff.1 l.2), f0]; field_simp)
  have r2 : ∀ l l', ∑ j : Fin (a + 1), χ l j.rev * χ l' j.rev = if l = l' then 1 else 0 := fun l l' => by
    rw [← r1 l l']
    exact Equiv.sum_comp Fin.revPerm fun j => χ l j * χ l' j
  have c2 : ∀ i j : Fin (a + 1), ∑ l, χ l i.rev * χ l j.rev = if i = j then 1 else 0 := fun i j => by
    have := c1 i.rev j.rev
    simp only [Fin.rev_inj] at this
    exact this
  have rl : ∀ j, 1 ≤ j → j ≤ a → revLink a n j ^ 2 = starkSq (n + (a + 1 : ℕ)) n (n + (a + 1 - j : ℕ)) :=
    fun j h1 h2 => Real.sq_sqrt (lp _ (by omega) (by omega)).le
  obtain ⟨e2, l2⟩ := spin_entries (η := Matrix.of fun l j => χ l j.rev) (f := fun l => χ l (Fin.last a))
    (ν := spinNp a n) (C := Real.Gamma ((n : ℝ) + 1) ^ 2 / C') (y := revLink a n) (s := revS a n) r2 c2
    (fun j h1 h2 => Real.sqrt_pos.2 (lp (a + 1 - j) (by omega) (by omega))) (revS_zero a n)
    (fun j _ _ => rfl) (fun l j => fin_entry_rev hχ l j)
    (spinNp_even a hn0) (by positivity) (fun l => by
      rw [spinNp_val hn0 (Nat.lt_succ_iff.1 l.2), g0]; field_simp)
  refine ⟨⟨_, e1⟩, ⟨_, e2⟩, fun j hj => ?_, fun j hj => ?_⟩
  · rw [l1 j hj]; exact Real.sq_sqrt (lp (j + 1) (by omega) (by omega)).le
  · rw [l2 j hj, rl _ (by omega) (by omega), show a + 1 - (j + 1) = a - j by omega]

/-- **Theorem 1.3 for the two endpoint weights**, for `d - a` even or odd. -/
theorem spin_weights {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a b d : ℕ, 1 ≤ a → a < b → (b - a) % 2 = 0 →
    b + 2 * m ≤ d → ∀ n : ℚ, n = ((d : ℚ) - a) / 2 →
    SimExtends m a b (spinNm a n) K ∧ SimExtends m a b (spinNp a n) K := by
  obtain ⟨K₁, c₁, ε₁, hc₁, hε₁, H⟩ := ends_profile hm
  obtain ⟨T₁, t₁⟩ := extension_of_profile' hm (K := K₁) hc₁ hε₁
  refine ⟨max T₁ 0, le_max_right _ _, fun a b d ha hab hpar hd n hnd => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, b = a + 2 * x := ⟨(b - a) / 2, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, d = b + 2 * m + w := ⟨d - b - 2 * m, by omega⟩
  have x1 : 1 ≤ x := by omega
  have bR : (b : ℝ) = a + 2 * x := by exact_mod_cast hx
  have xR : (1 : ℝ) ≤ x := by exact_mod_cast x1
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have w0 : (0 : ℝ) ≤ (w : ℝ) / 2 := by positivity
  have nR : (n : ℝ) = x + m + (w : ℝ) / 2 := by rw [hnd, hw, hx]; push_cast; ring
  have n1 : (m : ℝ) + 1 ≤ n := by linarith
  have nq : (1 : ℚ) ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
  have n0 : (0 : ℚ) ≤ n := zero_le_one.trans nq
  have nT : ((m : ℝ) + 1) * (b + m) ≤ n * (n + a + 1) := by
    rw [bR, nR]; exact ends_nT xR a0 m0 w0
  obtain ⟨χ, hχ, ⟨C, hC, f0⟩, C', hC', g0⟩ := fin_basis a (n := n) (by linarith)
  obtain ⟨-, -, l1, l2⟩ := spin_ends nq hχ hC hC' f0 g0
  have E1 := spinNm_even a n0
  have E2 := spinNp_even a n0
  have P1 := H _ a b n (n + a + 1) 1 n ⟨E1, hm, ha, by omega, Or.inl ⟨rfl, rfl⟩, rfl, n1, nT, fun j hj => by
    rcases hj.eq_or_lt with rfl | hj
    · rw [E1.norm_zero (by rw [card_nodes])]
      push_cast; rw [zero_div, one_mul, show (n : ℝ) + j + 1 = n + (j + 1) by ring, sub_self]; simp
    · rw [l1 j hj]; unfold starkSq; push_cast; ring_nf⟩ (by omega)
  have P2 := H _ a b n (n + a + 1) (-1) (n + a + 1) ⟨E2, hm, ha, by omega, Or.inr ⟨rfl, rfl⟩, rfl, n1, nT,
    fun j hj => by
      rcases hj.eq_or_lt with rfl | hj
      · rw [E2.norm_zero (by rw [card_nodes])]
        push_cast; rw [zero_div, show (n : ℝ) + j + 1 + -1 * (j + 1) = n by ring, sub_self]; simp
      · rw [l2 j hj]; unfold starkSq; rw [Nat.cast_sub hj.le]; push_cast; ring_nf⟩ (by omega)
  exact ⟨SimExtends.mono hab E1.pos (le_max_left _ _) (t₁ a b _ _ ha hab hpar E1.pos E1.even P1),
    SimExtends.mono hab E2.pos (le_max_left _ _) (t₁ a b _ _ ha hab hpar E2.pos E2.even P2)⟩

end LowerDegrees

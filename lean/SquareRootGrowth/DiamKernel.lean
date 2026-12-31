/-
"Square-root growth for four outer spins of bounded diameter", Sections 1 and 7: the localized moments are bounded in
the input norm, and the kernel has a free first row when the outer spins are paired as in "A Uniform Volume Gap at
Equal Weights", Section 3.
-/
import SquareRootGrowth.DiamRound
import UniformGap.FreeRow

namespace SquareRootGrowth.Diam

open Finset UniformGap VolumeGap

lemma bump_nonneg (x : ℝ) : 0 ≤ bump x := le_max_left _ _
lemma bump_le_one (x : ℝ) : bump x ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (4 * x - 3)])
lemma bump_zero {x : ℝ} (h : 1 ≤ x) : bump x = 0 :=
  max_eq_left (by linarith [le_abs_self (4 * x - 3)])

/-- The localized moments are bounded by the input norm. -/
theorem mom_le {c : Spins} (hc : Fit c) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 1 ≤ δ * kap c) (w : ℕ → ℕ → ℝ) (j : ℕ) :
    |mom c δ w j| ≤ 14 / δ * √(massD c w) := by
  classical
  have hκ := kap_pos c
  set T := δ * kap c with hTd
  have hT0 : 0 < T := by linarith
  have hTκ : T ≤ kap c := by rw [hTd]; nlinarith
  set P := (nds c).filter fun p => (p.1 : ℝ) + p.2 - 1 ≤ T with hP
  have hterm : ∀ p ∈ nds c, |bump (((p.1 : ℝ) + p.2 - 1) / T) * (((p.1 : ℝ) - p.2) / T) ^ j * w p.1 p.2| ≤
      if (p.1 : ℝ) + p.2 - 1 ≤ T then |w p.1 p.2| else 0 := by
    intro p hp
    obtain ⟨g1, g2, -⟩ := (mem_nds hc).1 hp
    have g1' : (1 : ℝ) ≤ p.1 := by exact_mod_cast g1
    have g2' : (1 : ℝ) ≤ p.2 := by exact_mod_cast g2
    split_ifs with h
    · rw [abs_mul, abs_mul, abs_of_nonneg (bump_nonneg _), abs_pow]
      have h1 : |((p.1 : ℝ) - p.2) / T| ≤ 1 := by
        rw [abs_div, abs_of_pos hT0, div_le_one hT0, abs_le]; constructor <;> linarith
      have h2 := pow_le_one₀ (n := j) (abs_nonneg _) h1
      calc _ ≤ 1 * 1 * |w p.1 p.2| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            exact mul_le_mul (bump_le_one _) h2 (by positivity) zero_le_one
        _ = _ := by ring
    · rw [bump_zero (by rw [le_div_iff₀ hT0]; linarith)]; simp
  have hsum : |∑ p ∈ nds c, bump (((p.1 : ℝ) + p.2 - 1) / T) * (((p.1 : ℝ) - p.2) / T) ^ j * w p.1 p.2| ≤
      ∑ p ∈ P, |w p.1 p.2| := by
    rw [hP, sum_filter]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
  have hcs := sum_mul_sq_le_sq_mul_sq P (fun p => |w p.1 p.2| / √(Ds c.S p.1 p.2)) (fun p => √(Ds c.S p.1 p.2))
  have e1 : ∑ p ∈ P, |w p.1 p.2| / √(Ds c.S p.1 p.2) * √(Ds c.S p.1 p.2) = ∑ p ∈ P, |w p.1 p.2| :=
    sum_congr rfl fun p _ => div_mul_cancel₀ _ (Real.sqrt_pos.2 (Ds_pos _ _ _)).ne'
  have hm0 : 0 ≤ massD c w := sum_nonneg fun p _ => div_nonneg (sq_nonneg _) (Ds_pos _ _ _).le
  have e2 : ∑ p ∈ P, (|w p.1 p.2| / √(Ds c.S p.1 p.2)) ^ 2 ≤ massD c w := by
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (show P ⊆ nds c from filter_subset _ _) fun p _ _ =>
      div_nonneg (sq_nonneg (w p.1 p.2)) (Ds_pos c.S p.1 p.2).le)
    exact sum_congr rfl fun p _ => by rw [div_pow, Real.sq_sqrt (Ds_pos _ _ _).le, sq_abs]
  have e3 : ∑ p ∈ P, √(Ds c.S p.1 p.2) ^ 2 ≤ T ^ 2 * (7 * kap c) ^ 2 := by
    have h1 : ∀ p ∈ P, √(Ds c.S p.1 p.2) ^ 2 ≤ (7 * kap c) ^ 2 := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      obtain ⟨g1, g2, g3, -⟩ := (mem_nds hc).1 hp1
      have g2' : (1 : ℝ) ≤ p.2 := by exact_mod_cast g2
      rw [Real.sq_sqrt (Ds_pos _ _ _).le]
      refine Ds_le g1 g2 g3 hc.pos ?_
      have : (c.S : ℝ) + 1 = 2 * kap c := by unfold kap; ring
      linarith
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsub : P ⊆ Icc 1 ⌊T⌋₊ ×ˢ Icc 1 ⌊T⌋₊ := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      obtain ⟨g1, g2, -⟩ := (mem_nds hc).1 hp1
      have g1' : (1 : ℝ) ≤ p.1 := by exact_mod_cast g1
      have g2' : (1 : ℝ) ≤ p.2 := by exact_mod_cast g2
      exact mem_product.2 ⟨mem_Icc.2 ⟨g1, Nat.le_floor (by linarith)⟩, mem_Icc.2 ⟨g2, Nat.le_floor (by linarith)⟩⟩
    have h2 := card_le_card hsub
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel] at h2
    have h3 : (P.card : ℝ) ≤ (⌊T⌋₊ : ℝ) * ⌊T⌋₊ := by exact_mod_cast h2
    have h4 := Nat.floor_le hT0.le
    have h5 : (0 : ℝ) ≤ ⌊T⌋₊ := Nat.cast_nonneg _
    nlinarith
  rw [e1] at hcs
  have h6 : (∑ p ∈ P, |w p.1 p.2|) ≤ √(massD c w) * (T * (7 * kap c)) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hm0, mul_pow]
    exact hcs.trans (mul_le_mul e2 e3 (sum_nonneg fun _ _ => sq_nonneg _) hm0)
  unfold mom
  rw [← hTd, abs_div, abs_of_pos (by positivity : 0 < T ^ 2), div_le_iff₀ (by positivity)]
  refine (hsum.trans h6).trans ?_
  have h7 : 14 / δ * √(massD c w) * T ^ 2 = √(massD c w) * (T * (14 * kap c)) := by
    rw [sq, show T * T = δ * kap c * T by rw [← hTd]]; field_simp
  rw [h7]
  have := Real.sqrt_nonneg (massD c w)
  gcongr; norm_num

/-- The two pairs in the opposite order, so that the pair `(a₄, a₅)` comes first. -/
def swp (c : Spins) : Spins := ⟨c.S, c.a₄, c.a₅, c.a₂, c.a₃⟩

lemma swp_src {c : Spins} (x y : ℤ) : (y, x) ∈ (swp c).src ↔ (x, y) ∈ c.src := by
  unfold Spins.src Spins.sites swp
  simp only [mem_filter, mem_gridSite, col_false]
  constructor <;> intro h <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

lemma swp_tgt {c : Spins} (x y : ℤ) : (y, x) ∈ (swp c).tgt ↔ (x, y) ∈ c.tgt := by
  unfold Spins.tgt Spins.sites swp
  simp only [mem_filter, mem_gridSite, col_true]
  constructor <;> intro h <;> refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega

/-- **The free first row**: the kernel of `Z` takes any values on the first row. -/
theorem kernel_free {c : Spins} (hc : Fit c) (hp : (swp c).Pairing) (φ : ℕ → ℝ) :
    ∃ v, OnNds c v ∧ forceD c v = 0 ∧ ∀ i l : ℕ, (i, l) ∈ nds c → (i : ℝ) + l - 1 = c.n → v i l = φ i := by
  obtain ⟨ψ, h1, h2, h3⟩ := free_row_exists hp
    (fun p => (-1) ^ (((p.1 + 2) / 2).toNat) * φ ((p.1 + p.2 + 2 - c.S) / 4).toNat)
  let v : ℕ → ℕ → ℝ := fun i l => (-1) ^ (i + l) * ψ ((nst c.S (i, l)).2, (nst c.S (i, l)).1)
  have hv : ∀ i l, v i l = (-1) ^ (i + l) * ψ ((nst c.S (i, l)).2, (nst c.S (i, l)).1) := fun _ _ => rfl
  have hon : OnNds c v := fun i l h => by
    have h0 := h1 ((nst c.S (i, l)).2, (nst c.S (i, l)).1) fun h' => h (src_nds hc ((swp_src _ _).1 h'))
    rw [hv, h0, mul_zero]
  refine ⟨v, hon, ?_, ?_⟩
  · refine sum_eq_zero fun p hp' => ?_
    obtain ⟨i, l⟩ := p
    have ht : ((cst c.S (i, l)).2, (cst c.S (i, l)).1) ∈ (swp c).tgt := (swp_tgt _ _).2 (mem_filter.1 hp').2
    have hz := h2 _ ht
    unfold Spins.Z linkOp at hz
    have e1 : ((cst c.S (i, l)).2, (cst c.S (i, l)).1 + 2) = ((nst c.S (i + 1, l)).2, (nst c.S (i + 1, l)).1) := by
      ext <;> simp only [cst, nst] <;> push_cast <;> ring
    have e2 : ((cst c.S (i, l)).2, (cst c.S (i, l)).1 - 2) = ((nst c.S (i, l + 1)).2, (nst c.S (i, l + 1)).1) := by
      ext <;> simp only [cst, nst] <;> push_cast <;> ring
    have e3 : ((cst c.S (i, l)).2 + 2, (cst c.S (i, l)).1) = ((nst c.S (i + 1, l + 1)).2, (nst c.S (i + 1, l + 1)).1) := by
      ext <;> simp only [cst, nst] <;> push_cast <;> ring
    have e4 : ((cst c.S (i, l)).2 - 2, (cst c.S (i, l)).1) = ((nst c.S (i, l)).2, (nst c.S (i, l)).1) := by
      ext <;> simp only [cst, nst]
    dsimp only at hz
    rw [e1, e2, e3, e4] at hz
    have f1 : (swp c).linkX ((nst c.S (i + 1, l + 1)).2, (nst c.S (i + 1, l + 1)).1) = xk c ((i : ℝ) + l + 1) := by
      unfold Spins.linkX xk el; congr 2; simp only [nst]; push_cast; ring
    have f2 : (swp c).linkX ((cst c.S (i, l)).2, (cst c.S (i, l)).1) = xk c ((i : ℝ) + l) := by
      unfold Spins.linkX xk el; congr 2; simp only [cst]; push_cast; ring
    have f3 : (swp c).linkY ((nst c.S (i + 1, l)).2, (nst c.S (i + 1, l)).1) = yl c (ll c.S i l + 1) := by
      unfold Spins.linkY yl ek ll; congr 2; simp only [nst]; push_cast; ring
    have f4 : (swp c).linkY ((cst c.S (i, l)).2, (cst c.S (i, l)).1) = yl c (ll c.S i l) := by
      unfold Spins.linkY yl ek ll; congr 2; simp only [cst]; push_cast; ring
    rw [f1, f2, f3, f4] at hz
    have hcz : czZ c v i l = 0 := by
      unfold czZ
      rw [hv, hv, hv, hv]
      have := congrArg (fun t => (-1 : ℝ) ^ (i + l) * t) hz
      simp only [mul_zero] at this
      rw [← this]; ring
    dsimp only; rw [hcz]; ring
  · intro i l hil hrow
    have hs := nds_src hil
    have hel : el ((nst c.S (i, l)).2, (nst c.S (i, l)).1) = (swp c).m := by
      unfold el Spins.m swp; unfold Spins.n at hrow
      simp only [nst]; push_cast; linarith
    have h0 := h3 ((nst c.S (i, l)).2, (nst c.S (i, l)).1) ((swp_src _ _).2 hs) hel
    rw [hv, h0]
    obtain ⟨g1, g2, -⟩ := (mem_nds hc).1 hil
    have k1 : (((nst c.S (i, l)).2 + 2) / 2).toNat = i + l := by simp only [nst]; omega
    have k2 : (((nst c.S (i, l)).2 + (nst c.S (i, l)).1 + 2 - c.S) / 4).toNat = i := by simp only [nst]; omega
    dsimp only at k1 k2 ⊢
    rw [k1, k2, ← mul_assoc, ← mul_pow]; norm_num

end SquareRootGrowth.Diam

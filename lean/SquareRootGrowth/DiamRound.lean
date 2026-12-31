/-
"Square-root growth for four outer spins of bounded diameter", Section 7: the squared input norm on a band, from the
size of the entries and, for arrays that vanish on a mesh, from the total variation of the mixed differences.
-/
import SquareRootGrowth.DiamVar

namespace SquareRootGrowth.Diam

open Finset UniformGap

lemma sq_abs_le {x y : ℝ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h 2

/-- The squared input norm on the rows `i ≤ I`. -/
noncomputable def bandM (c : Spins) (w : ℕ → ℕ → ℝ) (I : ℕ) : ℝ :=
  ∑ p ∈ (nds c).filter (fun p => p.1 ≤ I), w p.1 p.2 ^ 2 / Ds c.S p.1 p.2

lemma bandM_le {c : Spins} (hc : Fit c) (w : ℕ → ℕ → ℝ) (I : ℕ) :
    bandM c w I ≤ ∑ p ∈ range I ×ˢ range (LL c.S), w (p.1 + 1) (p.2 + 1) ^ 2 * (1 / Ds c.S (p.1 + 1) (p.2 + 1)) := by
  have h0 : ∀ i l, 0 ≤ w i l ^ 2 / Ds c.S i l := fun i l => div_nonneg (sq_nonneg _) (Ds_pos _ _ _).le
  rw [show ∑ p ∈ range I ×ˢ range (LL c.S), w (p.1 + 1) (p.2 + 1) ^ 2 * (1 / Ds c.S (p.1 + 1) (p.2 + 1)) =
      ∑ q ∈ (range I ×ˢ range (LL c.S)).image (fun p => (p.1 + 1, p.2 + 1)), w q.1 q.2 ^ 2 / Ds c.S q.1 q.2 by
    rw [sum_image fun p _ q _ h => by simp only [Prod.mk.injEq] at h; ext <;> omega]
    exact sum_congr rfl fun p _ => by rw [mul_one_div]]
  refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => h0 _ _
  obtain ⟨h1, h2⟩ := mem_filter.1 hp
  obtain ⟨i, l⟩ := p
  obtain ⟨g1, g2, g3, -⟩ := (mem_nds hc).1 h1
  refine mem_image.2 ⟨(i - 1, l - 1), mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩, ?_⟩
  · dsimp only at h2 ⊢; omega
  · unfold LL; dsimp only; omega
  · ext <;> dsimp only <;> omega

lemma sqrt_sum_le {c : Spins} (hS : 1 ≤ c.S) (A M : Finset ℕ) (hM : M ⊆ range (LL c.S)) :
    ∑ p ∈ A ×ˢ M, 1 / Ds c.S (p.1 + 1) (p.2 + 1) ≤ 16 / kap c * (√(A.card : ℝ) * √(M.card : ℝ)) := by
  rw [sum_product]
  refine (sum_le_sum fun i _ => sum_le_sum fun l hl => inv_Ds hS (mem_range.1 (hM hl))).trans ((sum_maj A M hM).trans ?_)
  have := inv_S hS
  calc 16 / (c.S : ℝ) * (√(A.card : ℝ) * √(M.card : ℝ)) = 16 * (1 / (c.S : ℝ)) * (√(A.card : ℝ) * √(M.card : ℝ)) := by ring
    _ ≤ 16 * (1 / kap c) * (√(A.card : ℝ) * √(M.card : ℝ)) := by gcongr
    _ = _ := by ring

lemma sqrt_card {κ R : ℝ} (hκ : 0 < κ) (hR : 0 ≤ R) {I : ℕ} (h : (I : ℝ) ≤ (R + 1) * κ) : √(I : ℝ) ≤ (R + 1) * √κ := by
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hκ.le]
  nlinarith [mul_nonneg hR hκ.le, mul_nonneg (mul_nonneg hR hR) hκ.le]

/-- The band from the size of the entries. -/
theorem bandM_of_band {c : Spins} (hc : Fit c) {R H : ℝ} (hR : 0 ≤ R) {I : ℕ} (hI : (I : ℝ) ≤ (R + 1) * kap c)
    {w : ℕ → ℕ → ℝ} (hH : BandB c w (R + 1) H) (hH0 : 0 ≤ H) : bandM c w I ≤ 16 * (R + 1) ^ 3 * H ^ 2 := by
  have hκ := kap_pos c
  refine (bandM_le hc w I).trans ?_
  have h1 : ∀ p ∈ range I ×ˢ range (LL c.S), w (p.1 + 1) (p.2 + 1) ^ 2 * (1 / Ds c.S (p.1 + 1) (p.2 + 1)) ≤
      (H * (R + 1)) ^ 2 * (1 / Ds c.S (p.1 + 1) (p.2 + 1)) := by
    intro p hp
    refine mul_le_mul_of_nonneg_right ?_ (one_div_pos.2 (Ds_pos _ _ _)).le
    have h2 : ((p.1 + 1 : ℕ) : ℝ) ≤ (R + 1) * kap c :=
      le_trans (by exact_mod_cast mem_range.1 (mem_product.1 hp).1) hI
    exact sq_abs_le ((hH _ _ h2).trans (mul_le_mul_of_nonneg_left (rr_le hκ hR h2) hH0))
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum]
  have h3 := sqrt_sum_le hc.pos (range I) (range (LL c.S)) subset_rfl
  rw [card_range, card_range] at h3
  have g1 := sqrt_card hκ hR hI
  have g2 : √(LL c.S : ℝ) ≤ √(kap c) := Real.sqrt_le_sqrt (LL_le c)
  calc _ ≤ (H * (R + 1)) ^ 2 * (16 / kap c * ((R + 1) * √(kap c) * √(kap c))) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (sq_nonneg _); gcongr
    _ = (H * (R + 1)) ^ 2 * 16 * (R + 1) * (√(kap c) * √(kap c) / kap c) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hκ.le, div_self hκ.ne']; ring

/-- The entry at a source, from the mixed differences that a rounding down to the mesh `s` changes. -/
lemma round_entry {w : ℕ → ℕ → ℝ} (h1 : ∀ l, w 0 l = 0) (h2 : ∀ i, w i 0 = 0) {I L s : ℕ} (hs : 0 < s)
    (hz : ∀ x y, s * x ≤ I → s * y ≤ L → w (s * x) (s * y) = 0) {i l : ℕ} (hi : i < I) (hl : l < L) :
    |w (i + 1) (l + 1)| ≤ ∑ p ∈ range I ×ˢ range L,
      if (p.1 ≤ i ∧ i < p.1 + s) ∨ (p.2 ≤ l ∧ l < p.2 + s) then |mix w p.1 p.2| else 0 := by
  set r₁ := s * ((i + 1) / s) with hr1
  set r₂ := s * ((l + 1) / s) with hr2
  have a1 : r₁ ≤ i + 1 := Nat.mul_div_le _ _
  have a2 : r₂ ≤ l + 1 := Nat.mul_div_le _ _
  have b1 : i + 1 < r₁ + s := by have := Nat.div_add_mod (i + 1) s; have := Nat.mod_lt (i + 1) hs; omega
  have b2 : l + 1 < r₂ + s := by have := Nat.div_add_mod (l + 1) s; have := Nat.mod_lt (l + 1) hs; omega
  have hw0 : w r₁ r₂ = 0 := hz _ _ (a1.trans hi) (a2.trans hl)
  have ext : ∀ x y, x ≤ I → y ≤ L → w x y = ∑ p ∈ range I ×ˢ range L, if p.1 < x ∧ p.2 < y then mix w p.1 p.2 else 0 := by
    intro x y hx hy
    rw [← sum_mix h1 h2 x y, ← sum_product (f := fun p => mix w p.1 p.2), ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext p; simp only [mem_product, mem_range, mem_filter]; omega
  have e : w (i + 1) (l + 1) = ∑ p ∈ range I ×ˢ range L,
      ((if p.1 < i + 1 ∧ p.2 < l + 1 then mix w p.1 p.2 else 0) - if p.1 < r₁ ∧ p.2 < r₂ then mix w p.1 p.2 else 0) := by
    rw [sum_sub_distrib, ← ext _ _ hi hl, ← ext _ _ (a1.trans hi) (a2.trans hl), hw0, sub_zero]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  by_cases c1 : p.1 < i + 1 ∧ p.2 < l + 1
  · by_cases c2 : p.1 < r₁ ∧ p.2 < r₂
    · rw [ite_eq_left c1, ite_eq_left c2, sub_self, abs_zero]; split_ifs <;> positivity
    · rw [ite_eq_left c1, ite_eq_right c2, sub_zero, ite_eq_left (by omega)]
  · rw [ite_eq_right c1, ite_eq_right (by omega), sub_zero, abs_zero]; split_ifs <;> positivity

/-- **Rounding.** An array that vanishes on the mesh of the step `s` has a small input norm on the band. -/
theorem bandM_of_mesh {c : Spins} (hc : Fit c) {R V : ℝ} (hR : 0 ≤ R) {I s : ℕ} (hI : (I : ℝ) ≤ (R + 1) * kap c)
    (hs : 0 < s) {w : ℕ → ℕ → ℝ} (hw : OnNds c w)
    (hz : ∀ x y, s * x ≤ I → s * y ≤ LL c.S → w (s * x) (s * y) = 0)
    (hV : ∑ j ∈ range I, ∑ m ∈ range (LL c.S), |mix w j m| ≤ V) :
    bandM c w I ≤ V ^ 2 * (32 * (R + 1) * (√(s : ℝ) / √(kap c))) := by
  have hκ := kap_pos c
  have h1 : ∀ l, w 0 l = 0 := fun l => hw 0 l (by rw [mem_nds hc]; omega)
  have h2 : ∀ i, w i 0 = 0 := fun i => hw i 0 (by rw [mem_nds hc]; omega)
  set X := range I ×ˢ range (LL c.S) with hX
  set χ : ℕ × ℕ → ℕ × ℕ → Prop := fun q p => (p.1 ≤ q.1 ∧ q.1 < p.1 + s) ∨ (p.2 ≤ q.2 ∧ q.2 < p.2 + s) with hχ
  classical
  rw [← sum_product (f := fun p => |mix w p.1 p.2|), ← hX] at hV
  have hV0 : 0 ≤ V := (sum_nonneg fun _ _ => abs_nonneg _).trans hV
  have h3 : ∀ q ∈ X, w (q.1 + 1) (q.2 + 1) ^ 2 ≤ V * ∑ p ∈ X, |mix w p.1 p.2| * if χ q p then 1 else 0 := by
    intro q hq
    have hq' := mem_product.1 hq
    have h4 := round_entry h1 h2 hs hz (mem_range.1 hq'.1) (mem_range.1 hq'.2)
    have h5 := sum_mul_sq_le_sq_mul_sq X (fun p => √|mix w p.1 p.2|)
      (fun p => √|mix w p.1 p.2| * if χ q p then 1 else 0)
    have e1 : ∑ p ∈ X, √|mix w p.1 p.2| * (√|mix w p.1 p.2| * if χ q p then 1 else 0) =
        ∑ p ∈ X, if (p.1 ≤ q.1 ∧ q.1 < p.1 + s) ∨ (p.2 ≤ q.2 ∧ q.2 < p.2 + s) then |mix w p.1 p.2| else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), mul_ite, mul_one, mul_zero]
    have e2 : ∑ p ∈ X, √|mix w p.1 p.2| ^ 2 = ∑ p ∈ X, |mix w p.1 p.2| :=
      sum_congr rfl fun p _ => Real.sq_sqrt (abs_nonneg _)
    have e3 : ∑ p ∈ X, (√|mix w p.1 p.2| * if χ q p then 1 else 0) ^ 2 =
        ∑ p ∈ X, |mix w p.1 p.2| * if χ q p then 1 else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; split_ifs <;> simp
    rw [e1, e2, e3] at h5
    refine (sq_abs_le h4).trans (h5.trans (mul_le_mul_of_nonneg_right hV ?_))
    exact sum_nonneg fun p _ => mul_nonneg (abs_nonneg _) (by split_ifs <;> norm_num)
  have hg0 : ∀ q : ℕ × ℕ, 0 ≤ 1 / Ds c.S (q.1 + 1) (q.2 + 1) := fun q => (one_div_pos.2 (Ds_pos _ _ _)).le
  have hstrip : ∀ p ∈ X, ∑ q ∈ X, (if χ q p then 1 else 0) * (1 / Ds c.S (q.1 + 1) (q.2 + 1)) ≤
      32 * (R + 1) * (√(s : ℝ) / √(kap c)) := by
    intro p _
    set A := (range I).filter fun x => p.1 ≤ x ∧ x < p.1 + s with hA
    set M := (range (LL c.S)).filter fun x => p.2 ≤ x ∧ x < p.2 + s with hM
    have cA : A.card ≤ s := by
      have : A ⊆ Ico p.1 (p.1 + s) := fun x hx => mem_Ico.2 (mem_filter.1 hx).2
      simpa using card_le_card this
    have cM : M.card ≤ s := by
      have : M ⊆ Ico p.2 (p.2 + s) := fun x hx => mem_Ico.2 (mem_filter.1 hx).2
      simpa using card_le_card this
    have hsub : ∑ q ∈ X, (if χ q p then 1 else 0) * (1 / Ds c.S (q.1 + 1) (q.2 + 1)) ≤
        ∑ q ∈ A ×ˢ range (LL c.S), 1 / Ds c.S (q.1 + 1) (q.2 + 1) +
          ∑ q ∈ range I ×ˢ M, 1 / Ds c.S (q.1 + 1) (q.2 + 1) := by
      have eA : ∑ q ∈ A ×ˢ range (LL c.S), 1 / Ds c.S (q.1 + 1) (q.2 + 1) =
          ∑ q ∈ X, if p.1 ≤ q.1 ∧ q.1 < p.1 + s then 1 / Ds c.S (q.1 + 1) (q.2 + 1) else 0 := by
        rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
        ext q; simp only [hA, hX, mem_product, mem_filter]; tauto
      have eM : ∑ q ∈ range I ×ˢ M, 1 / Ds c.S (q.1 + 1) (q.2 + 1) =
          ∑ q ∈ X, if p.2 ≤ q.2 ∧ q.2 < p.2 + s then 1 / Ds c.S (q.1 + 1) (q.2 + 1) else 0 := by
        rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
        ext q; simp only [hM, hX, mem_product, mem_filter]; tauto
      rw [eA, eM, ← sum_add_distrib]
      refine sum_le_sum fun q _ => ?_
      have := hg0 q
      simp only [hχ]
      by_cases u1 : p.1 ≤ q.1 ∧ q.1 < p.1 + s <;> by_cases u2 : p.2 ≤ q.2 ∧ q.2 < p.2 + s <;> simp [u1, u2] <;>
        simpa using this
    have f1 := sqrt_sum_le hc.pos A (range (LL c.S)) subset_rfl
    have f2 := sqrt_sum_le hc.pos (range I) M (filter_subset _ _)
    rw [card_range] at f1 f2
    have g1 := sqrt_card hκ hR hI
    have g2 : √(LL c.S : ℝ) ≤ (R + 1) * √(kap c) :=
      (Real.sqrt_le_sqrt (LL_le c)).trans (by nlinarith [Real.sqrt_nonneg (kap c)])
    have g3 : √(A.card : ℝ) ≤ √(s : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast cA)
    have g4 : √(M.card : ℝ) ≤ √(s : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast cM)
    have hk : √(kap c) * √(kap c) = kap c := Real.mul_self_sqrt hκ.le
    have hk0 : 0 < √(kap c) := Real.sqrt_pos.2 hκ
    calc _ ≤ 16 / kap c * (√(s : ℝ) * ((R + 1) * √(kap c))) + 16 / kap c * ((R + 1) * √(kap c) * √(s : ℝ)) := by
          refine hsub.trans (add_le_add (f1.trans ?_) (f2.trans ?_)) <;> gcongr
      _ = 32 * (R + 1) * √(s : ℝ) * (√(kap c) / kap c) := by ring
      _ = _ := by
          have : √(kap c) / kap c = 1 / √(kap c) := by rw [div_eq_div_iff hκ.ne' hk0.ne']; linarith
          rw [this]; ring
  calc bandM c w I ≤ ∑ q ∈ X, w (q.1 + 1) (q.2 + 1) ^ 2 * (1 / Ds c.S (q.1 + 1) (q.2 + 1)) := bandM_le hc w I
    _ ≤ ∑ q ∈ X, (V * ∑ p ∈ X, |mix w p.1 p.2| * if χ q p then 1 else 0) * (1 / Ds c.S (q.1 + 1) (q.2 + 1)) :=
        sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (h3 q hq) (hg0 q)
    _ = V * ∑ p ∈ X, |mix w p.1 p.2| * ∑ q ∈ X, (if χ q p then 1 else 0) * (1 / Ds c.S (q.1 + 1) (q.2 + 1)) := by
        simp_rw [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
    _ ≤ V * ∑ p ∈ X, |mix w p.1 p.2| * (32 * (R + 1) * (√(s : ℝ) / √(kap c))) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) hV0
        exact mul_le_mul_of_nonneg_left (hstrip p hp) (abs_nonneg _)
    _ = V * (∑ p ∈ X, |mix w p.1 p.2|) * (32 * (R + 1) * (√(s : ℝ) / √(kap c))) := by rw [← sum_mul, ← mul_assoc]
    _ ≤ V * V * (32 * (R + 1) * (√(s : ℝ) / √(kap c))) := by gcongr
    _ = _ := by ring

end SquareRootGrowth.Diam

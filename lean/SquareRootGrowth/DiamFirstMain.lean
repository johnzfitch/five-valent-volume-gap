/-
"Square-root growth for four outer spins of bounded diameter", Sections 2 and 4: smallness at the first corner,
equation (small), in the quantitative form `FirstCorner` of `DiamFaces.lean`.

On the first rows the array solves the model equation up to a perturbation of the size `K⁻²`. The right inverse of the
model (`cost`) takes care of the force and of the perturbation. What is left is a homogeneous solution of the model on
these rows, and it is bounded by its `q` moments (`detect`). The perturbation costs `δ²` times the array itself.
-/
import SquareRootGrowth.DiamFirstDetect
import SquareRootGrowth.DiamFirstSolve
import SquareRootGrowth.DiamFirstLinks

namespace SquareRootGrowth.Diam

open Finset UniformGap First

lemma First.mT_congr {T : ℝ} {R : ℕ} {w w' : ℕ → ℕ → ℝ} (h : ∀ i l, i + l ≤ R + 1 → w i l = w' i l) (j : ℕ) :
    mT T R w j = mT T R w' j := by
  unfold mT
  congr 1
  refine sum_congr rfl fun n hn => sum_congr rfl fun i hi => ?_
  rw [h i (n - i) (by have := mem_range.1 hn; have := mem_range.1 hi; omega)]

/-- **(I) The first corner** (Sections 2 and 4, estimates (cost), (detect), (hom)). -/
theorem firstCorner (q D : ℕ) (Γ : ℝ) : FirstCorner q D Γ := by
  obtain ⟨A, hA, hcost⟩ := cost q
  obtain ⟨B, T₀, hB, hdet⟩ := detect q
  set Q := K2 D Γ with hQ
  by_cases hΓ : 0 < Γ
  swap
  · exact ⟨1, one_pos, fun δ _ _ => ⟨0, 0, le_rfl, fun c w E h _ _ _ _ _ => absurd (b_large h).1 hΓ⟩⟩
  have hQ0 : 0 < Q := by rw [hQ]; unfold K2; positivity
  set α := 9 * B + 1 with hα
  have hα0 : 0 < α := by positivity
  set δ₀ := min (1 / 8) (1 / (2 * (α * A * Q))) with hδ₀
  refine ⟨δ₀, by positivity, fun δ hδ hδ' => ?_⟩
  have hδ1 : δ ≤ 1 / 8 := hδ'.trans (min_le_left _ _)
  have hδ2 : α * A * Q * δ ^ 2 ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (α * A * Q)) := hδ'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ α * A * Q * δ := by positivity
    nlinarith
  refine ⟨2 * (B + α * A), max (K1 D Γ) (max T₀ 1 / δ), by positivity, fun c w E hin hq hK hw hE hM => ?_⟩
  have hK' : K1 D Γ ≤ kap c := (le_max_left _ _).trans hK
  have hTT : max T₀ 1 ≤ δ * kap c := by
    have := (le_max_right _ _).trans hK
    rw [div_le_iff₀ hδ] at this; linarith
  obtain ⟨k0, k1, k2, k3⟩ := b_ge hin hK'
  have hκ := kap_pos c
  have hb0 : 0 < c.b := by linarith
  have hn := n_eq hq
  set T := δ * kap c with hTd
  have hT₀ : T₀ ≤ T := (le_max_left _ _).trans hTT
  have hT1 : 1 ≤ T := (le_max_right _ _).trans hTT
  have hT0 : 0 < T := by linarith
  have hTκ : T ≤ kap c / 8 := by rw [hTd]; nlinarith
  set R := ⌊T⌋₊ with hR
  have hRT : (R : ℝ) ≤ T := Nat.floor_le hT0.le
  have hR1 : 1 ≤ R := Nat.le_floor (by simpa using hT1)
  have hE0 : 0 ≤ E := le_trans (by unfold et; positivity) hE
  have hw0 := w_zero hin.fit hq hw
  have hSκ : (c.S : ℝ) = 2 * kap c - 1 := by unfold kap; ring
  -- the weight
  set z : ℕ → ℕ → ℝ := fun i l => (((i + l - 1 : ℕ) : ℝ) / T) ^ (3 / 8 : ℝ) with hz
  have hz0 : ∀ i l, 2 ≤ i + l → 0 < z i l := fun i l h => by
    have : (0 : ℝ) < ((i + l - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < i + l - 1)
    simp only [hz]; positivity
  have hz1 : ∀ i l, i + l ≤ R + 1 → z i l ≤ 1 := fun i l h => by
    refine Real.rpow_le_one (by positivity) ?_ (by norm_num)
    rw [div_le_one hT0]; exact le_trans (by exact_mod_cast (by omega : i + l - 1 ≤ R)) hRT
  -- the maximum
  set P := (range (R + 2) ×ˢ range (R + 2)).filter fun p => 2 ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ R + 1 with hP
  have hPm : ∀ i l, 2 ≤ i + l → i + l ≤ R + 1 → (i, l) ∈ P := fun i l h1 h2 => by
    rw [hP, mem_filter, mem_product, mem_range, mem_range]; dsimp only; omega
  obtain ⟨⟨i₀, l₀⟩, hp₀, hmax⟩ := P.exists_max_image (fun p => |w p.1 p.2| / z p.1 p.2) ⟨(1, 1), hPm 1 1 le_rfl (by omega)⟩
  have hp₀' := (mem_filter.1 hp₀).2
  dsimp only at hp₀' hmax
  set W := |w i₀ l₀| / z i₀ l₀ with hW
  have hW0 : 0 ≤ W := div_nonneg (abs_nonneg _) (hz0 _ _ hp₀'.1).le
  have hWz : ∀ i l, 2 ≤ i + l → i + l ≤ R + 1 → |w i l| ≤ W * z i l := fun i l h1 h2 => by
    have := hmax (i, l) (hPm i l h1 h2)
    rwa [div_le_iff₀ (hz0 i l h1)] at this
  have hW1 : ∀ i l, i + l ≤ R + 1 → |w i l| ≤ W := fun i l h2 => by
    by_cases h1 : 2 ≤ i + l
    · exact (hWz i l h1 h2).trans (mul_le_of_le_one_right hW0 (hz1 i l h2))
    · rw [hw0 i l (by omega), abs_zero]; exact hW0
  -- the particular solution
  have hrow : ∀ x ∈ Om q R, (x.1 : ℝ) + x.2 + 1 ≤ kap c / 4 := fun x hx => by
    have : (x.1 : ℝ) + x.2 + 1 ≤ R := by exact_mod_cast (mem_Om.1 hx).2
    linarith
  have hEn : ∑ x ∈ Om q R, Do c.S x.1 x.2 * (czZ c w x.1 x.2 / c.b) ^ 2 ≤ E ^ 2 := by
    have h1 : ∑ x ∈ Om q R, Do c.S x.1 x.2 * czZ c w x.1 x.2 ^ 2 ≤ forceD c w :=
      sum_le_sum_of_subset_of_nonneg (fun x hx => cls_first hin hq hK' (mem_Om.1 hx).1 (hrow x hx))
        fun x _ _ => mul_nonneg (Do_pos _ _ _).le (sq_nonneg _)
    have h2 : 0 ≤ forceD c w := sum_nonneg fun x _ => mul_nonneg (Do_pos _ _ _).le (sq_nonneg _)
    have h3 : et c w ^ 2 = forceD c w / c.b ^ 2 := by unfold et; rw [div_pow, Real.sq_sqrt h2]
    have h4 : et c w ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by unfold et; positivity) hE 2
    rw [h3] at h4
    refine le_trans ?_ h4
    rw [le_div_iff₀ (by positivity), sum_mul]
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) h1
    field_simp
  obtain ⟨u, hu0, huM, hub⟩ := hcost T (Q / kap c ^ 2 * W) E c.S (Md q w) (fun i l => czZ c w i l / c.b) hT1
    (by rw [hSκ]; linarith) (by positivity) hE0
    (fun x hx => pert hin hn hK' (mem_Om.1 hx).1 (hrow x hx) fun i' l' h => hW1 i' l' (by have := (mem_Om.1 hx).2; omega)) hEn
  set U := A * (E + Q / kap c ^ 2 * W * T ^ 2) with hU
  have hU0 : 0 ≤ U := by positivity
  have hUe : U = A * E + A * Q * δ ^ 2 * W := by rw [hU, hTd]; field_simp
  have hub' : ∀ i l, 2 ≤ i + l → |u i l| ≤ U * z i l := hub
  have huU : ∀ i l, i + l ≤ R + 1 → |u i l| ≤ U := fun i l h2 => by
    by_cases h1 : 2 ≤ i + l
    · exact (hub' i l h1).trans (mul_le_of_le_one_right hU0 (hz1 i l h2))
    · rw [hu0 i l (by omega), abs_zero]; exact hU0
  -- the homogeneous part
  obtain ⟨b, hb⟩ := hom_expand (m := q) (R := R) (H := fun i l => w i l - u i l)
    (fun i l h => by rw [hw0 i l h, hu0 i l h, sub_zero])
    (fun i l h1 h2 => by rw [Md_sub, huM i l h1 (by omega), sub_self])
  have hmom : ∀ j < q, |mT T R (Arr q (comb q b)) j| ≤ E + 9 * U := fun j hj => by
    rw [← mT_congr hb, mT_sub, ← mom_eq hT0 hw j]
    refine (abs_sub _ _).trans (add_le_add (hM j hj) ?_)
    exact mT_le hT1 hRT hU0 (fun i l h => hu0 i l (by tauto)) huU j
  have hH := hdet T (E + 9 * U) b hT₀ (by positivity) hmom
  have hfin : ∀ i l, 2 ≤ i + l → i + l ≤ R + 1 → |w i l| ≤ (B * (E + 9 * U) + U) * z i l := fun i l h1 h2 => by
    have h3 : |w i l - u i l| ≤ B * (E + 9 * U) * z i l := by rw [hb i l h2]; exact hH i l h1 h2
    have h4 := hub' i l h1
    have h5 := abs_add_le (w i l - u i l) (u i l)
    rw [sub_add_cancel] at h5
    linarith
  -- the absorption
  have hWW : W ≤ 2 * (B + α * A) * E := by
    have h1 : W ≤ B * (E + 9 * U) + U := by
      rw [hW, div_le_iff₀ (hz0 _ _ hp₀'.1)]; exact hfin _ _ hp₀'.1 hp₀'.2
    have h2 : B * (E + 9 * U) + U = B * E + α * A * E + α * A * Q * δ ^ 2 * W := by rw [hUe, hα]; ring
    have h3 := mul_le_mul_of_nonneg_right hδ2 hW0
    linarith
  intro i l hil hk
  obtain ⟨g1, g2, -⟩ := (mem_nds hin.fit).1 hil
  have e1 : ((i + l - 1 : ℕ) : ℝ) = (i : ℝ) + l - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h2 : i + l - 1 ≤ R := Nat.le_floor (by rw [e1]; exact hk)
  have h3 := hWz i l (by omega) (by omega)
  have h4 := mul_le_mul_of_nonneg_right hWW (hz0 i l (by omega)).le
  simp only [hz, e1] at h3 h4
  exact h3.trans h4

end SquareRootGrowth.Diam

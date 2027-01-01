/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: the numbers. The function `gg` of one end, its projected amplitudes, and the four series (`sum_C`, `sum_V`, `sum_mean`,
`sum_square`).
-/
import PairingMeasurements.ProfLim
import PairingMeasurements.Const
import PairingMeasurements.ConstNum
import ConservedQuantity.MeanCorr

namespace PairingMeasurements.Prof

open ConservedQuantity ConservedQuantity.MeanC Filter Topology Finset

/-- `b_l = log (l + 1) - ½ (ψ(l) + ψ(l + 2))`, with `l = k + 1`. -/
noncomputable def meanTerm (k : ℕ) : ℝ := Real.log (k + 2) - 1 / 2 * (psi (k + 1) + psi (k + 3))

/-- The constants `C` and `V` of Theorem 1.3. -/
noncomputable def constC : ℝ := ∑' k : ℕ, (2 * k + 3 : ℝ) / ((k + 1) * (k + 2)) * meanTerm k

@[inherit_doc constC]
noncomputable def constV : ℝ := ∑' k : ℕ, (2 * k + 3 : ℝ) / ((k + 1) * (k + 2)) * meanTerm k ^ 2

/-- The operator `D` minus half the digamma sum, for one end, as a function on the grid. -/
noncomputable def gg (s : ℤ × ℤ) : ℝ := Real.log (1 + (s.1 : ℝ) / 2) - 1 / 2 * (psi (1 + (s.1 : ℝ) / 2) + psi (1 + (s.2 : ℝ) / 2))

lemma gg_pt (l k : ℤ) : gg (pt l k) = Real.log (1 + l) - 1 / 2 * (psi (1 + l) + psi (1 + k)) := by
  unfold gg pt
  push_cast
  rw [show (2 * l : ℝ) / 2 = l by ring, show (2 * k : ℝ) / 2 = k by ring]

lemma psi_add {x : ℝ} (hx : 0 < x) : psi (x + 1) = psi x + 1 / x := ConstNum.psi_succ hx

lemma psi_one : psi 1 = -Real.eulerMascheroniConstant := by
  rw [ConstNum.gamma_eq, ConstNum.lg, Real.log_one]; unfold psi; ring

lemma gg_up (l : ℕ) : gg (pt l (l + 1)) = gap l - 1 / 2 * (1 / (l + 1)) := by
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  have h := psi_add (x := 1 + (l : ℝ)) (by linarith)
  rw [gg_pt]
  push_cast
  rw [← add_assoc, h]
  unfold gap
  rw [add_comm (l : ℝ) 1]; ring

lemma gg_dn (n : ℕ) : gg (pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)) = gap (n + 1 : ℕ) + 1 / 2 * (1 / (n + 1)) := by
  have hl : (0 : ℝ) ≤ n := n.cast_nonneg
  have h := psi_add (x := 1 + (n : ℝ)) (by linarith)
  rw [gg_pt]
  push_cast
  rw [add_sub_cancel_right]
  unfold gap
  rw [← add_assoc, h, add_comm (n : ℝ) 1]; ring

lemma gg_mid (l : ℕ) : gg (pt l l) = gap l := by
  rw [gg_pt]; unfold gap; push_cast; ring

/-- `gg` is `O(1 / (1 + l))`. -/
lemma gg_bound {b : ℕ} {s : ℤ × ℤ} (hs : s ∈ ThreePairings.Wave.Gs (ThreePairings.spins 2 0 b)) : |gg s| ≤ 2 / (1 + (s.1 : ℝ) / 2) := by
  obtain ⟨l, k, rfl⟩ : ∃ l k, s = pt l k := by
    have h2 := VolumeGap.mem_gridSite.1 hs
    have e0 : ThreePairings.spins 2 0 b 0 = 2 := rfl
    have e3 : ThreePairings.spins 2 0 b 1 = b := rfl
    have e4 : ThreePairings.spins 2 0 b 2 = b := rfl
    have e5 : ThreePairings.spins 2 0 b 3 = b := rfl
    have e6 : ThreePairings.spins 2 0 b 4 = b := rfl
    rw [e0, e3, e4, e5, e6] at h2
    exact ⟨s.1 / 2, s.2 / 2, Prod.ext (by unfold pt; dsimp only; omega) (by unfold pt; dsimp only; omega)⟩
  obtain ⟨⟨h3, h4⟩, -⟩ := grid_iff.1 hs
  rw [abs_le] at h3
  have e : ((pt l k).1 : ℝ) / 2 = l := by unfold pt; push_cast; ring
  rw [e]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = n := ⟨l.toNat, by omega⟩
  rw [Int.cast_natCast]
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨g0, g1⟩ := gap_bound hn
  have hp : 0 < 1 / (1 + (n : ℝ)) := by positivity
  have h2 : 2 / (1 + (n : ℝ)) = 2 * (1 / (1 + n)) := by ring
  rw [h2]
  have hk : k = n + 1 ∨ k = n ∨ k = n - 1 := by omega
  rcases hk with rfl | rfl | rfl
  · rw [gg_up, abs_le, add_comm (n : ℝ) 1]; constructor <;> linarith
  · rw [gg_mid, abs_le]; constructor <;> linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [gg_dn]
    have h5 : 1 / ((m : ℝ) + 1) ≤ 2 * (1 / (1 + ((m + 1 : ℕ) : ℝ))) := by
      push_cast; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith [m.cast_nonneg (α := ℝ)]
    have h6 : 0 < 1 / ((m : ℝ) + 1) := by positivity
    rw [abs_le]; constructor <;> linarith

/-- The weight of a row. -/
noncomputable def ww (n : ℕ) : ℝ := (2 * n + 3 : ℝ) / ((n + 1) * (n + 2))

lemma meanTerm_eq (n : ℕ) : meanTerm n = gap (n + 1 : ℕ) + 1 / 2 * (1 / (n + 1) - 1 / (n + 2)) := by
  have hl : (0 : ℝ) ≤ n := n.cast_nonneg
  have h1 := psi_add (x := (n : ℝ) + 1) (by linarith)
  have h2 := psi_add (x := (n : ℝ) + 2) (by linarith)
  unfold meanTerm gap
  push_cast
  rw [show (n : ℝ) + 1 + 1 = n + 2 by ring] at h1
  rw [show (n : ℝ) + 2 + 1 = n + 3 by ring] at h2
  rw [show 1 + ((n : ℝ) + 1) = n + 2 by ring, h2, h1]; ring

lemma lo_sq (n : ℕ) : lo (n + 1) ^ 2 = 1 / (n + 1) := by
  unfold lo; rw [ite_eq_right n.succ_ne_zero, div_pow, one_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl

lemma hi_sq (l : ℕ) : hi l ^ 2 = 1 / (l + 1) := by
  unfold hi; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]

lemma bd_lo (n : ℕ) : bd (n + 1) * lo (n + 1) = √(ww n) * ((n + 2) / (2 * n + 3)) := by
  unfold bd lo ww
  rw [ite_eq_right n.succ_ne_zero, one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  rw [show ((n : ℝ) + 2) / (2 * n + 3) = √(((n + 2) / (2 * n + 3)) ^ 2) from (Real.sqrt_sq (by positivity)).symm, ← Real.sqrt_mul (by positivity)]
  congr 1; push_cast; field_simp; ring

lemma bu_hi (n : ℕ) : bu (n + 1) * hi (n + 1) = √(ww n) * ((n + 1) / (2 * n + 3)) := by
  unfold bu hi ww
  rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  rw [show ((n : ℝ) + 1) / (2 * n + 3) = √(((n + 1) / (2 * n + 3)) ^ 2) from (Real.sqrt_sq (by positivity)).symm, ← Real.sqrt_mul (by positivity)]
  congr 1; push_cast; field_simp; ring

lemma amp_zero (κ : ℤ × ℤ → ℝ) : amp κ 0 = 0 := by unfold amp lo bu; simp

lemma amp_succ (κ : ℤ × ℤ → ℝ) (n : ℕ) : amp κ (n + 1) = √(ww n) * ((n + 2) / (2 * n + 3) * κ (pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)) + (n + 1) / (2 * n + 3) * κ (pt (n + 1 : ℕ) ((n + 1 : ℕ) + 1))) := by
  unfold amp
  linear_combination κ (pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)) * bd_lo n + κ (pt (n + 1 : ℕ) ((n + 1 : ℕ) + 1)) * bu_hi n

lemma amp_one (n : ℕ) : amp (fun _ => 1) (n + 1) = √(ww n) := by
  rw [amp_succ]; field_simp; ring

lemma amp_gg (n : ℕ) : amp gg (n + 1) = √(ww n) * meanTerm n := by
  rw [amp_succ, gg_dn, gg_up, meanTerm_eq]
  push_cast
  congr 1
  field_simp; ring

lemma ww_nonneg (n : ℕ) : 0 ≤ ww n := by unfold ww; positivity

lemma ww_le (n : ℕ) : ww n ≤ 2 / (n + 1) := by
  unfold ww; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [n.cast_nonneg (α := ℝ)]

lemma meanTerm_bound (n : ℕ) : 0 ≤ meanTerm n ∧ meanTerm n ≤ 2 / (n + 1) ∧ meanTerm n ≤ 1 := by
  obtain ⟨g0, g1⟩ := gap_bound (n + 1 : ℕ).cast_nonneg
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [meanTerm_eq]
  push_cast at g1 ⊢
  have e1 : 1 / (1 + ((n : ℝ) + 1)) = 1 / (n + 2) := by congr 1; ring
  rw [e1] at g1
  have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / (n + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have h3 : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have h4 : 2 / ((n : ℝ) + 1) = 2 * (1 / (n + 1)) := by ring
  rw [h4]
  push_cast at g0
  refine ⟨by linarith, by linarith, by linarith⟩

lemma summable_C : Summable fun n : ℕ => ww n * meanTerm n := by
  have h : Summable fun n : ℕ => 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (ww_nonneg n) (meanTerm_bound n).1) (fun n => ?_) h
  refine (mul_le_mul (ww_le n) (meanTerm_bound n).2.1 (meanTerm_bound n).1 (by positivity)).trans (le_of_eq ?_)
  push_cast; field_simp; ring

lemma summable_V : Summable fun n : ℕ => ww n * meanTerm n ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (ww_nonneg n) (sq_nonneg _)) (fun n => mul_le_mul_of_nonneg_left ?_ (ww_nonneg n)) summable_C
  obtain ⟨h1, -, h2⟩ := meanTerm_bound n
  nlinarith

/-- A sum over the rows without the lowest one. -/
lemma sum_shift {f : ℕ → ℝ} {g : ℕ → ℝ} {c : ℝ} (h : ∀ n, f (n + 1) = g n) (hg : HasSum g c) : Tendsto (fun T => ∑ l ∈ range T, f l) atTop (𝓝 (f 0 + c)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  refine (hg.tendsto_sum_nat.const_add (f 0)).congr fun T => ?_
  rw [sum_range_succ', add_comm]; simp only [h]

theorem sum_C : Tendsto (fun T => ∑ l ∈ range T, amp (fun _ => 1) l * amp gg l) atTop (𝓝 constC) := by
  have h := sum_shift (f := fun l => amp (fun _ => 1) l * amp gg l) (g := fun n => ww n * meanTerm n) (c := constC) (fun n => by
    rw [amp_one, amp_gg, ← mul_assoc, Real.mul_self_sqrt (ww_nonneg n)]) summable_C.hasSum
  rwa [amp_zero, zero_mul, zero_add] at h

theorem sum_V : Tendsto (fun T => ∑ l ∈ range T, amp gg l ^ 2) atTop (𝓝 constV) := by
  have h := sum_shift (f := fun l => amp gg l ^ 2) (g := fun n => ww n * meanTerm n ^ 2) (c := constV) (fun n => by
    rw [amp_gg, mul_pow, Real.sq_sqrt (ww_nonneg n)]) summable_V.hasSum
  rwa [amp_zero, zero_pow two_ne_zero, zero_add] at h

lemma gg_zero : gg (pt (0 : ℕ) ((0 : ℕ) + 1)) = Real.eulerMascheroniConstant - 1 / 2 := by
  have h := gg_up 0
  rw [h]
  unfold gap
  push_cast
  rw [add_zero, Real.log_one, psi_one]; ring

theorem sum_mean : Tendsto (fun T => ∑ l ∈ range T, (gg (pt l (l - 1)) * lo l ^ 2 + gg (pt l (l + 1)) * hi l ^ 2)) atTop (𝓝 (constC + Real.eulerMascheroniConstant - 1 / 2)) := by
  have h := sum_shift (f := fun l => gg (pt l (l - 1)) * lo l ^ 2 + gg (pt l (l + 1)) * hi l ^ 2) (g := fun n => ww n * meanTerm n) (c := constC) (fun n => by
    rw [lo_sq, hi_sq, gg_dn, gg_up, meanTerm_eq]; unfold ww; push_cast; field_simp; ring) summable_C.hasSum
  rw [gg_zero, hi_sq] at h
  have e : gg (pt (0 : ℕ) ((0 : ℕ) - 1)) * lo 0 ^ 2 + (Real.eulerMascheroniConstant - 1 / 2) * (1 / (((0 : ℕ) : ℝ) + 1)) + constC = constC + Real.eulerMascheroniConstant - 1 / 2 := by
    unfold lo; simp; ring
  rwa [e] at h

lemma hasSum_tel : HasSum (fun n : ℕ => 1 / 4 * (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2)) (1 / 4) := by
  have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    rw [zero_pow two_ne_zero] at this
    exact this.congr fun n => by rw [div_pow, one_pow]
  have h2 : ∀ n : ℕ, 0 ≤ 1 / 4 * (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2) := fun n => by
    have : 1 / ((n : ℝ) + 2) ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 := one_div_le_one_div_of_le (by positivity) (by gcongr; norm_num)
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg h2]
  have h3 : ∀ T : ℕ, ∑ n ∈ range T, 1 / 4 * (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2) = 1 / 4 * (1 - 1 / ((T : ℝ) + 1) ^ 2) := fun T => by
    induction T with
    | zero => simp
    | succ T ih => rw [sum_range_succ, ih]; push_cast; rw [show (T : ℝ) + 1 + 1 = T + 2 by ring]; ring
  simp_rw [h3]
  have h4 := (h1.const_sub 1).const_mul (1 / 4 : ℝ)
  rwa [sub_zero, mul_one] at h4

theorem sum_square : Tendsto (fun T => ∑ l ∈ range T, ((gg (pt l (l - 1)) * lo l) ^ 2 + (gg (pt l (l + 1)) * hi l) ^ 2)) atTop
    (𝓝 (constV + 1 / 2 - Real.eulerMascheroniConstant + Real.eulerMascheroniConstant ^ 2)) := by
  have h := sum_shift (f := fun l => (gg (pt l (l - 1)) * lo l) ^ 2 + (gg (pt l (l + 1)) * hi l) ^ 2) (g := fun n => ww n * meanTerm n ^ 2 + 1 / 4 * (1 / ((n : ℝ) + 1) ^ 2 - 1 / ((n : ℝ) + 2) ^ 2))
    (c := constV + 1 / 4) (fun n => by
      rw [mul_pow, mul_pow, lo_sq, hi_sq, gg_dn, gg_up, meanTerm_eq]; unfold ww; push_cast; field_simp; ring) (summable_V.hasSum.add hasSum_tel)
  rw [gg_zero, mul_pow _ (hi 0), hi_sq] at h
  have e : (gg (pt (0 : ℕ) ((0 : ℕ) - 1)) * lo 0) ^ 2 + (Real.eulerMascheroniConstant - 1 / 2) ^ 2 * (1 / (((0 : ℕ) : ℝ) + 1)) + (constV + 1 / 4) =
      constV + 1 / 2 - Real.eulerMascheroniConstant + Real.eulerMascheroniConstant ^ 2 := by
    unfold lo; simp; ring
  rwa [e] at h

end PairingMeasurements.Prof

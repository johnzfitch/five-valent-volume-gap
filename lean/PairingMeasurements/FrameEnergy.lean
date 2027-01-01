/-
The lower bound of the energy by the sum of the squares of the differences.
-/
import PairingMeasurements.FrameJump

namespace PairingMeasurements.Frame

open Finset Radial SectorRow Box Wave PairingMeasurements.Positive

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ : ℝ}

lemma form' (h : D.Sys (wgt D) P) {s : ℝ} (h1 : s < D.al + 1) (h2 : D.be < s) (v : ℕ → ℂ) :
    ∑ i ∈ range D.n, Psi s (D.ell i) * ‖v i‖ ^ 2 + ∑ κ ∈ range D.n, Psi (D.sig - s) (D.kay κ) * ‖tv D P v κ‖ ^ 2 - D.tau s * nsq D v =
      1 / 2 * ∑ i ∈ range D.n, ∑ j ∈ range D.n, -mat D (wgt D) P s i j * (om0 D s i * om0 D s j) * ‖v i / om0 D s i - v j / om0 D s j‖ ^ 2 := by
  have h3 := form_eq h h1 h2 fun i => v i / (om0 D s i : ℂ)
  have e : ∀ i ∈ range D.n, ((√(wgt D i) * D.z i s : ℝ) : ℂ) * (v i / (om0 D s i : ℂ)) = v i := fun i hi => mul_div_cancel₀ _ (by exact_mod_cast (om0_pos h.weight h1 h2 (mem_range.1 hi)).ne')
  have e2 : ∀ κ, trans D (wgt D) P (fun i => ((√(wgt D i) * D.z i s : ℝ) : ℂ) * (v i / (om0 D s i : ℂ))) κ = tv D P v κ := fun κ => sum_congr rfl fun i hi => by dsimp only; rw [e i hi]; rfl
  dsimp only at h3
  simp only [e2] at h3
  have e3 : ∀ g : ℕ → ℝ, ∑ i ∈ range D.n, g i * ‖((√(wgt D i) * D.z i s : ℝ) : ℂ) * (v i / (om0 D s i : ℂ))‖ ^ 2 = ∑ i ∈ range D.n, g i * ‖v i‖ ^ 2 := fun g => sum_congr rfl fun i hi => by rw [e i hi]
  have e4 : ∑ i ∈ range D.n, ‖((√(wgt D i) * D.z i s : ℝ) : ℂ) * (v i / (om0 D s i : ℂ))‖ ^ 2 = nsq D v := sum_congr rfl fun i hi => by rw [e i hi]
  rw [e3, e4] at h3
  exact h3

/-- The constant of the energy. -/
lemma tau_lower (al be s : ℝ) (h1 : s < al + 1) (h2 : be < s) (hbe : |be| ≤ al) : ∃ C : ℝ, ∀ D : Dat, D.al = al → D.be = be → Real.log D.n - C ≤ D.tau s := by
  refine ⟨1 - (dg (al + 1 - s) + dg (s - be)) / 2, fun D ha hb => ?_⟩
  have hn : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have hC := D.hC
  have hb' := abs_le.1 hbe
  have key : ∀ x : ℝ, (D.n : ℝ) ≤ x → Real.log D.n - 1 ≤ dg x := fun x hx => by
    have a1 := (lg_bounds (show 1 / 2 ≤ x by linarith)).2
    have a2 := Real.log_le_log (by linarith) hx
    have a3 : 1 / x ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have k1 := key (D.A + s) (by unfold Dat.A; rw [ha]; linarith [hb'.1])
  have k2 := key (D.C + 1 - s) (by rw [ha] at hC; linarith)
  unfold Dat.tau
  rw [ha, hb]; linarith

lemma ent_half (i j : ℕ) : D.ent P D.psm i j = 2 * D.ent P (Psi (D.sig - (D.al + 1))) i j := ent_smul 2 _ i j

lemma ent_sub (f g : ℝ → ℝ) (i j : ℕ) : D.ent P (fun k => f k - g k) i j = D.ent P f i j - D.ent P g i j := by
  unfold Dat.ent; rw [← sum_sub_distrib]; exact sum_congr rfl fun κ _ => by ring

/-- **The energy controls the differences.** -/
theorem energy_jump (al be Δ : ℝ) (hbe : |be| ≤ al) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ D P, Par al be Δ D → D.Sys (wgt D) P → ∀ L ≤ Real.log D.n + 1, ∀ m ≤ D.n, (∀ i < m, D.ell i ≤ D.A / 2) → ∀ v,
    c * J m v ≤ En D P L v + C * nsq D v := by
  classical
  by_cases hΔ : 0 ≤ Δ
  swap
  · exact ⟨1, 0, one_pos, le_rfl, fun D P hD => absurd hD.nonneg hΔ⟩
  have hb := abs_le.1 hbe
  let q := (be - al + Δ) / 2
  let t := max ((1 + Δ) / 2) |q|
  let s := 1 + (al + be + Δ) / 2 - t
  have t1 : (1 + Δ) / 2 ≤ t := le_max_left _ _
  have t2 : |q| ≤ t := le_max_right _ _
  have t3 : t < 1 + (al - be + Δ) / 2 := max_lt (by linarith) (abs_lt.2 ⟨by simp only [q]; linarith, by simp only [q]; linarith⟩)
  have h1 : s < al + 1 := by simp only [s]; linarith
  have h2 : be < s := by simp only [s]; linarith
  obtain ⟨c, hc, k1⟩ := ker_lower al be Δ hbe
  obtain ⟨K, hK, k2⟩ := om0_step al be Δ s hbe h1 h2
  obtain ⟨C, k3⟩ := tau_lower al be s h1 h2 hbe
  let M := Real.exp (2 * K + 1) * (K + 1)
  have hM : 0 ≤ M := by positivity
  refine ⟨c / 2, 1 + |C| + 5 * (c / 2 * M), by positivity, by positivity, fun D P hD h L hL m hm hA v => ?_⟩
  have hsig : D.sig = 1 + (al + be + Δ) / 2 := by have := hD.CA; unfold Dat.sig; rw [hD.al, hD.be]; linarith
  have hst : D.sig - s = t := by rw [hsig]; simp only [s]; ring
  have hq : D.sig - (D.al + 1) = q := by rw [hsig, hD.al]; simp only [q]; ring
  have hk0 : D.kay 0 + 1 = 1 + (al - be + Δ) / 2 := by unfold Dat.kay; rw [hsig, hD.be]; push_cast; ring
  have h1' : s < D.al + 1 := by rwa [hD.al]
  have h2' : D.be < s := by rwa [hD.be]
  have hom : ∀ i < D.n, 0 < om0 D s i := fun i hi => om0_pos h.weight h1' h2' hi
  have hf := form' h h1' h2' v
  have hoff : ∀ i < D.n, ∀ j < D.n, i ≠ j → 0 ≤ -mat D (wgt D) P s i j := fun i hi j hj hij => by linarith [mat_offdiag h h1' h2' hi hj hij]
  let T : ℕ → ℕ → ℝ := fun i j => -mat D (wgt D) P s i j * (om0 D s i * om0 D s j) * ‖v i / om0 D s i - v j / om0 D s j‖ ^ 2
  have hT0 : ∀ i < D.n, ∀ j < D.n, 0 ≤ T i j := fun i hi j hj => by
    by_cases hij : i = j
    · subst hij; simp [T]
    · exact mul_nonneg (mul_nonneg (hoff i hi j hj hij) (mul_nonneg (hom i hi).le (hom j hj).le)) (sq_nonneg _)
  have hTs : ∀ i j, T i j = T j i := fun i j => by
    simp only [T]
    rw [norm_sub_rev, mul_comm (om0 D s i)]
    congr 3
    unfold mat; rw [Dat.ent_symm]
    by_cases hij : i = j
    · subst hij; rfl
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]; ring
  -- one pair
  have hpair : ∀ i ∈ range m, ∀ j ∈ range m, (if near i j then c / 2 * (ee i * ee j * ‖v i / ee i - v j / ee j‖ ^ 2 / ((i : ℝ) - j)) - c / 2 * M * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / (1 + (j : ℝ))) else 0) ≤ if j < i then T i j else 0 := fun i hi j hj => by
    have hi := mem_range.1 hi
    have hj := mem_range.1 hj
    have hi' : i < D.n := by omega
    have hj' : j < D.n := by omega
    by_cases hn : near i j
    swap
    · rw [ite_eq_right hn]; split_ifs
      · exact hT0 i hi' j hj'
      · exact le_rfl
    rw [ite_eq_left hn, ite_eq_left hn.1]
    have hd : (0 : ℝ) < i - j := by have : (j : ℝ) < i := by exact_mod_cast hn.1
                                    linarith
    have b1 := k1 D hD h.weight i j hn.1 hi' (hA i hi) hn.2
    have b2 := D.kernel h j i hn.1 hi'
    rw [ent_half, hq] at b2
    have b3 := ent_mono h t2 (by rw [hk0]; exact t3) hi' hj'
    rw [ent_sub] at b3
    have b4 : c / 2 / ((i : ℝ) - j) ≤ -mat D (wgt D) P s i j := by
      unfold mat
      rw [ite_eq_right (by have := hn.1; omega), zero_add, hst, ← mul_neg]
      have : D.ker (wgt D) i j / 2 ≤ -D.ent P (Psi t) i j := by linarith
      have b5 := mul_le_mul_of_nonneg_left this (show 0 ≤ √(wgt D i) * √(wgt D j) by positivity)
      calc _ = c / ((i : ℝ) - j) / 2 := by ring
        _ ≤ √(wgt D i) * √(wgt D j) * D.ker (wgt D) i j / 2 := by linarith
        _ ≤ _ := by linarith
    have b6 := swap (hom i hi') (hom j hj') (ee_pos i) (ee_pos j) (v i) (v j)
    obtain ⟨r1, r2⟩ := ratios hK hn (hom i hi') (hom j hj') (slow (X := fun i => Real.log (om0 D s i)) hK hn.1.le fun l hl1 hl2 => k2 D hD h.weight l (by omega) (hA _ (by omega)))
    have b7 : ee i * ee j * ‖v i / ee i - v j / ee j‖ ^ 2 - M * (((i : ℝ) - j) / (1 + j)) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2) ≤ om0 D s i * om0 D s j * ‖v i / om0 D s i - v j / om0 D s j‖ ^ 2 := by
      refine le_trans ?_ b6
      have := mul_le_mul_of_nonneg_right r1 (sq_nonneg ‖v i‖)
      have := mul_le_mul_of_nonneg_right r2 (sq_nonneg ‖v j‖)
      simp only [M]; linarith
    have b8 : 0 ≤ om0 D s i * om0 D s j * ‖v i / om0 D s i - v j / om0 D s j‖ ^ 2 := mul_nonneg (mul_nonneg (hom i hi').le (hom j hj').le) (sq_nonneg _)
    calc _ = c / 2 / ((i : ℝ) - j) * (ee i * ee j * ‖v i / ee i - v j / ee j‖ ^ 2 - M * (((i : ℝ) - j) / (1 + j)) * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) := by field_simp
      _ ≤ c / 2 / ((i : ℝ) - j) * (om0 D s i * om0 D s j * ‖v i / om0 D s i - v j / om0 D s j‖ ^ 2) := mul_le_mul_of_nonneg_left b7 (by positivity)
      _ ≤ -mat D (wgt D) P s i j * (om0 D s i * om0 D s j * ‖v i / om0 D s i - v j / om0 D s j‖ ^ 2) := mul_le_mul_of_nonneg_right b4 b8
      _ = _ := by simp only [T]; ring
  -- the sum
  have hsum : ∑ i ∈ range m, ∑ j ∈ range m, (if j < i then T i j else 0) ≤ 1 / 2 * ∑ i ∈ range D.n, ∑ j ∈ range D.n, T i j := by
    have a1 : ∑ i ∈ range m, ∑ j ∈ range m, (if j < i then T i j else 0) ≤ ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if j < i then T i j else 0) := by
      have hnn : ∀ i ∈ range D.n, ∀ j ∈ range D.n, 0 ≤ (if j < i then T i j else 0) := fun i hi j hj => by
        split_ifs
        · exact hT0 i (mem_range.1 hi) j (mem_range.1 hj)
        · exact le_rfl
      have hs := range_subset_range.2 hm
      exact (sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg hs fun j hj _ => hnn i (hs hi) j hj).trans (sum_le_sum_of_subset_of_nonneg hs fun i hi _ => sum_nonneg fun j hj => hnn i hi j hj)
    have a2 : ∑ i ∈ range D.n, ∑ j ∈ range D.n, T i j = ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if j < i then T i j else 0) + ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i < j then T i j else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with hij | hij | hij
      · rw [ite_eq_right (by omega), ite_eq_left hij, zero_add]
      · subst hij; simp [T]
      · rw [ite_eq_left hij, ite_eq_right (by omega), add_zero]
    have a3 : ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if i < j then T i j else 0) = ∑ i ∈ range D.n, ∑ j ∈ range D.n, (if j < i then T i j else 0) := by
      rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hTs]
    rw [a2, a3]; linarith
  have hJ : c / 2 * J m v - c / 2 * M * (5 * ∑ i ∈ range m, ‖v i‖ ^ 2) ≤ ∑ i ∈ range m, ∑ j ∈ range m, (if j < i then T i j else 0) := by
    refine le_trans ?_ (sum_le_sum fun i hi => sum_le_sum fun j hj => hpair i hi j hj)
    have a1 := mul_le_mul_of_nonneg_left (losses m v) (show 0 ≤ c / 2 * M by positivity)
    have a2 : ∑ i ∈ range m, ∑ j ∈ range m, (if near i j then c / 2 * (ee i * ee j * ‖v i / ee i - v j / ee j‖ ^ 2 / ((i : ℝ) - j)) - c / 2 * M * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / (1 + (j : ℝ))) else 0) =
        c / 2 * J m v - c / 2 * M * ∑ i ∈ range m, ∑ j ∈ range m, (if near i j then (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / (1 + (j : ℝ)) else 0) := by
      unfold J
      simp only [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [a2]; linarith
  have hnm : ∑ i ∈ range m, ‖v i‖ ^ 2 ≤ nsq D v := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hm) fun _ _ _ => sq_nonneg _
  have hnn : 0 ≤ nsq D v := sum_nonneg fun _ _ => sq_nonneg _
  -- the logarithms
  have hC' := D.hC
  have hlog : ∑ i ∈ range D.n, Psi s (D.ell i) * ‖v i‖ ^ 2 + ∑ κ ∈ range D.n, Psi (D.sig - s) (D.kay κ) * ‖tv D P v κ‖ ^ 2 ≤ En D P L v + L * nsq D v := by
    unfold En
    rw [sub_add_cancel]
    refine add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Psi_le_log (abs_lt.2 ⟨?_, ?_⟩)) (sq_nonneg _)) (sum_le_sum fun κ _ => mul_le_mul_of_nonneg_right (Psi_le_log (abs_lt.2 ⟨?_, ?_⟩)) (sq_nonneg _))
    · unfold Dat.ell; linarith [i.cast_nonneg (α := ℝ), hD.al, hb.1]
    · unfold Dat.ell; linarith [i.cast_nonneg (α := ℝ), hD.al, hb.1]
    · rw [kay_eq]; linarith [κ.cast_nonneg (α := ℝ), abs_nonneg q]
    · rw [kay_eq]; linarith [κ.cast_nonneg (α := ℝ), abs_nonneg q]
  have hτ := mul_le_mul_of_nonneg_right (show L - 1 - |C| ≤ D.tau s by linarith [k3 D hD.al hD.be, le_abs_self C]) hnn
  have hfin := mul_le_mul_of_nonneg_left hnm (show 0 ≤ 5 * (c / 2 * M) by positivity)
  change _ = 1 / 2 * ∑ i ∈ range D.n, ∑ j ∈ range D.n, T i j at hf
  linarith

end PairingMeasurements.Frame

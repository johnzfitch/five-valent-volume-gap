/-
Helper for Sections 4 to 6 of "The Three-Spin Limit of the Five-Valent Volume Operator": the least
size `D²` of a site in the row `ℓ`, on each colour.

* `sizeP ℓ = 2 γ(0) γ(ℓ)`, `sizeS ℓ = 2 γ(1/2) γ(ℓ - 1/2)`: the minima on the targets and sources;
* `wt_tgt_ge`, `wt_src_ge`; `sizeP_mul_sizeS`, `sizeP_mul_sizeS_succ`: the products `2m`, `2m + 1`;
* `wt_src_pow`: `D⁸ ≥ b_m² ℓ (ℓ + 1)` on the sources.
-/
import ThreeSpin.InverseRay

namespace ThreeSpin

open Matrix Finset VolumeGap UniformGap

lemma gam_cross {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    gam u * gam (v + 1) ≤ gam (u + 1) * gam v := by
  have h1 := gam_add_one hu
  have h2 := gam_add_one (hu.trans huv)
  have p1 := gam_pos hu
  have p2 := gam_pos (hu.trans huv)
  have e1 : gam (u + 1) = (u + 1) / (u + 1 / 2) * gam u := by
    rw [div_mul_eq_mul_div, eq_div_iff (by linarith)]; exact h1
  have e2 : gam (v + 1) = (v + 1) / (v + 1 / 2) * gam v := by
    rw [div_mul_eq_mul_div, eq_div_iff (by linarith)]; exact h2
  rw [e1, e2]
  have : (v + 1) / (v + 1 / 2) ≤ (u + 1) / (u + 1 / 2) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  calc _ = (v + 1) / (v + 1 / 2) * (gam u * gam v) := by ring
    _ ≤ (u + 1) / (u + 1 / 2) * (gam u * gam v) := by gcongr
    _ = _ := by ring

lemma gam_ends_aux {t : ℝ} (ht : 0 ≤ t) (r : ℕ) : ∀ s : ℕ, r ≤ s →
    gam t * gam (t + (r + s : ℕ)) ≤ gam (t + r) * gam (t + s) := by
  induction r with
  | zero => intro s _; simp
  | succ r ih =>
    intro s hs
    have h1 := ih (s + 1) (by omega)
    have h2 := gam_cross (u := t + r) (v := t + s) (by positivity)
      (by have : (r : ℝ) ≤ s := by exact_mod_cast (by omega : r ≤ s)
          linarith)
    rw [show r + 1 + s = r + (s + 1) by ring]
    refine h1.trans ?_
    push_cast
    rwa [← add_assoc, ← add_assoc]

/-- On a row the size is least at the ends. -/
lemma gam_ends {t : ℝ} (ht : 0 ≤ t) (r s : ℕ) :
    gam t * gam (t + (r + s : ℕ)) ≤ gam (t + r) * gam (t + s) := by
  rcases le_total r s with h | h
  · exact gam_ends_aux ht r s h
  · have := gam_ends_aux ht s r h
    rwa [add_comm s r, mul_comm (gam (t + s))] at this

lemma gam_mono_nat {t : ℝ} (ht : 0 ≤ t) {i j : ℕ} (h : i ≤ j) : gam (t + i) ≤ gam (t + j) := by
  refine monotone_nat_of_le_succ (f := fun n : ℕ => gam (t + n)) (fun n => ?_) h
  have h1 := gam_le_half_step (t := t + n) (by positivity)
  have h2 := gam_le_half_step (t := t + n + 1 / 2) (by positivity)
  have : t + (n + 1 : ℕ) = t + n + 1 / 2 + 1 / 2 := by push_cast; ring
  rw [this]; exact h1.trans h2

/-- The least size of a target in the row `ℓ`. -/
noncomputable def sizeP (l : ℕ) : ℝ := 2 * gam 0 * gam l

/-- The least size of a source in the row `ℓ`. -/
noncomputable def sizeS (l : ℕ) : ℝ := 2 * gam (1 / 2) * gam ((l : ℝ) - 1 / 2)

lemma sizeP_pos (l : ℕ) : 0 < sizeP l := by
  have := gam_pos (le_refl (0 : ℝ)); have := gam_pos (Nat.cast_nonneg (α := ℝ) l)
  unfold sizeP; positivity

lemma sizeS_pos {l : ℕ} (hl : 1 ≤ l) : 0 < sizeS l := by
  have h : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have := gam_pos (t := 1 / 2) (by norm_num); have := gam_pos (t := (l : ℝ) - 1 / 2) (by linarith)
  unfold sizeS; positivity

lemma sizeP_mono {l l' : ℕ} (h : l ≤ l') : sizeP l ≤ sizeP l' := by
  have := gam_pos (le_refl (0 : ℝ))
  have := gam_mono_nat (le_refl (0 : ℝ)) h
  rw [zero_add, zero_add] at this
  unfold sizeP; gcongr

lemma sizeS_mono {l l' : ℕ} (h0 : 1 ≤ l) (h : l ≤ l') : sizeS l ≤ sizeS l' := by
  have := gam_pos (t := 1 / 2) (by norm_num)
  have h1 := gam_mono_nat (t := 1 / 2) (by norm_num) (show l - 1 ≤ l' - 1 by omega)
  rw [Nat.cast_sub h0, Nat.cast_sub (h0.trans h)] at h1
  unfold sizeS
  have e : ∀ x : ℝ, x - 1 / 2 = 1 / 2 + (x - (1 : ℕ)) := fun x => by push_cast; ring
  rw [e, e]; gcongr

lemma gam_zero_mul_half : gam 0 * gam (1 / 2) = 1 / 2 := by
  have := gam_mul_gam_half (le_refl (0 : ℝ)); simpa using this

lemma sizeP_mul_sizeS {l : ℕ} (hl : 1 ≤ l) : sizeP l * sizeS l = 2 * l := by
  have h : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h1 := gam_mul_gam_half (t := (l : ℝ) - 1 / 2) (by linarith)
  rw [sub_add_cancel] at h1
  unfold sizeP sizeS
  linear_combination 4 * (gam l * gam (l - 1 / 2)) * gam_zero_mul_half + 2 * h1

lemma sizeP_mul_sizeS_succ (l : ℕ) : sizeP l * sizeS (l + 1) = 2 * l + 1 := by
  have h1 := gam_mul_gam_half (t := (l : ℝ)) (Nat.cast_nonneg _)
  unfold sizeP sizeS
  rw [show ((l + 1 : ℕ) : ℝ) - 1 / 2 = l + 1 / 2 by push_cast; ring]
  linear_combination 4 * (gam l * gam (l + 1 / 2)) * gam_zero_mul_half + 2 * h1

section Sites
variable {m a : ℕ} {M : ℤ} {i j : ℕ}

lemma wt_tgt_ge (hM : (a + M) % 2 = 0) (h : Tgt m a M i j) : sizeP (m + i) ≤ invWt m a M i j := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨r, s, e1, e2, e3⟩ : ∃ r s : ℕ, rL m i = (2 * r : ℕ) + (2 * s : ℕ) ∧
      idxG a M j = (2 * r : ℕ) - (2 * s : ℕ) ∧ m + i = r + s :=
    ⟨((rL m i + idxG a M j) / 4).toNat, ((rL m i - idxG a M j) / 4).toNat, by
      unfold rL idxG at *; omega, by unfold rL idxG at *; omega, by unfold rL idxG at *; omega⟩
  have h := gam_ends (le_refl (0 : ℝ)) r s
  unfold invWt sizeP
  rw [raySq_of_coords (f := 2 * r) (e := 2 * s) e1 e2, e3]
  simp only [zero_add] at h
  rw [show ((2 * r : ℕ) : ℝ) / 2 = r by push_cast; ring,
    show ((2 * s : ℕ) : ℝ) / 2 = s by push_cast; ring]
  nlinarith

lemma wt_src_ge (hM : (a + M) % 2 = 0) (h : Src m a M i j) : 1 ≤ m + i ∧ sizeS (m + i) ≤ invWt m a M i j := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨r, s, e1, e2, e3⟩ : ∃ r s : ℕ, rL m i = (2 * r + 1 : ℕ) + (2 * s + 1 : ℕ) ∧
      idxG a M j = (2 * r + 1 : ℕ) - (2 * s + 1 : ℕ) ∧ m + i = r + s + 1 :=
    ⟨((rL m i + idxG a M j) / 4).toNat, ((rL m i - idxG a M j) / 4).toNat, by
      unfold rL idxG at *; omega, by unfold rL idxG at *; omega, by unfold rL idxG at *; omega⟩
  refine ⟨by omega, ?_⟩
  have h := gam_ends (t := 1 / 2) (by norm_num) r s
  unfold invWt sizeS
  rw [raySq_of_coords (f := 2 * r + 1) (e := 2 * s + 1) e1 e2, e3]
  rw [show ((2 * r + 1 : ℕ) : ℝ) / 2 = 1 / 2 + r by push_cast; ring,
    show ((2 * s + 1 : ℕ) : ℝ) / 2 = 1 / 2 + s by push_cast; ring,
    show ((r + s + 1 : ℕ) : ℝ) - 1 / 2 = 1 / 2 + (r + s : ℕ) by push_cast; ring]
  nlinarith

/-- `b_m² = (3m - 3/4)² / (m (m + 1))`. -/
noncomputable def bSq (m : ℕ) : ℝ := (3 * (m : ℝ) - 3 / 4) ^ 2 / (m * (m + 1))

lemma ratio_mono {m l : ℝ} (hm : 1 ≤ m) (hl : m ≤ l) :
    (m - 1 / 4) ^ 2 * (l * (l + 1)) ≤ (l - 1 / 4) ^ 2 * (m * (m + 1)) := by
  obtain ⟨d, rfl⟩ : ∃ d, l = m + d := ⟨l - m, by ring⟩
  have hd : 0 ≤ d := by linarith
  nlinarith [mul_nonneg hd (sub_nonneg.2 hm), mul_nonneg (mul_nonneg hd hd) (sub_nonneg.2 hm),
    mul_nonneg (mul_nonneg hd (sub_nonneg.2 hm)) (sub_nonneg.2 hm), mul_nonneg hd hd,
    mul_nonneg (mul_nonneg hd hd) (mul_nonneg (sub_nonneg.2 hm) (sub_nonneg.2 hm))]

lemma sizeS_sq_ge {l : ℕ} (hl : 1 ≤ l) : 3 * ((l : ℝ) - 1 / 4) ≤ sizeS l ^ 2 := by
  have h : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h1 := le_gam_sq (t := (l : ℝ) - 1 / 2) (by linarith)
  have h2 := gam_half_sq
  have h3 := Real.pi_gt_three
  unfold sizeS
  calc 3 * ((l : ℝ) - 1 / 4) ≤ Real.pi * ((l : ℝ) - 1 / 4) := by gcongr; linarith
    _ = 4 * (Real.pi / 4) * (l - 1 / 2 + 1 / 4) := by ring
    _ ≤ 4 * (Real.pi / 4) * gam (l - 1 / 2) ^ 2 := by gcongr
    _ = _ := by rw [← h2]; ring

lemma bSq_mul_le {m l : ℕ} (hm : 1 ≤ m) (h : m ≤ l) :
    bSq m * ((l : ℝ) * (l + 1)) ≤ sizeS l ^ 4 := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m : ℝ) ≤ l := by exact_mod_cast h
  have h3 := sizeS_sq_ge (hm.trans h)
  have h4 := ratio_mono h1 h2
  unfold bSq
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc (3 * (m : ℝ) - 3 / 4) ^ 2 * (l * (l + 1)) = 9 * ((m - 1 / 4) ^ 2 * (l * (l + 1))) := by ring
    _ ≤ 9 * (((l : ℝ) - 1 / 4) ^ 2 * (m * (m + 1))) := by gcongr
    _ = (3 * ((l : ℝ) - 1 / 4)) ^ 2 * (m * (m + 1)) := by ring
    _ ≤ (sizeS l ^ 2) ^ 2 * (m * (m + 1)) := by gcongr; linarith
    _ = _ := by ring

/-- `D⁸ ≥ b_m² ℓ (ℓ + 1)` on the sources. -/
lemma wt_src_pow (hM : (a + M) % 2 = 0) (hm : 1 ≤ m) (h : Src m a M i j) :
    bSq m * (((m : ℝ) + i) * (m + i + 1)) ≤ invWt m a M i j ^ 4 := by
  obtain ⟨h1, h2⟩ := wt_src_ge hM h
  have h3 := bSq_mul_le hm (Nat.le_add_right m i)
  push_cast at h3
  exact h3.trans (pow_le_pow_left₀ (sizeS_pos h1).le h2 4)

end Sites

end ThreeSpin

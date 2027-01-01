/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: one end. The part `endOp` of `D` minus half the digamma sum that belongs to the pairs `23` and `45` is a function on
the grid (`end_eq`); the mass of the high rows is small (`tail_mass`), so that finitely many rows give the limits (`end_square`, `end_mean`).
-/
import PairingMeasurements.ProfSum
import ConservedQuantity.ShareMain

namespace PairingMeasurements.Prof

open Matrix VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave Filter Topology Finset PairingMeasurements.StateSite

variable {i : ℕ}

/-- The part of `D` minus half the digamma sum that belongs to the pairs `23` and `45`. -/
noncomputable def endOp (a : Fin 5 → ℕ) : Op a := pairFun a 1 2 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) - (1 / 2 : ℂ) • (pairFun a 1 2 (fun l => (psi (1 + l) : ℂ)) + pairFun a 3 4 (fun l => (psi (1 + l) : ℂ)))

lemma end_eq (x : St i) : act (endOp (spins 2 0 x.1)) x.2.1 = iso x.1 (cut gg x) := by
  have h : act (endOp (spins 2 0 x.1)) (iso x.1 (coord x)) = iso x.1 (cut gg x) := by
    unfold endOp act
    rw [map_sub, map_smul, map_add]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply]
    rw [(iso_is x.1).pair, (iso_is x.1).pair, iso_pair, ← map_add, ← map_smul, ← map_sub]
    congr 1
    ext p
    change ((Real.log (1 + (p.1.1 : ℝ) / 2) : ℝ) : ℂ) * coord x p - (1 / 2 : ℂ) * ((psi (1 + (p.1.1 : ℝ) / 2) : ℂ) * coord x p + (psi (1 + (p.1.2 : ℝ) / 2) : ℂ) * coord x p) = (gg p.1 : ℂ) * coord x p
    unfold gg
    push_cast; ring
  rwa [iso_coord] at h

/-- A function of the pair `23` on a state. -/
lemma low_eq (f : ℝ → ℝ) (κ : ℤ × ℤ → ℝ) (x : St i) : act (pairFun (spins 2 0 x.1) 1 2 (fun l => (f l : ℂ))) (iso x.1 (cut κ x)) = iso x.1 (cut (fun s => f ((s.1 : ℝ) / 2) * κ s) x) := by
  unfold act
  rw [(iso_is x.1).pair]
  congr 1
  ext p
  change (f ((p.1.1 : ℝ) / 2) : ℂ) * ((κ p.1 : ℂ) * coord x p) = ((f ((p.1.1 : ℝ) / 2) * κ p.1 : ℝ) : ℂ) * coord x p
  push_cast; ring

lemma cut_one (x : St i) : iso x.1 (cut (fun _ => 1) x) = x.2.1 := by
  rw [← iso_coord x]
  congr 1
  ext p
  change ((1 : ℝ) : ℂ) * coord x p = coord x p
  rw [Complex.ofReal_one, one_mul]

lemma cut_add (κ κ' : ℤ × ℤ → ℝ) (x : St i) : iso x.1 (cut (fun s => κ s + κ' s) x) = iso x.1 (cut κ x) + iso x.1 (cut κ' x) := by
  rw [← map_add]; congr 1; ext p
  change ((κ p.1 + κ' p.1 : ℝ) : ℂ) * coord x p = (κ p.1 : ℂ) * coord x p + (κ' p.1 : ℂ) * coord x p
  push_cast; ring

lemma cut_sub (κ κ' : ℤ × ℤ → ℝ) (x : St i) : iso x.1 (cut (fun s => κ s - κ' s) x) = iso x.1 (cut κ x) - iso x.1 (cut κ' x) := by
  rw [← map_sub]; congr 1; ext p
  change ((κ p.1 - κ' p.1 : ℝ) : ℂ) * coord x p = (κ p.1 : ℂ) * coord x p - (κ' p.1 : ℂ) * coord x p
  push_cast; ring

lemma cut_le {κ κ' : ℤ × ℤ → ℝ} {c : ℝ} (hc : 0 ≤ c) (x : St i) (h : ∀ s ∈ Gs (spins 2 0 x.1), |κ s| ≤ c * |κ' s|) : ‖iso x.1 (cut κ x)‖ ≤ c * ‖iso x.1 (cut κ' x)‖ := by
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [fld_cut, fld_cut, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, ← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (h p.1 p.2) (norm_nonneg _)) 2

/-- The weight of the high rows. -/
noncomputable def wt (T : ℕ) (l : ℝ) : ℝ := if (T : ℝ) ≤ l then 1 / √(1 + l) else 0

lemma rt_big (b : ℕ) : rt b ^ 2 = 2 * bigL 0 b := by rw [rt_sq, Share.bigL_eq]

/-- **The mass of the high rows.** -/
theorem tail_mass (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, ∀ᶠ x : St i in Fl i, rt x.1 ^ 2 * ‖act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1‖ ^ 2 ≤ C / (1 + T) := by
  classical
  obtain ⟨r, hr⟩ := Share.exists_record_of (S := 2) 0 (m := 0) (dn := 0) (lam := 0) two_pos rfl (by simp) (by simp) i
  obtain ⟨U, -, -, -, C, hC, h⟩ := Share.share_limits_record two_pos even_two hr
  refine ⟨C, hC, fun T => ?_⟩
  refine (ev_in (h T)).mono fun x hx => le_trans (le_of_eq ?_) hx
  have e1 : (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ)))ᴴ * pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ)) = pairFun (spins 2 0 x.1) 1 2 (fun l => ((wt T l ^ 2 : ℝ) : ℂ)) := by
    rw [pairFun_conjTranspose, pairFun_mul]
    congr 1; funext l
    rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have e2 : ((‖act (pairFun (spins 2 0 x.1) 1 2 (fun l => (wt T l : ℂ))) x.2.1‖ ^ 2 : ℝ) : ℂ) = inner ℂ x.2.1 (act (pairFun (spins 2 0 x.1) 1 2 (fun l => ((wt T l ^ 2 : ℝ) : ℂ))) x.2.1) := by
    rw [← e1, MeanC.act_comp]
    unfold act
    rw [inner_adjoint, conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [MeanC.mean_split (a := spins 2 0 x.1) (b := x.1) (by decide) rfl rfl] at e2
  have e3 := Complex.ofReal_injective e2
  rw [e3, mul_sum, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  unfold wt pairShare
  rw [rt_big]
  by_cases hl : T ≤ l
  · rw [ite_eq_left (by exact_mod_cast hl), ite_eq_left hl, div_pow, one_pow, Real.sq_sqrt (by positivity)]; ring
  · rw [ite_eq_right (by exact_mod_cast hl), ite_eq_right hl]; ring

end PairingMeasurements.Prof

/-
The entries of `Ψ_t(k)` off the diagonal in the basis of the first pair spin are not positive. The square root of `(J₃ + J₄)² + 1/4` and its resolvents are limits of
polynomials with nonnegative coefficients in a matrix with nonnegative entries.
-/
import PairingMeasurements.RadialKernel

namespace PairingMeasurements.Positive

open Finset Radial Filter Topology

variable {D : Dat} {W : ℕ → ℝ} {P : ℕ → ℕ → ℝ}

/-- All entries of `f(k)` are nonnegative. -/
def Pos (D : Dat) (P : ℕ → ℕ → ℝ) (f : ℝ → ℝ) : Prop := ∀ i < D.n, ∀ j < D.n, 0 ≤ D.ent P f i j

lemma ent_add (f g : ℝ → ℝ) (i j : ℕ) : D.ent P (fun k => f k + g k) i j = D.ent P f i j + D.ent P g i j := by
  unfold Dat.ent; rw [← sum_add_distrib]; exact sum_congr rfl fun κ _ => by ring

lemma ent_smul (c : ℝ) (f : ℝ → ℝ) (i j : ℕ) : D.ent P (fun k => c * f k) i j = c * D.ent P f i j := by
  unfold Dat.ent; rw [mul_sum]; exact sum_congr rfl fun κ _ => by ring

lemma ent_one (h : D.Sys W P) {i j : ℕ} (hi : i < D.n) (hj : j < D.n) : D.ent P (fun _ => 1) i j = if i = j then 1 / W j else 0 := by
  have h1 := h.complete i j hi hj
  have hW := h.weight.pos j hj
  unfold Dat.ent; simp only [one_mul]
  split_ifs at h1 ⊢
  · field_simp; linarith
  · exact (mul_eq_zero.1 h1).resolve_left hW.ne'

lemma ent_mul (h : D.Sys W P) (f g : ℝ → ℝ) (i j : ℕ) : D.ent P (fun k => f k * g k) i j = ∑ l ∈ range D.n, W l * (D.ent P f i l * D.ent P g l j) := by
  have h1 : ∀ l ∈ range D.n, W l * (D.ent P f i l * D.ent P g l j) = ∑ κ ∈ range D.n, ∑ κ' ∈ range D.n, f (D.kay κ) * P κ i * (g (D.kay κ') * P κ' j) * (W l * (P κ l * P κ' l)) := fun l _ => by
    unfold Dat.ent
    rw [sum_mul_sum, mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun κ' _ => by ring
  rw [sum_congr rfl h1, sum_comm]
  unfold Dat.ent
  refine sum_congr rfl fun κ hκ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single_of_mem κ hκ fun κ' hκ' hne => by rw [h.orth κ κ' (mem_range.1 hκ) (mem_range.1 hκ'), ite_eq_right (Ne.symm hne), mul_zero], h.orth κ κ (mem_range.1 hκ) (mem_range.1 hκ),
    ite_eq_left rfl]
  ring

lemma Pos.add {f g : ℝ → ℝ} (hf : Pos D P f) (hg : Pos D P g) : Pos D P fun k => f k + g k := fun i hi j hj => by
  rw [ent_add]; exact add_nonneg (hf i hi j hj) (hg i hi j hj)

lemma Pos.smul {f : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : Pos D P f) : Pos D P fun k => c * f k := fun i hi j hj => by
  rw [ent_smul]; exact mul_nonneg hc (hf i hi j hj)

lemma Pos.mul (h : D.Sys W P) {f g : ℝ → ℝ} (hf : Pos D P f) (hg : Pos D P g) : Pos D P fun k => f k * g k := fun i hi j hj => by
  rw [ent_mul h]
  exact sum_nonneg fun l hl => mul_nonneg (h.weight.pos l (mem_range.1 hl)).le (mul_nonneg (hf i hi l (mem_range.1 hl)) (hg l (mem_range.1 hl) j hj))

lemma pos_const (h : D.Sys W P) {c : ℝ} (hc : 0 ≤ c) : Pos D P fun _ => c := fun i hi j hj => by
  have := ent_smul (D := D) (P := P) c (fun _ => 1) i j
  simp only [mul_one] at this
  rw [this, ent_one h hi hj]
  split_ifs
  · exact mul_nonneg hc (one_div_pos.2 (h.weight.pos j hj)).le
  · simp

lemma Pos.pow (h : D.Sys W P) {f : ℝ → ℝ} (hf : Pos D P f) (m : ℕ) : Pos D P fun k => f k ^ m := by
  induction m with
  | zero => simpa using pos_const h zero_le_one
  | succ m ih => simp only [pow_succ]; exact ih.mul h hf

lemma Pos.sum (h : D.Sys W P) {f : ℕ → ℝ → ℝ} (m : ℕ) (hf : ∀ j < m, Pos D P (f j)) : Pos D P fun k => ∑ j ∈ range m, f j k := by
  induction m with
  | zero => simpa using pos_const h le_rfl
  | succ m ih => simp only [sum_range_succ]; exact (ih fun j hj => hf j (by omega)).add (hf m (by omega))

lemma tendsto_ent {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (h : ∀ κ < D.n, Tendsto (fun m => f m (D.kay κ)) atTop (𝓝 (g (D.kay κ)))) (i j : ℕ) :
    Tendsto (fun m => D.ent P (f m) i j) atTop (𝓝 (D.ent P g i j)) :=
  tendsto_finsetSum _ fun κ hκ => ((h κ (mem_range.1 hκ)).mul_const _).mul_const _

lemma Pos.lim {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ m, Pos D P (f m)) (h : ∀ κ < D.n, Tendsto (fun m => f m (D.kay κ)) atTop (𝓝 (g (D.kay κ)))) : Pos D P g :=
  fun i hi j hj => ge_of_tendsto' (tendsto_ent h i j) fun m => hf m i hi j hj

lemma kay_nonneg (κ : ℕ) : 0 ≤ D.kay κ := by
  have h1 := abs_le.1 D.hbe
  have h2 := D.hC
  have h3 : (0 : ℝ) ≤ κ := κ.cast_nonneg
  unfold Dat.kay Dat.sig Dat.A; linarith

lemma kay_eq (κ : ℕ) : D.kay κ = κ + D.kay 0 := by unfold Dat.kay; push_cast; ring

/-- The first Casimir operator: the entries of `R - (k + ½)²`. -/
lemma exists_radius (h : D.Sys W P) : ∃ R : ℝ, 1 ≤ R ∧ (∀ κ < D.n, D.kay κ + 1 / 2 ≤ R) ∧ Pos D P fun k => R ^ 2 - (k + 1 / 2) ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ i ∈ range D.n, |D.vd (D.ell i)| ≤ c := ⟨∑ i ∈ range D.n, |D.vd (D.ell i)|, fun i hi => single_le_sum (f := fun i => |D.vd (D.ell i)|) (fun _ _ => abs_nonneg _) hi⟩
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0 (mem_range.2 D.hn))
  have hk := kay_nonneg (D := D) D.n
  refine ⟨c + D.kay D.n + 1, by linarith, fun κ hκ => ?_, fun i hi j hj => ?_⟩
  · have : (κ : ℝ) ≤ D.n := by exact_mod_cast hκ.le
    rw [kay_eq] at hk ⊢; rw [kay_eq D.n]; linarith
  have e1 : D.ent P (fun k => (c + D.kay D.n + 1) ^ 2 - (k + 1 / 2) ^ 2) i j = ((c + D.kay D.n + 1) ^ 2 - 1 / 4) * D.ent P (fun _ => 1) i j - D.opV (fun i => D.ent P (fun _ => 1) i j) i := by
    have : D.opV (fun i => D.ent P (fun _ => 1) i j) i = ∑ κ ∈ range D.n, D.opV (P κ) i * P κ j := by
      unfold Dat.opV Dat.ent; rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun κ _ => by ring
    rw [this]
    unfold Dat.ent
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun κ hκ => ?_
    rw [(h.eig κ (mem_range.1 hκ)).eq i hi]; ring
  rw [e1]
  unfold Dat.opV
  beta_reduce
  have o1 : ∀ i < D.n, ∀ j < D.n, 0 ≤ D.ent P (fun _ => 1) i j := fun i hi j hj => pos_const h zero_le_one i hi j hj
  have h1 : 0 ≤ ((c + D.kay D.n + 1) ^ 2 - 1 / 4 - D.vd (D.ell i)) * D.ent P (fun _ => 1) i j := by
    refine mul_nonneg ?_ (o1 i hi j hj)
    have := (le_abs_self _).trans (hc i (mem_range.2 hi))
    nlinarith
  have h2 : 0 ≤ D.ca (D.ell i) * D.ent P (fun _ => 1) (i - 1) j := by
    rcases i with - | i
    · rw [D.ca_zero, zero_mul]
    · exact mul_nonneg (D.ca_pos hi).le (o1 _ (by omega) j hj)
  have h3 : 0 ≤ D.cb (D.ell i) * D.ent P (fun _ => 1) (i + 1) j := by
    rcases (show i + 1 ≤ D.n from hi).eq_or_lt with h4 | h4
    · rw [D.cb_last h4, zero_mul]
    · exact mul_nonneg (D.cb_pos h4).le (o1 _ h4 j hj)
  linarith

/-- `y ↦ ½ (N + y²)`, from zero. -/
noncomputable def iter (N : ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (N + iter N m ^ 2) / 2

lemma iter_tendsto {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : Tendsto (iter (1 - x ^ 2)) atTop (𝓝 (1 - x)) := by
  have h2 : ∀ m, 0 ≤ iter (1 - x ^ 2) m ∧ iter (1 - x ^ 2) m ≤ 1 - x ∧ 1 - x - iter (1 - x ^ 2) m ≤ (1 - x) ^ m := fun m => by
    induction m with
    | zero => simp only [iter, pow_zero]; refine ⟨le_rfl, by linarith, by linarith⟩
    | succ m ih =>
      obtain ⟨a1, a2, a3⟩ := ih
      simp only [iter]
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      have : 1 - x - (1 - x ^ 2 + iter (1 - x ^ 2) m ^ 2) / 2 = (1 - x - iter (1 - x ^ 2) m) * ((1 - x + iter (1 - x ^ 2) m) / 2) := by ring
      rw [this, pow_succ (1 - x) m]
      exact mul_le_mul a3 (by linarith) (by linarith) (pow_nonneg (by linarith) _)
  have h3 : Tendsto (fun m => 1 - x - (1 - x) ^ m) atTop (𝓝 (1 - x - 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).const_sub _
  rw [sub_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun m => by have := (h2 m).2.2; dsimp only; linarith) fun m => (h2 m).2.1

/-- `R - (k + ½)`. -/
lemma pos_root (h : D.Sys W P) : ∃ R : ℝ, 1 ≤ R ∧ (∀ κ < D.n, D.kay κ + 1 / 2 ≤ R) ∧ Pos D P fun k => R - (k + 1 / 2) := by
  obtain ⟨R, h1, h2, h3⟩ := exists_radius h
  have hR : 0 < R := by linarith
  refine ⟨R, h1, h2, ?_⟩
  have h4 : ∀ m, Pos D P fun k => R * iter (1 - ((k + 1 / 2) / R) ^ 2) m := fun m => by
    refine Pos.smul hR.le ?_
    induction m with
    | zero => simpa [iter] using pos_const h le_rfl
    | succ m ih =>
      have e : (fun k => iter (1 - ((k + 1 / 2) / R) ^ 2) (m + 1)) = fun k => 1 / (2 * R ^ 2) * (R ^ 2 - (k + 1 / 2) ^ 2) + 1 / 2 * (iter (1 - ((k + 1 / 2) / R) ^ 2) m ^ 2) := by
        funext k; simp only [iter]; field_simp
      rw [e]
      exact (h3.smul (by positivity)).add ((ih.pow h 2).smul (by norm_num))
  refine Pos.lim h4 fun κ hκ => ?_
  have hk := kay_nonneg (D := D) κ
  have h5 := (iter_tendsto (x := (D.kay κ + 1 / 2) / R) (by positivity) ((div_le_one hR).2 (h2 κ hκ))).const_mul R
  rwa [show R * (1 - (D.kay κ + 1 / 2) / R) = R - (D.kay κ + 1 / 2) by field_simp] at h5

/-- The resolvents. -/
lemma pos_inv (h : D.Sys W P) {a : ℝ} (ha : 0 < D.kay 0 + a) : Pos D P fun k => 1 / (k + a) := by
  obtain ⟨R, h1, h2, h3⟩ := pos_root h
  have hk : ∀ κ, 0 < D.kay κ + a := fun κ => by rw [kay_eq]; have := κ.cast_nonneg (α := ℝ); linarith
  have hQ : 0 < R - 1 / 2 + a := by linarith [h2 0 D.hn]
  have h4 : ∀ m, Pos D P fun k => ∑ j ∈ range m, 1 / (R - 1 / 2 + a) ^ (j + 1) * (R - (k + 1 / 2)) ^ j := fun m =>
    Pos.sum h m fun j _ => (h3.pow h j).smul (by positivity)
  refine Pos.lim h4 fun κ hκ => ?_
  have h5 := h2 κ hκ
  have h6 : (R - (D.kay κ + 1 / 2)) / (R - 1 / 2 + a) < 1 := by rw [div_lt_one hQ]; linarith [hk κ]
  have h7 := ((hasSum_geometric_of_lt_one (div_nonneg (by linarith) hQ.le) h6).tendsto_sum_nat).const_mul (1 / (R - 1 / 2 + a))
  have e : 1 / (R - 1 / 2 + a) * (1 - (R - (D.kay κ + 1 / 2)) / (R - 1 / 2 + a))⁻¹ = 1 / (D.kay κ + a) := by
    have : 1 - (R - (D.kay κ + 1 / 2)) / (R - 1 / 2 + a) = (D.kay κ + a) / (R - 1 / 2 + a) := by
      rw [eq_div_iff hQ.ne', sub_mul, div_mul_cancel₀ _ hQ.ne']; ring
    rw [this, inv_div, div_mul_div_comm, one_mul, mul_comm (R - 1 / 2 + a), ← div_div, div_div, div_mul_cancel_right₀ hQ.ne', one_div]
  rw [e] at h7
  refine h7.congr fun m => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [div_pow, div_mul_div_comm, one_mul, pow_succ (R - 1 / 2 + a) j, mul_comm (R - 1 / 2 + a), one_div_mul_eq_div]

/-- The digamma function. -/
lemma offdiag_dg (h : D.Sys W P) {a : ℝ} (ha : 0 < D.kay 0 + a) {i j : ℕ} (hi : i < D.n) (hj : j < D.n) (hij : i ≠ j) : D.ent P (fun k => dg (k + a)) i j ≤ 0 := by
  have hk : ∀ κ, 0 < D.kay κ + a := fun κ => by rw [kay_eq]; have := κ.cast_nonneg (α := ℝ); linarith
  have h1 : ∀ m, 0 ≤ D.ent P (fun k => (∑ l ∈ range m, 1 / (k + (a + l))) + -Real.log m * 1) i j := fun m => by
    rw [ent_add, ent_smul, ent_one h hi hj, ite_eq_right hij, mul_zero, add_zero]
    exact Pos.sum h m (fun l _ => pos_inv h (by have := l.cast_nonneg (α := ℝ); linarith)) i hi j hj
  have h2 : 0 ≤ D.ent P (fun k => -1 * dg (k + a)) i j := by
    refine ge_of_tendsto' (tendsto_ent (fun κ _ => ?_) i j) h1
    have h3 : Tendsto (fun m : ℕ => Real.log ((m : ℝ) + (D.kay κ + a)) - Real.log m - ConstNum.lg (D.kay κ + a + m) - dg (D.kay κ + a)) atTop (𝓝 (0 - 0 - dg (D.kay κ + a))) :=
      (((Real.tendsto_log_comp_add_sub_log _).comp tendsto_natCast_atTop_atTop).sub (ConstNum.tendsto_lg _)).sub_const _
    rw [show (0 : ℝ) - 0 - dg (D.kay κ + a) = -1 * dg (D.kay κ + a) by ring] at h3
    refine h3.congr fun m => ?_
    have h4 := sum_dg (hk κ) m
    simp only [add_assoc] at h4 ⊢
    rw [h4, add_comm (m : ℝ)]
    unfold ConstNum.lg dg
    rw [add_assoc]; ring
  rw [ent_smul] at h2
  linarith

/-- **The entries of `Ψ_t(k)` off the diagonal** are not positive. -/
theorem offdiag (h : D.Sys W P) {t : ℝ} (ht : |t| < D.kay 0 + 1) {i j : ℕ} (hi : i < D.n) (hj : j < D.n) (hij : i ≠ j) : D.ent P (Psi t) i j ≤ 0 := by
  have h1 := abs_lt.1 ht
  have e : Psi t = fun k => 1 / 2 * dg (k + (1 - t)) + 1 / 2 * dg (k + (1 + t)) := by
    funext k; unfold Psi; rw [show k + 1 - t = k + (1 - t) by ring, show k + 1 + t = k + (1 + t) by ring]; ring
  rw [e, ent_add, ent_smul, ent_smul]
  have a := offdiag_dg h (a := 1 - t) (by linarith) hi hj hij
  have b := offdiag_dg h (a := 1 + t) (by linarith) hi hj hij
  linarith

end PairingMeasurements.Positive

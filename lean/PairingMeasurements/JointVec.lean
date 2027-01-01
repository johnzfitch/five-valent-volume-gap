/-
"What the Three Pairings Measure" (`digammas.tex`), for the joint law: on an eigenvector of `D₀` at a fixed level of a sector every ordered product of the factors acts as a scalar,
up to `o(1)` (`fix_word`). The input is that the eigenvectors of the three operators at the same level agree in the limit.
-/
import PairingMeasurements.JointLevels
import PairingMeasurements.Ordered
import PairingMeasurements.WaveDigamma
import PairingMeasurements.OrderedMain
import ThreePairings.WordOp

namespace PairingMeasurements.JointP

open Matrix Finset Module VolumeGap ConservedQuantity ThreePairings Filter Topology

variable {S : ℕ} {d : Fin 4 → ℕ} {H : ℤ} {s : ℕ}

/-- The eigenvectors of `D_k` at the level `s` of a sector. -/
def Lev (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) (k : Fin 3) (H : ℤ) (s : ℕ) (φ : EuclideanSpace ℂ (SpinIndex (spins S d b))) : Prop :=
  φ ∈ sectorSpace (spins S d b) H ∧ ‖φ‖ = 1 ∧
    act (opD (spins S d b) (bigL d b) k) φ = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s : ℂ) • φ

/-- There is an orthonormal family of the first eigenvectors. -/
lemma exists_lev (b : ℕ) (k : Fin 3) (H : ℤ) : ∃ φ : Fin (finrank ℂ (sectorSpace (spins S d b) H)) → EuclideanSpace ℂ (SpinIndex (spins S d b)), Orthonormal ℂ φ ∧ ∀ j : Fin (finrank ℂ (sectorSpace (spins S d b) H)), Lev S d b k H j (φ j) := by
  obtain ⟨φ, h1, h2⟩ := low_basis (A := toEuclideanLin (opD (spins S d b) (bigL d b) k)) (W := sectorSpace (spins S d b) H)
    (Matrix.isSymmetric_toEuclideanLin_iff.2 (Ordered.opD_herm _ _ k)) fun v hv => D_mem (bigL d b) k hv
  exact ⟨φ, h1, fun j => ⟨(h2 j).1, h1.1 j, (h2 j).2⟩⟩

lemma act_zero {a : Fin 5 → ℕ} (v : EuclideanSpace ℂ (SpinIndex a)) : act (0 : Op a) v = 0 := by unfold act; rw [map_zero, LinearMap.zero_apply]

/-- `D̂_k` on a vector of a sector. -/
lemma hat_sector {b : ℕ} (k : Fin 3) (hH : H ∈ sectors S) {v : EuclideanSpace ℂ (SpinIndex (spins S d b))} (hv : v ∈ sectorSpace (spins S d b) H) :
    act (opHat S d b k) v = ((bigL d b ^ 2 / (Real.pi ^ 2 * boxC d k H) : ℝ) : ℂ) • (act (opD (spins S d b) (bigL d b) k) v - (tau d k H : ℂ) • v) := by
  have h0 : ∀ H', act (sector (spins S d b) H') v = if H' = H then v else 0 := fun H' => by
    have h1 := (mem_sector.1 hv).2
    have h2 : act (sector (spins S d b) H') (act (sector (spins S d b) H) v) = act (sector (spins S d b) H' * sector (spins S d b) H) v := (Word.act_mul _ _ _).symm
    rw [h1, Ordered.sector_mul] at h2
    rw [h2]
    split_ifs with h
    · rw [h, h1]
    · exact act_zero v
  have h3 : ∀ (c : ℂ) (t : ℂ) (A P : Op (spins S d b)), act (c • ((A - t • (1 : Op (spins S d b))) * P)) v = c • (act A (act P v) - t • act P v) := fun c t A P => by
    unfold act
    rw [map_smul, LinearMap.smul_apply, Word.act_mul, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, Word.act_one]
  have h4 : act (opHat S d b k) v = ∑ H' ∈ sectors S, ((bigL d b ^ 2 / (Real.pi ^ 2 * boxC d k H') : ℝ) : ℂ) • (act (opD (spins S d b) (bigL d b) k) (act (sector (spins S d b) H') v) - (tau d k H' : ℂ) • act (sector (spins S d b) H') v) := by
    rw [← sum_congr rfl fun H' _ => h3 _ _ _ _]
    unfold opHat act
    rw [map_sum, LinearMap.sum_apply]
  rw [h4, sum_eq_single_of_mem H hH fun H' _ hne => by rw [h0, ite_eq_right hne]; simp, h0, ite_eq_left rfl]

lemma boxC_pos (d : Fin 4 → ℕ) (k : Fin 3) (H : ℤ) : 0 < boxC d k H := by
  have hq : 0 < qh d k H := by unfold qh; positivity
  exact PairingMeasurements.Wave.cq_pos hq

/-- **The rescaled level** tends to `(s + 1)²`. -/
lemma hat_level (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (hH : H ∈ sectors S) (k : Fin 3) (s : ℕ) :
    Tendsto (fun b => bigL d b ^ 2 / (Real.pi ^ 2 * boxC d k H) * (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s - tau d k H)) atTop (𝓝 ((s + 1 : ℝ) ^ 2)) := by
  have hc : Real.pi ^ 2 * boxC d k H ≠ 0 := (mul_pos (pow_pos Real.pi_pos 2) (boxC_pos d k H)).ne'
  have h := (first_levels hS hd hH k s).div_const (Real.pi ^ 2 * boxC d k H)
  rw [mul_div_cancel_left₀ _ hc] at h
  exact h.congr fun b => by ring

/-- On the eigenvectors of `D₀` at the level `s` the operators act as the scalar `z`, up to `o(1)`. -/
def Fix (S : ℕ) (d : Fin 4 → ℕ) (H : ℤ) (s : ℕ) (A : (b : ℕ) → Op (spins S d b)) (z : ℂ) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ φ, Lev S d b 0 H s φ → ‖act (A b) φ - z • φ‖ < ε

/-- A vector near a line. -/
lemma near_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {φ φ' : E} (h1 : ‖φ‖ = 1) (h2 : ‖φ'‖ = 1) : ‖φ - (inner ℂ φ' φ : ℂ) • φ'‖ ^ 2 = 1 - ‖(inner ℂ φ φ' : ℂ)‖ ^ 2 := by
  have h3 : (inner ℂ (φ - (inner ℂ φ' φ : ℂ) • φ') ((inner ℂ φ' φ : ℂ) • φ') : ℂ) = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h2, inner_conj_symm]
    simp [mul_comm]
  have h4 := norm_add_sq (𝕜 := ℂ) (φ - (inner ℂ φ' φ : ℂ) • φ') ((inner ℂ φ' φ : ℂ) • φ')
  rw [h3, sub_add_cancel, h1, norm_smul, h2, norm_inner_symm φ' φ] at h4
  simp at h4
  linarith

/-- **A function of `D̂_k`.** -/
theorem fix_D (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (hH : H ∈ sectors S) (k : Fin 3)
    (hsame : ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ φ φ', Lev S d b 0 H s φ → Lev S d b k H s φ' → 1 - ε < ‖(inner ℂ φ φ' : ℂ)‖ ^ 2) {f : ℝ → ℂ} (hf : Continuous f) {K : ℝ} (hK : ∀ x, ‖f x‖ ≤ K) :
    Fix S d H s (fun b => matFun (opHat_herm S d b k) f) (f ((s + 1 : ℝ) ^ 2)) := by
  intro ε hε
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨C, hC, hC'⟩ := Ordered.cont_near hf hK ((s + 1 : ℝ) ^ 2) (ε := ε / 4) (by positivity)
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * K * δ ≤ ε / 4 := ⟨ε / (8 * (K + 1)), by positivity, by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩
  have h2 := Metric.tendsto_nhds.1 (hat_level hS hd hH k s) (ε / (4 * (C + 1))) (by positivity)
  filter_upwards [hsame (δ ^ 2) (by positivity), h2, sector_dim hd hH (s + 1)] with b b1 b2 b3 φ hφ
  obtain ⟨φs, -, hφs⟩ := exists_lev (S := S) (d := d) b k H
  obtain ⟨φ', hφ'⟩ : ∃ φ', Lev S d b k H s φ' := ⟨_, hφs ⟨s, b3⟩⟩
  have c1 := b1 φ φ' hφ hφ'
  have c2 := near_line hφ.2.1 hφ'.2.1
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = inner ℂ φ' φ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = φ - c • φ' := ⟨_, rfl⟩
  rw [← hc, ← hu] at c2
  have c3 : ‖u‖ ≤ δ := le_of_sq_le_sq (by linarith) hδ0.le
  have c4 : ‖c‖ ≤ 1 := by
    have := norm_inner_le_norm (𝕜 := ℂ) φ' φ
    rwa [hφ.2.1, hφ'.2.1, mul_one, ← hc] at this
  have c5 : ‖act (matFun (opHat_herm S d b k) f) φ' - f ((s + 1 : ℝ) ^ 2) • φ'‖ ≤ ε / 2 := by
    refine (Ordered.matFun_near (opHat_herm S d b k) (by positivity) hC hC' φ').trans ?_
    have e : act (opHat S d b k) φ' - (((s + 1 : ℝ) ^ 2 : ℝ) : ℂ) • φ' = ((bigL d b ^ 2 / (Real.pi ^ 2 * boxC d k H) * (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s - tau d k H) -
        (s + 1 : ℝ) ^ 2 : ℝ) : ℂ) • φ' := by
      rw [hat_sector k hH hφ'.1, hφ'.2.2, ← sub_smul, smul_smul, ← sub_smul]
      congr 1; push_cast; ring
    rw [e, norm_smul, hφ'.2.1, Complex.norm_real, mul_one, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
    have := mul_le_mul_of_nonneg_left b2.le hC
    have h5 : C * (ε / (4 * (C + 1))) ≤ ε / 4 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have c6 : φ = c • φ' + u := by rw [hu]; abel
  have c7 : act (matFun (opHat_herm S d b k) f) φ - f ((s + 1 : ℝ) ^ 2) • φ = c • (act (matFun (opHat_herm S d b k) f) φ' - f ((s + 1 : ℝ) ^ 2) • φ') + (act (matFun (opHat_herm S d b k) f) u - f ((s + 1 : ℝ) ^ 2) • u) := by
    have h8 : act (matFun (opHat_herm S d b k) f) (c • φ' + u) = c • act (matFun (opHat_herm S d b k) f) φ' + act (matFun (opHat_herm S d b k) f) u := by unfold act; rw [map_add, map_smul]
    rw [c6, h8, smul_sub, smul_add, smul_comm c]; abel
  rw [c7]
  have d1 : ‖c • (act (matFun (opHat_herm S d b k) f) φ' - f ((s + 1 : ℝ) ^ 2) • φ')‖ ≤ ε / 2 := by
    rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) c4).trans c5
  have d2 : ‖act (matFun (opHat_herm S d b k) f) u - f ((s + 1 : ℝ) ^ 2) • u‖ ≤ ε / 4 := by
    have h9 := Ordered.matFun_bound (opHat_herm S d b k) hK0 hK u
    have h10 : ‖f ((s + 1 : ℝ) ^ 2) • u‖ ≤ K * ‖u‖ := by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)
    have h11 := mul_le_mul_of_nonneg_left c3 hK0
    refine (norm_sub_le _ _).trans ?_
    linarith
  refine (norm_add_le _ _).trans_lt ?_
  linarith

/-- A function of `H`. -/
lemma fix_H (hH : H ∈ sectors S) (g : ℤ → ℂ) : Fix S d H s (fun b => ∑ H' ∈ sectors S, g H' • sector (spins S d b) H') (g H) := by
  intro ε hε
  refine .of_forall fun b φ hφ => ?_
  have h1 := (mem_sector.1 hφ.1).2
  have h2 : ∀ H', act (sector (spins S d b) H') φ = if H' = H then φ else 0 := fun H' => by
    have h2 : act (sector (spins S d b) H') (act (sector (spins S d b) H) φ) = act (sector (spins S d b) H' * sector (spins S d b) H) φ := (Word.act_mul _ _ _).symm
    rw [h1, Ordered.sector_mul] at h2
    rw [h2]
    split_ifs with h
    · rw [h, h1]
    · exact act_zero φ
  rw [Ordered.act_sumop, sum_eq_single_of_mem H hH fun H' _ hne => by rw [h2, ite_eq_right hne, smul_zero], h2, ite_eq_left rfl, sub_self, norm_zero]
  exact hε

lemma fix_mul {A B : (b : ℕ) → Op (spins S d b)} {z w : ℂ} (hA : Ordered.Tame S d A) (h1 : Fix S d H s A z) (h2 : Fix S d H s B w) : Fix S d H s (fun b => A b * B b) (z * w) := by
  obtain ⟨⟨K, hK, hb⟩, -⟩ := hA
  intro ε hε
  filter_upwards [h1 (ε / (2 * (‖w‖ + 1))) (by positivity), h2 (ε / (2 * (K + 1))) (by positivity)] with b b1 b2 φ hφ
  have e : act (A b * B b) φ - (z * w) • φ = act (A b) (act (B b) φ - w • φ) + w • (act (A b) φ - z • φ) := by
    have h3 : act (A b * B b) φ = act (A b) (act (B b) φ) := Word.act_mul _ _ _
    rw [h3, Ordered.act_sub, Ordered.act_smul, smul_sub, smul_smul, mul_comm w z]; abel
  rw [e]
  refine (norm_add_le _ _).trans_lt ?_
  have g1 := (hb b _).trans (mul_le_mul_of_nonneg_left (b2 φ hφ).le hK)
  have g2 := mul_le_mul_of_nonneg_left (b1 φ hφ).le (norm_nonneg w)
  rw [← norm_smul] at g2
  have g3 : K * (ε / (2 * (K + 1))) < ε / 2 := by rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have g4 : ‖w‖ * (ε / (2 * (‖w‖ + 1))) ≤ ε / 2 := by rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith [norm_nonneg w]
  linarith

lemma hat_comm (b : ℕ) (k : Fin 3) (H : ℤ) : Commute (opHat S d b k) (sector (spins S d b) H) := by
  unfold opHat
  refine Commute.sum_left _ _ _ fun H' _ => Commute.smul_left (Commute.mul_left ?_ ?_) _
  · exact (Ordered.opD_comm _ k H).sub_left ((Commute.one_left _).smul_left _)
  · change _ * _ = _ * _
    rw [Ordered.sector_mul, Ordered.sector_mul]
    by_cases h : H' = H
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma tame_meas {x : Meas} (hx : x.Allowed) : Ordered.Tame S d fun b => x.op S d b := by
  match x, hx with
  | .D k f, ⟨_, K, hK⟩ =>
    exact ⟨⟨K, (norm_nonneg _).trans (hK 0), fun b v => Ordered.matFun_bound _ ((norm_nonneg _).trans (hK 0)) hK v⟩, fun b H => matFun_commute _ (hat_comm b k H).eq f⟩
  | .H g, _ =>
    have h := Ordered.tame_factor (S := S) (d := d) (x := .H g) trivial
    exact h

lemma tame_word : ∀ w : List Meas, (∀ x ∈ w, x.Allowed) → Ordered.Tame S d fun b => (w.map (Meas.op S d b)).prod
  | [], _ => ⟨⟨1, zero_le_one, fun b v => by rw [one_mul]; exact (congrArg norm (Word.act_one v)).le⟩, fun b H => Commute.one_left _⟩
  | x :: w, h => by
    have := Ordered.tame_mul (tame_meas (S := S) (d := d) (h x (by simp))) (tame_word w fun y hy => h y (by simp [hy]))
    simpa only [List.map_cons, List.prod_cons] using this

/-- The scalars are bounded. -/
lemma val_bound : ∀ w : List Meas, (∀ x ∈ w, x.Allowed) → ∀ H, ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖(w.map (Meas.val H t)).prod‖ ≤ K
  | [], _, _ => ⟨1, zero_le_one, fun t => by simp⟩
  | x :: w, h, H => by
    obtain ⟨K, hK, h1⟩ := val_bound w (fun y hy => h y (by simp [hy])) H
    obtain ⟨K', hK', h2⟩ : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ t, ‖x.val H t‖ ≤ K' := by
      match x, h x (by simp) with
      | .D k f, ⟨_, K', hK'⟩ => exact ⟨K', (norm_nonneg _).trans (hK' 0), fun t => hK' t⟩
      | .H g, _ => exact ⟨‖g H‖, norm_nonneg _, fun t => le_rfl⟩
    refine ⟨K' * K, by positivity, fun t => ?_⟩
    rw [List.map_cons, List.prod_cons, norm_mul]
    exact mul_le_mul (h2 t) (h1 t) (norm_nonneg _) hK'

/-- **An ordered product on an eigenvector.** -/
theorem fix_word (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (hH : H ∈ sectors S)
    (hsame : ∀ k : Fin 3, ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ φ φ', Lev S d b 0 H s φ → Lev S d b k H s φ' → 1 - ε < ‖(inner ℂ φ φ' : ℂ)‖ ^ 2) :
    ∀ w : List Meas, (∀ x ∈ w, x.Allowed) → Fix S d H s (fun b => (w.map (Meas.op S d b)).prod) (w.map (Meas.val H ((s + 1 : ℝ) ^ 2))).prod
  | [], _ => fun ε hε => .of_forall fun b φ _ => by
    have : act (1 : Op (spins S d b)) φ = φ := Word.act_one φ
    change ‖act (1 : Op (spins S d b)) φ - (1 : ℂ) • φ‖ < ε
    rw [this, one_smul, sub_self, norm_zero]; exact hε
  | x :: w, h => by
    have h1 : Fix S d H s (fun b => x.op S d b) (x.val H ((s + 1 : ℝ) ^ 2)) := by
      match x, h x (by simp) with
      | .D k f, ⟨hf, K, hK⟩ => exact fix_D hS hd hH k (hsame k) hf hK
      | .H g, _ => exact fix_H hH g
    have := fix_mul (tame_meas (h x (by simp))) h1 (fix_word hS hd hH hsame w fun y hy => h y (by simp [hy]))
    simpa only [List.map_cons, List.prod_cons] using this

end PairingMeasurements.JointP

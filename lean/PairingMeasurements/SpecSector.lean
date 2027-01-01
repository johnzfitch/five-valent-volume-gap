/-
All data of a sector for large spins: the matrix in coordinates, the second basis, the constants, and the control of the right end.
-/
import PairingMeasurements.SpecTail

namespace PairingMeasurements.Spec

open Finset Module Radial SectorDat SectorRow Wave PairingMeasurements.Frame ThreePairings VolumeGap Form Filter Topology Matrix

lemma ex_add {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) (i : ℕ) : ex (x + y) i = ex x i + ex y i := by
  unfold ex; split_ifs
  · rfl
  · rw [add_zero]

lemma ex_smul {n : ℕ} (a : ℂ) (x : EuclideanSpace ℂ (Fin n)) (i : ℕ) : ex (a • x) i = a * ex x i := by
  unfold ex; split_ifs
  · rfl
  · rw [mul_zero]

/-- The data of a sector. -/
structure Sec (al be Δ C₀ Ct : ℝ) (D D' : Dat) (P P' : ℕ → ℕ → ℝ) (L : ℝ) : Prop where
  par : Par al be Δ D
  two : Two D D' P P'
  hL : |L - Real.log D.n| ≤ C₀ / D.n
  tail : Tail D P L Ct ⌊L⌋₊

lemma bigL_near (d : Fin 4 → ℕ) {b : ℕ} (hb : 1 ≤ b) : |bigL d b - Real.log b| ≤ (1 + (d 0 + d 1 + d 2 + d 3 : ℕ) : ℝ) / b := by
  have h1 := HalfStrip.Op.secondSmallest_mem (b + d 0) (b + d 1) (b + d 2) (b + d 3)
  have h2 : (b : ℝ) ≤ HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) := by exact_mod_cast (by omega : b ≤ _)
  have h3 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h4 : (HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) : ℝ) ≤ (b + (d 0 + d 1 + d 2 + d 3) : ℕ) := by exact_mod_cast (by omega : _ ≤ _)
  unfold bigL bigM
  refine (log_ratio (by linarith) (by linarith)).trans ?_
  rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  push_cast at h4 ⊢; linarith

theorem exists_sec {S : ℕ} {d : Fin 4 → ℕ} {H : ℤ} (hev : Even (S + d 0 + d 1 + d 2 + d 3)) (hH : H ∈ sectors S) :
    ∃ al be Δ C₀ Ct : ℝ, |be| ≤ al ∧ 0 ≤ Δ ∧ 0 ≤ C₀ ∧ 0 ≤ Ct ∧ (al - be + 1) / 2 = qh d 0 H ∧ ∀ n₀ : ℕ, ∀ᶠ b : ℕ in atTop, ∃ (D D' : Dat) (P P' : ℕ → ℕ → ℝ) (Ξ : EuclideanSpace ℂ (Fin D.n) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S d b))),
      Sec al be Δ C₀ Ct D D' P P' (bigL d b) ∧ n₀ ≤ D.n ∧ Iso (opT D P (bigL d b)) (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) Ξ := by
  obtain ⟨cA, cC, s, hc⟩ := consts d H
  obtain ⟨Ct, hCt, ht⟩ := exists_tail S d
  let u : ℝ := (d 0 : ℝ) - d 1
  let v : ℝ := (d 3 : ℝ) + H - d 2
  let al := max |u| |v| / 2
  let be := al - |u - v| / 2
  let c := cA - al
  let D₁ : ℝ := 1 + (d 0 + d 1 + d 2 + d 3 : ℕ)
  have hH' : ∃ u ≤ S, H = 2 * (u : ℤ) - S := by
    unfold sectors at hH
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hH
    exact ⟨u, by have := mem_range.1 hu; omega, rfl⟩
  -- the parameters of a model
  have par : ∀ b (m : Model S d b H), Par al be (cC - cA) (dat _ _ _ _ m.F) ∧ ((dat _ _ _ _ m.F).n : ℝ) = b + c ∧ (al - be + 1) / 2 = qh d 0 H := fun b m => by
    have hy : ((yy d b H : ℕ) : ℝ) = b + d 3 + H := by exact_mod_cast m.hy
    have e3 : ((b + d 0 : ℕ) : ℝ) - ((b + d 1 : ℕ) : ℝ) = u := by push_cast; simp only [u]; ring
    have e4 : ((yy d b H : ℕ) : ℝ) - ((b + d 2 : ℕ) : ℝ) = v := by rw [hy]; push_cast; simp only [v]; ring
    have h1 := be_eq m.F
    have h2 : (dat _ _ _ _ m.F).al = al := by
      change max |_| |_| / 2 = _
      rw [e3, e4]
    rw [e3, e4] at h1
    obtain ⟨c1, c2, -⟩ := hc S b m
    have h3 : (dat _ _ _ _ m.F).be = be := by rw [h2] at h1; simp only [be]; linarith
    refine ⟨⟨h2, h3, by rw [c1, c2]; ring⟩, ?_, by rw [← qh_eq m, h2, h3]⟩
    unfold Dat.A at c1
    rw [h2] at c1; simp only [c]; linarith
  obtain ⟨m₀⟩ := exists_model hev hH' (b := S + d 0 + d 1 + d 2 + d 3) le_rfl
  obtain ⟨q1, -, q3⟩ := par _ m₀
  have hD₁ : 0 ≤ D₁ := by positivity
  refine ⟨al, be, cC - cA, 2 * (D₁ + 2 * |c|), Ct, q1.abs_le, q1.nonneg, by positivity, hCt, q3, fun n₀ => ?_⟩
  obtain ⟨b₁, hb₁⟩ := exists_nat_gt (2 * |c| + 2 + n₀)
  filter_upwards [eventually_ge_atTop (max b₁ (S + d 0 + d 1 + d 2 + d 3))] with b hb
  have hb1 : (b₁ : ℝ) ≤ b := by exact_mod_cast (le_max_left _ _).trans hb
  obtain ⟨m⟩ := exists_model hev hH' ((le_max_right _ _).trans hb)
  obtain ⟨p1, p2, -⟩ := par b m
  obtain ⟨P, P', t1, t2⟩ := Phys.two m
  set D := dat _ _ _ _ m.F with hD
  have hn0 : (0 : ℝ) ≤ n₀ := n₀.cast_nonneg
  have hc1 := neg_abs_le c
  have hc2 := le_abs_self c
  have hc0 := abs_nonneg c
  have hbp : (0 : ℝ) < b := by linarith
  have hnp : (0 : ℝ) < D.n := by rw [p2]; linarith
  let Ξ : EuclideanSpace ℂ (Fin D.n) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S d b)) :=
    { toFun := fun x => vec D m.e (ex x)
      map_add' := fun x y => WithLp.ofLp_injective 2 (by
        change ∑ i ∈ range D.n, ex (x + y) i • m.e i = ∑ i ∈ range D.n, ex x i • m.e i + ∑ i ∈ range D.n, ex y i • m.e i
        rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by rw [ex_add, add_smul])
      map_smul' := fun a x => WithLp.ofLp_injective 2 (by
        change ∑ i ∈ range D.n, ex (a • x) i • m.e i = a • ∑ i ∈ range D.n, ex x i • m.e i
        rw [smul_sum]; exact sum_congr rfl fun i _ => by rw [ex_smul, smul_smul]) }
  have hΞ : ∀ x, Ξ x = vec D m.e (ex x) := fun _ => rfl
  have hco : ∀ x, ∀ i < D.n, co m.e (Ξ x) i = ex x i := fun x i hi => co_vec m.he _ hi
  have hmem : ∀ x, Ξ x ∈ secSp (spins S d b) (yy d b H) := fun x => vec_mem m.he _
  have hnorm : ∀ x, ‖Ξ x‖ ^ 2 = ‖x‖ ^ 2 := fun x => by
    rw [norm_co m.he (hmem x), ← nsq_ex]; exact sum_congr rfl fun i hi => by rw [hco x i (mem_range.1 hi)]
  refine ⟨D, _, P, P', Ξ, ⟨p1, t1, ?_, ht b H m P t2⟩, ?_, ⟨fun x => ?_, fun x => by rw [sectorSpace_eq m]; exact hmem x, fun x hx => ?_, fun x => ?_⟩⟩
  · have h1 := bigL_near d (b := b) (by exact_mod_cast (by linarith : (1 : ℝ) ≤ b))
    have h2 := log_ratio hbp hnp
    have h3 : |(b : ℝ) - D.n| / min (b : ℝ) D.n ≤ 2 * |c| / b := by
      rw [p2, show (b : ℝ) - (b + c) = -c by ring, abs_neg, div_le_div_iff₀ (by rw [← p2]; exact lt_min hbp hnp) hbp]
      have : (b : ℝ) / 2 ≤ min (b : ℝ) (b + c) := le_min (by linarith) (by linarith)
      nlinarith
    have h4 : |bigL d b - Real.log D.n| ≤ (D₁ + 2 * |c|) / b := by
      have := abs_add_le (bigL d b - Real.log b) (Real.log b - Real.log D.n)
      rw [sub_add_sub_cancel] at this
      rw [add_div]; exact this.trans (add_le_add h1 (h2.trans h3))
    refine h4.trans ?_
    rw [div_le_div_iff₀ hbp hnp, p2]
    have : 0 ≤ D₁ + 2 * |c| := by positivity
    nlinarith
  · have : (n₀ : ℝ) ≤ D.n := by rw [p2]; linarith
    exact_mod_cast this
  · exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hnorm x)
  · rw [sectorSpace_eq m] at hx
    refine ⟨WithLp.toLp 2 fun i : Fin D.n => co m.e x i, ?_⟩
    refine Eq.trans ?_ (vec_co m.he hx)
    rw [hΞ]
    unfold SectorRow.vec; congr 1
    refine sum_congr rfl fun i hi => ?_
    have : ex (WithLp.toLp 2 fun i : Fin D.n => co m.e x i) i = co m.e x i := by unfold ex; rw [dite_eq_left (mem_range.1 hi)]
    rw [this]
  · rw [opT_form]
    change (inner ℂ (Ξ x) (act (opD (spins S d b) (bigL d b) 0) (Ξ x))).re = _
    rw [opD_form, (t2 _ (hmem x) _).1, (t2 _ (hmem x) _).2, hnorm, ← nsq_ex]
    unfold En
    congr 2
    · exact sum_congr rfl fun i hi => by rw [hco x i (mem_range.1 hi)]
    · refine sum_congr rfl fun κ _ => ?_
      have : tr D P (co m.e (Ξ x)) κ = tv D P (ex x) κ := sum_congr rfl fun i hi => by rw [hco x i (mem_range.1 hi)]; rfl
      rw [this]

end PairingMeasurements.Spec

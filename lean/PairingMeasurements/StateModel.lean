/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the data of a sector for the vertex (`model_par`, `model_pair`), and the family of vertices (`fam_spins`).
-/
import PairingMeasurements.StateNear
import PairingMeasurements.StateCross
import PairingMeasurements.SpecSector

namespace PairingMeasurements.StateSite

open Matrix Finset Module VolumeGap ConservedQuantity ThreePairings SectorRow Radial SectorDat Wave Filter PairingMeasurements.State PairingMeasurements.Spec

/-- The parameters of the data of a sector do not depend on `b`. -/
theorem model_par {S : ℕ} {d : Fin 4 → ℕ} (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) : ∃ al be Δ C₀ : ℝ, |be| ≤ al ∧ 0 ≤ Δ ∧ 0 ≤ C₀ ∧ (al - be + 1) / 2 = qh d 0 H ∧
    ∀ n₀ : ℕ, ∀ᶠ b : ℕ in atTop, Nonempty (Model S d b H) ∧ ∀ m : Model S d b H, Par al be Δ (dat _ _ _ _ m.F) ∧ n₀ ≤ (dat _ _ _ _ m.F).n ∧
      |bigL d b - Real.log (dat _ _ _ _ m.F).n| ≤ C₀ / (dat _ _ _ _ m.F).n ∧ ((dat _ _ _ _ m.F).n : ℝ) ≤ 2 * b ∧ (b : ℝ) ≤ 2 * (dat _ _ _ _ m.F).n := by
  obtain ⟨cA, cC, s, hc⟩ := consts d H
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
  refine ⟨al, be, cC - cA, 2 * (D₁ + 2 * |c|), q1.abs_le, q1.nonneg, by positivity, q3, fun n₀ => ?_⟩
  obtain ⟨b₁, hb₁⟩ := exists_nat_gt (2 * |c| + 2 + n₀)
  filter_upwards [eventually_ge_atTop (max b₁ (S + d 0 + d 1 + d 2 + d 3))] with b hb
  refine ⟨exists_model hev hH' ((le_max_right _ _).trans hb), fun m => ?_⟩
  have hb1 : (b₁ : ℝ) ≤ b := by exact_mod_cast (le_max_left _ _).trans hb
  obtain ⟨p1, p2, -⟩ := par b m
  set D := dat _ _ _ _ m.F with hD
  have hn0 : (0 : ℝ) ≤ n₀ := n₀.cast_nonneg
  have hc1 := neg_abs_le c
  have hc2 := le_abs_self c
  have hc0 := abs_nonneg c
  have hbp : (0 : ℝ) < b := by linarith
  have hnp : (0 : ℝ) < D.n := by rw [p2]; linarith
  refine ⟨p1, by exact_mod_cast (show (n₀ : ℝ) ≤ D.n by rw [p2]; linarith), ?_, by rw [p2]; linarith, by rw [p2]; linarith⟩
  have h1 := bigL_near d (b := b) (by exact_mod_cast (by linarith : (1 : ℝ) ≤ b))
  have h2 := PairingMeasurements.Frame.log_ratio hbp hnp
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

theorem model_pair {S : ℕ} {d : Fin 4 → ℕ} {b : ℕ} {H : ℤ} (m : Model S d b H) : ∃ P P' : ℕ → ℕ → ℝ, Pair (spins S d b) (yy d b H) 1 2 2 3 (dat _ _ _ _ m.F) (dat _ _ _ _ m.F') P P' m.e := by
  obtain ⟨P, P', h, -⟩ := Phys.two m
  refine ⟨P, P', m.he, h, fun v hv => ?_, by decide, by decide⟩
  rw [← vec_co m.hf hv, act_vec (pairCas _ 2 3) (co m.f v) (fun i => (((dat _ _ _ _ m.F').ell i * ((dat _ _ _ _ m.F').ell i + 1) : ℝ) : ℂ)) fun i hi => m.hf.diag i hi]
  exact vec_mem m.hf _

/-- The vertices with the fixed differences `d`. -/
theorem fam_spins (S : ℕ) (d : Fin 4 → ℕ) {b : ℕ} (hb : 8 * (2 + (d 0 + d 1 + d 2 + d 3)) ≤ b) : Fam (spins S d b) S (1 + (d 0 + d 1 + d 2 + d 3 : ℕ)) (bigM d b) ∧ (b : ℝ) ≤ bigM d b ∧ bigM d b ≤ 2 * b := by
  have h1 := HalfStrip.Op.secondSmallest_mem (b + d 0) (b + d 1) (b + d 2) (b + d 3)
  have hb' : (8 * (2 + ((d 0 : ℝ) + d 1 + d 2 + d 3))) ≤ b := by exact_mod_cast hb
  have h2 : (b : ℝ) ≤ HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) := by exact_mod_cast (by omega : b ≤ _)
  have h4 : (HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) : ℝ) ≤ (b + (d 0 + d 1 + d 2 + d 3) : ℕ) := by exact_mod_cast (by omega : _ ≤ _)
  push_cast at h4
  have g0 := (d 0).cast_nonneg (α := ℝ); have g1 := (d 1).cast_nonneg (α := ℝ); have g2 := (d 2).cast_nonneg (α := ℝ); have g3 := (d 3).cast_nonneg (α := ℝ)
  have h5 : (b : ℝ) + 1 ≤ bigM d b := by unfold bigM; linarith
  have h6 : bigM d b ≤ b + (d 0 + d 1 + d 2 + d 3) + 1 := by unfold bigM; linarith
  refine ⟨⟨rfl, fun i hi => ?_, by push_cast; linarith, by positivity⟩, by linarith, by linarith⟩
  have h7 : ∀ j : Fin 4, |((b + d j : ℕ) : ℝ) - bigM d b| ≤ 1 + (d 0 + d 1 + d 2 + d 3 : ℕ) := fun j => by
    have : (d j : ℝ) ≤ d 0 + d 1 + d 2 + d 3 ∧ (0 : ℝ) ≤ d j := ⟨by fin_cases j <;> simp <;> linarith, (d j).cast_nonneg⟩
    push_cast; rw [abs_le]; constructor <;> linarith [this.1, this.2]
  fin_cases i
  · exact absurd rfl hi
  · exact h7 0
  · exact h7 1
  · exact h7 2
  · exact h7 3

end PairingMeasurements.StateSite

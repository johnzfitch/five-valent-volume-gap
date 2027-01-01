/-
For the main theorems of "Six Coefficients of One Level" (`waves/six.tex`) and "Hearing the Four Outer Spins" (`phase/inverse.tex`): the numbering of
the records, the pattern of the reflected spins, and the two ends for a reflected pattern.
-/
import SixCoefficients.MainLevel
import HearingSpins.Phases
import FreeEnd.RulesFirst

namespace SixCoefficients.MainShape

open HalfStrip FixedDifferences FreeEnd PhaseRule PhaseRule.Rule HearingSpins Set Filter Topology
open SixCoefficients.MainLevel (Close)

variable {m dn : ℕ} {lam : ℤ}

/-- A numbering of the records in the eventual order of the approximate levels. -/
structure Numbering (m dn : ℕ) (lam : ℤ) (e : ℕ → {q // IsRecord dn q}) : Prop where
  bij : Function.Bijective e
  mono : Monotone fun i => beta m dn lam (e i)
  sep : ∀ i j, i < j → Sep (approx m dn lam) (e i : ℕ × ℕ) (e j)
  close : ∀ i, Close m dn lam (e i) fun c => sigma m (dn / 2) lam (Even dn) c i
  simple : ∀ i, ∀ᶠ c in 𝓝[>] (0 : ℝ), sigma m (dn / 2) lam (Even dn) c i < sigma m (dn / 2) lam (Even dn) c (i + 1)

theorem exists_numbering (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) : ∃ e, Numbering m dn lam e := by
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_levels hpar hmn
  exact ⟨e, h1, h2, h3, fun i => (h4 i).1, fun i => (h4 i).2⟩

theorem Numbering.spin {e : ℕ → {q // IsRecord dn q}} (he : Numbering m dn lam e) {o : Fin 4 → ℕ} (π : Equiv.Perm (Fin 4))
    (h : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3))) (i : ℕ) : Close m dn lam (e i) fun c => spinSigma o c i := by
  obtain ⟨N, C, h1⟩ := he.close i
  refine ⟨N, C, ?_⟩
  filter_upwards [h1, self_mem_nhdsWithin] with c h2 hc
  rwa [spinSigma_eq π h hc]

/-- The levels are eventually ordered by their index. -/
theorem Numbering.lt {e : ℕ → {q // IsRecord dn q}} (he : Numbering m dn lam e) {i j : ℕ} (hij : i < j) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), sigma m (dn / 2) lam (Even dn) c i < sigma m (dn / 2) lam (Even dn) c j := by
  induction j, hij using Nat.le_induction with
  | base => exact he.simple i
  | succ j _ ih =>
    filter_upwards [ih, he.simple j] with c h1 h2 using h1.trans h2

/-- Two numberings of the same records with the same order agree. -/
theorem numbering_unique {m' : ℕ} {lam' : ℤ} {e e' : ℕ → {q // IsRecord dn q}} (he : Numbering m dn lam e) (he' : Numbering m' dn lam' e')
    (h : ∀ L, ∀ q, IsRecord dn q → approx m' dn lam' L q = approx m dn lam L q) : e = e' := by
  choose f hf using fun i => he'.bij.2 (e i)
  have hmono : StrictMono f := fun i j hij => by
    by_contra hcon
    rcases (not_lt.1 hcon).lt_or_eq with h1 | h1
    · obtain ⟨n, a, ha, h2⟩ := he'.sep _ _ h1
      obtain ⟨L, h3, h4, h5⟩ := ((he.sep i j hij).lt.and (h2.and (eventually_gt_atTop 0))).exists
      rw [hf, hf, h L _ (e i).2, h L _ (e j).2] at h4
      have : 0 < a / L ^ n := by positivity
      linarith
    · have h2 := he.bij.1 ((hf i).symm.trans ((congrArg e' h1.symm).trans (hf j)))
      omega
  have hsurj : Function.Surjective f := fun k => by
    obtain ⟨i, hi⟩ := he.bij.2 (e' k)
    exact ⟨i, he'.bij.1 ((hf i).trans hi)⟩
  have hid : ∀ i, f i = i := by
    have h1 : range f = range (id : ℕ → ℕ) := by rw [hsurj.range_eq, range_id]
    exact fun i => congrFun ((hmono.range_inj_of_wellFoundedLT strictMono_id).1 h1) i
  funext i
  rw [← hf i, hid i]

/-! ### Shapes and patterns -/

theorem halfOdd_iff {o : Fin 4 → ℕ} (π : Equiv.Perm (Fin 4)) (h : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3))) : HalfOdd o ↔ Odd dn := by
  obtain ⟨h1, h2, -⟩ := h
  rw [HalfOdd, ← Equiv.sum_comp π, Fin.sum_univ_four, Nat.odd_iff]
  rcases abs_choice ((o (π 0) : ℤ) - o (π 1)) with h | h <;> rcases abs_choice ((o (π 2) : ℤ) - o (π 3)) with h' | h' <;> omega

/-- The reflected spins have the pattern with `-λ`. -/
theorem pattern_reflected {o o' : Fin 4 → ℕ} (hr : ReflectedShape o o') (π : Equiv.Perm (Fin 4))
    (h : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3))) :
    ∃ π' : Equiv.Perm (Fin 4), HasPattern m dn (-lam) (o' (π' 0)) (o' (π' 1)) (o' (π' 2)) (o' (π' 3)) := by
  obtain ⟨C, π₀, h0⟩ := hr
  refine ⟨π.trans π₀.symm, ?_⟩
  have h1 : ∀ j, (o (π j) : ℤ) = C - o' ((π.trans π₀.symm) j) := fun j => by
    rw [← h0, Equiv.trans_apply, Equiv.apply_symm_apply]
  obtain ⟨h2, h3, h4⟩ := h
  rw [h1, h1] at h2 h3
  rw [h1, h1, h1, h1] at h4
  refine ⟨?_, ?_, ?_⟩
  · rw [← h2, abs_sub_comm]; congr 1; ring
  · rw [← h3, abs_sub_comm]; congr 1; ring
  · rw [← h4]; ring

theorem pattern_same {o o' : Fin 4 → ℕ} (hr : SameShape o o') (π : Equiv.Perm (Fin 4))
    (h : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3))) :
    ∃ π' : Equiv.Perm (Fin 4), HasPattern m dn lam (o' (π' 0)) (o' (π' 1)) (o' (π' 2)) (o' (π' 3)) := by
  obtain ⟨t, π₀, h0⟩ := hr
  refine ⟨π.trans π₀.symm, ?_⟩
  have h1 : ∀ j, (o (π j) : ℤ) = o' ((π.trans π₀.symm) j) + t := fun j => by
    rw [← h0, Equiv.trans_apply, Equiv.apply_symm_apply]
  obtain ⟨h2, h3, h4⟩ := h
  rw [h1, h1] at h2 h3
  rw [h1, h1, h1, h1] at h4
  refine ⟨?_, ?_, ?_⟩
  · rw [← h2]; congr 1; ring
  · rw [← h3]; congr 1; ring
  · rw [← h4]; ring

/-- The two lists of differences agree. -/
theorem diffs_iff {m' dn' : ℕ} {lam' : ℤ} (h : Finset.univ.val.map (twoD m dn lam) = Finset.univ.val.map (twoD m' dn' lam')) :
    diffs m dn lam = diffs m' dn' lam' := h

theorem shape_cases {m' dn' : ℕ} {lam' : ℤ} {o o' : Fin 4 → ℕ} (π π' : Equiv.Perm (Fin 4)) (h : HasPattern m dn lam (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)))
    (h' : HasPattern m' dn' lam' (o' (π' 0)) (o' (π' 1)) (o' (π' 2)) (o' (π' 3))) (hd : diffs m dn lam = diffs m' dn' lam') :
    SameShape o o' ∨ ReflectedShape o o' := by
  have e1 : ∀ r, o (π (π.symm r)) = o r := fun r => by rw [Equiv.apply_symm_apply]
  have key := shape_of_diffs (o := o ∘ π) (o' := o' ∘ π') h h' hd
  rcases key with ⟨t, τ, hτ⟩ | ⟨C, τ, hτ⟩
  · refine Or.inl ⟨t, (π'.symm.trans τ).trans π, fun r => ?_⟩
    have := hτ (π'.symm r)
    simpa using this
  · refine Or.inr ⟨C, (π'.symm.trans τ).trans π, fun r => ?_⟩
    have := hτ (π'.symm r)
    simpa using this

/-! ### Reflection for integral common spin -/

theorem rightFree_neg_even (hl : lam % 2 = 0) (R : ℕ) : rightFree (-lam) R ↔ rightFree lam R := by
  rw [rightFree, rightFree, ite_eq_right (by omega), ite_eq_right (by omega), abs_neg]

theorem rightFree_neg_odd (hl : lam % 2 = 1) {R : ℕ} (hR : R % 2 = 1) : rightFree (-lam) R ↔ ¬rightFree lam R := by
  rw [rightFree, rightFree, ite_eq_left (by omega), ite_eq_left hl]
  obtain ⟨l, rfl⟩ : ∃ l, R = 2 * l + 1 := ⟨R / 2, by omega⟩
  have key : ∀ k : ℤ, (∃ l' : ℕ, 2 * l + 1 = 2 * l' + 1 ∧ ((l' : ℤ) < k ∨ (|k| ≤ (l' : ℤ) ∧ ((l' : ℤ) - k) % 2 = 0))) ↔
      ((l : ℤ) < k ∨ (|k| ≤ (l : ℤ) ∧ ((l : ℤ) - k) % 2 = 0)) := fun k =>
    ⟨fun ⟨l', h1, h2⟩ => by obtain rfl : l = l' := by omega
                            exact h2, fun h => ⟨l, rfl, h⟩⟩
  rw [key, key]
  rcases abs_choice ((-lam - 1) / 2) with h | h <;> rcases abs_choice ((lam - 1) / 2) with h' | h' <;>
    have := abs_nonneg ((-lam - 1) / 2) <;> have := abs_nonneg ((lam - 1) / 2) <;> omega

theorem delta_neg_even (hl : lam % 2 = 0) (R : ℕ) : delta m dn (-lam) R = delta m dn lam R := by
  unfold delta
  rw [rightFree_neg_even hl]

theorem delta_neg_odd (hl : lam % 2 = 1) {R : ℕ} (hR : R % 2 = 1) : delta m dn (-lam) R ≠ delta m dn lam R := by
  unfold delta
  rw [rightFree_neg_odd hl hR]
  by_cases h1 : leftFree m dn R <;> by_cases h2 : rightFree lam R <;> simp [h1, h2, Xor]

/-- The phase does not change if `λ` changes its sign. -/
theorem phase_neg (hpar : (lam - dn) % 2 = 0) {R : ℕ} (hR0 : 0 < R) (hR : R % 2 = dn % 2) {p : ℝ} (hp : 0 ≤ p) :
    phase (triple m dn (-lam)) (R / 2) p = phase (triple m dn lam) (R / 2) p := by
  have _ := hR0
  unfold phase
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
  rw [uIoc_of_le hp] at hx
  rw [Slope.phaseDeriv_eq_holo (by omega) hR hx.1, Slope.phaseDeriv_eq_holo hpar hR hx.1]
  have e : (fun i => (Slope.signedD m dn (-lam) i).natAbs) = fun i => (Slope.signedD m dn lam i).natAbs := by
    rw [Corr.twoD_eq, Corr.twoD_eq, twoD, twoD, Int.natAbs_neg]
  rw [e]

theorem isApprox_neg (hpar : (lam - dn) % 2 = 0) (hdn : Even dn) (L : ℝ) {q : ℕ × ℕ} (hq : IsRecord dn q) (y : ℝ) :
    IsApprox m dn (-lam) L q y ↔ IsApprox m dn lam L q y := by
  have hd := Nat.even_iff.1 hdn
  unfold IsApprox
  refine exists_congr fun p => and_congr_right fun hp => ?_
  rw [phase_neg hpar hq.1 hq.2 hp.1.le, delta_neg_even (by omega)]

theorem approx_neg (hpar : (lam - dn) % 2 = 0) (hdn : Even dn) (L : ℝ) {q : ℕ × ℕ} (hq : IsRecord dn q) :
    approx m dn (-lam) L q = approx m dn lam L q := by
  have h : IsApprox m dn (-lam) L q = IsApprox m dn lam L q := funext fun y => propext (isApprox_neg hpar hdn L hq y)
  unfold approx
  rw [h]

/-- A record is determined by its frequency and its `β`, for equal `δ`; in general also `δ` is. -/
theorem index_eq {m' dn' : ℕ} {lam' : ℤ} {q q' : ℕ × ℕ} (hq : 0 < q.1) (hR : q.1 = q'.1) (h : beta m dn lam q = beta m' dn' lam' q') :
    q = q' ∧ delta m dn lam q.1 = delta m' dn' lam' q'.1 := by
  rw [beta, beta, ← hR] at h
  have h1 : (0 : ℝ) < Real.pi * q.1 := mul_pos Real.pi_pos (by exact_mod_cast hq)
  have h2 := mul_left_cancel₀ h1.ne' h
  have h3 : 2 * q.2 + delta m' dn' lam' q.1 = 2 * q'.2 + delta m dn lam q.1 := by
    have : (2 * q.2 + delta m' dn' lam' q.1 : ℝ) = 2 * q'.2 + delta m dn lam q.1 := by linarith
    exact_mod_cast this
  have h4 : delta m dn lam q.1 ≤ 1 := by unfold delta; split_ifs <;> simp
  have h5 : delta m' dn' lam' q.1 ≤ 1 := by unfold delta; split_ifs <;> simp
  rw [← hR]
  exact ⟨Prod.ext hR (by omega), by omega⟩

end SixCoefficients.MainShape

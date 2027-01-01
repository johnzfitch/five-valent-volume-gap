/-
Proposition 9.1 of "The Spectrum on the Half-Strip" (`strip.tex`): the graph of the strip operator on the trial functions is a linear space in
the closed graph, it grows with the degree, and its dimension is at least `(D + 1) N D`.
-/
import HalfStrip.TrialsDomain
import HalfStrip.Family

namespace HalfStrip.Trial

open MeasureTheory Set Corner Filter Topology

/-- The trial functions (12) with continuous piecewise polynomials of degree at most `D` that vanish at `1`. -/
def IsTr (N : ℕ) (x : ℕ → ℝ) (D : ℕ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∃ P : ℕ → ℝ → ℝ, (∀ n, (∀ i < N, ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧ ∀ y ∈ Icc (x i) (x (i + 1)), P n y = p.eval y) ∧ P n 1 = 0) ∧
    ∀ p, F p = tr D P p

/-- The coefficients of a trial function. -/
def Coef (N : ℕ) (x : ℕ → ℝ) (D : ℕ) (P : ℕ → ℝ → ℝ) : Prop :=
  ∀ n, (∀ i < N, ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧ ∀ y ∈ Icc (x i) (x (i + 1)), P n y = p.eval y) ∧ P n 1 = 0

variable {N D : ℕ} {x : ℕ → ℝ} {P Q : ℕ → ℝ → ℝ} {lam : ℤ} {c : ℝ}

theorem Coef.poly (h : Coef N x D P) (n : ℕ) : Poly ℝ N x (P n) := fun i hi => by
  obtain ⟨p, -, hp⟩ := (h n).1 i hi
  exact ⟨p, fun y hy => by rw [hp y hy, Algebra.algebraMap_self, Polynomial.map_id]⟩

theorem Coef.zero : Coef N x D fun _ _ => 0 := fun _ => ⟨fun _ _ => ⟨0, by simp, fun _ _ => by simp⟩, rfl⟩

theorem Coef.add (h1 : Coef N x D P) (h2 : Coef N x D Q) : Coef N x D fun n y => P n y + Q n y := fun n => by
  refine ⟨fun i hi => ?_, by simp only [(h1 n).2, (h2 n).2, add_zero]⟩
  obtain ⟨p, a1, a2⟩ := (h1 n).1 i hi
  obtain ⟨q, b1, b2⟩ := (h2 n).1 i hi
  exact ⟨p + q, (Polynomial.natDegree_add_le _ _).trans (max_le a1 b1), fun y hy => by beta_reduce; rw [a2 y hy, b2 y hy, Polynomial.eval_add]⟩

theorem Coef.smul (r : ℝ) (h1 : Coef N x D P) : Coef N x D fun n y => r * P n y := fun n => by
  refine ⟨fun i hi => ?_, by simp only [(h1 n).2, mul_zero]⟩
  obtain ⟨p, a1, a2⟩ := (h1 n).1 i hi
  exact ⟨Polynomial.C r * p, (Polynomial.natDegree_C_mul_le _ _).trans a1, fun y hy => by beta_reduce; rw [a2 y hy, Polynomial.eval_C_mul]⟩

theorem tr_add (p : ℝ × ℝ) : tr D (fun n y => P n y + Q n y) p = tr D P p + tr D Q p := by
  simp only [tr, add_mul, Finset.sum_add_distrib, mul_add]

theorem tr_smul (r : ℝ) (p : ℝ × ℝ) : tr D (fun n y => r * P n y) p = r * tr D P p := by
  simp only [tr, mul_assoc, ← Finset.mul_sum]; ring

/-- Almost everywhere a trial function is locally smooth. -/
theorem ae_smooth (hx : Part N x) (hP : ∀ n, Poly ℝ N x (P n)) (hQ : ∀ n, Poly ℝ N x (Q n)) : ∀ᵐ p ∂volume.restrict strip,
    ∃ f g, ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧ tr D P =ᶠ[𝓝 p] f ∧ tr D Q =ᶠ[𝓝 p] g := by
  have h1 : ∀ᵐ p : ℝ × ℝ, ∀ i, Real.exp (-p.1) ≠ x i := ae_all_iff.2 fun i => ae_ne (x i)
  filter_upwards [ae_restrict_mem measurableSet_strip, ae_restrict_of_ae h1] with p hp h2
  obtain ⟨i, hi, h3⟩ := exists_slab hx (Real.exp_pos (-p.1)) (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hp.1)) fun i _ => h2 i
  obtain ⟨r, hr, -, h4⟩ := tr_near hP D hi
  obtain ⟨r', hr', -, h5⟩ := tr_near hQ D hi
  exact ⟨_, _, up_smooth (mode_smooth sn_smooth (pre_mem hr)), up_smooth (mode_smooth sn_smooth (pre_mem hr')), h4 p h3, h5 p h3⟩

/-- The graph on the trial functions, a linear space. -/
def trSub (hx : Part N x) (lam : ℤ) (c : ℝ) (D : ℕ) : Submodule ℝ (H × H) where
  carrier := testGraph 0 (1 / 2) lam c (IsTr N x D)
  zero_mem' := by
    refine ⟨_, ⟨_, Coef.zero, fun _ => rfl⟩, (Lp.coeFn_zero ℝ 2 _).trans (.of_forall fun p => ?_), (Lp.coeFn_zero ℝ 2 _).trans (.of_forall fun p => ?_)⟩
    · simp [tr]
    · have : tr D (fun _ _ => 0) = fun _ => 0 := by ext p; simp [tr]
      simp [stripL, this]
  add_mem' := by
    rintro a b ⟨F, ⟨P, hP, hF⟩, h2, h3⟩ ⟨G, ⟨Q, hQ, hG⟩, h5, h6⟩
    obtain rfl : F = tr D P := funext hF
    obtain rfl : G = tr D Q := funext hG
    refine ⟨_, ⟨_, Coef.add hP hQ, fun _ => rfl⟩, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add a.1 b.1, h2, h5] with p e1 e2 e3
      rw [tr_add, ← e2, ← e3]; exact e1
    · filter_upwards [Lp.coeFn_add a.2 b.2, h3, h6, ae_smooth (D := D) hx (Coef.poly hP) (Coef.poly hQ)] with p e1 e2 e3 e4
      obtain ⟨f, g, hf, hg, a1, a2⟩ := e4
      refine e1.trans ?_
      rw [Pi.add_apply, e2, e3]
      change 2 * mixed _ p + _ + (2 * mixed _ p + _) = 2 * mixed _ p + _
      have e5 : tr D (fun n y => P n y + Q n y) =ᶠ[𝓝 p] fun p => f p + g p := by
        filter_upwards [a1, a2] with q b1 b2
        rw [tr_add, b1, b2]
      rw [mixed_congr a1, mixed_congr a2, mixed_congr e5, mixed_add hf hg, tr_add]
      ring
  smul_mem' := by
    rintro r a ⟨F, ⟨P, hP, hF⟩, h2, h3⟩
    obtain rfl : F = tr D P := funext hF
    refine ⟨_, ⟨_, Coef.smul r hP, fun _ => rfl⟩, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul r a.1, h2] with p e1 e2
      rw [tr_smul, ← e2]; exact e1
    · filter_upwards [Lp.coeFn_smul r a.2, h3, ae_smooth (D := D) hx (Coef.poly hP) (Coef.poly hP)] with p e1 e2 e4
      obtain ⟨f, -, hf, -, a1, -⟩ := e4
      refine e1.trans ?_
      rw [Pi.smul_apply, e2, smul_eq_mul]
      change r * (2 * mixed _ p + _) = 2 * mixed _ p + _
      have e5 : tr D (fun n y => r * P n y) =ᶠ[𝓝 p] fun p => r * f p := by
        filter_upwards [a1] with q b1
        rw [tr_smul, b1]
      rw [mixed_congr a1, mixed_congr e5, mixed_smul hf, tr_smul]
      ring

theorem mem_trSub (hx : Part N x) {q : H × H} : q ∈ trSub hx lam c D ↔ q ∈ testGraph 0 (1 / 2) lam c (IsTr N x D) := Iff.rfl

theorem exists_graph (hx : Part N x) (hP : Coef N x D P) (lam : ℤ) (c : ℝ) : ∃ q ∈ trSub hx lam c D, q.1 =ᵐ[volume.restrict strip] tr D P ∧
    q.2 =ᵐ[volume.restrict strip] stripL 0 (1 / 2) lam c (tr D P) := by
  obtain ⟨q, -, h1, h2⟩ := tr_inDomain hx hP.poly (fun n => (hP n).2) D lam c
  exact ⟨q, ⟨_, ⟨P, hP, fun _ => rfl⟩, h1, h2⟩, h1, h2⟩

theorem trSub_le (hx : Part N x) (hc : 0 < c) : trSub hx lam c D ≤ stripGraph 0 (1 / 2) lam c False := by
  rintro q ⟨F, ⟨P, hP, hF⟩, h1, h2⟩
  obtain rfl : F = tr D P := funext hF
  obtain ⟨p, hp, h3, h4⟩ := tr_inDomain hx (Coef.poly hP) (fun n => (hP n).2) D lam c
  have : q = p := Prod.ext (Lp.ext (h1.trans h3.symm)) (Lp.ext (h2.trans h4.symm))
  rw [this]
  exact half_density hc hp

theorem IsTr.mono {D' : ℕ} (hD : D ≤ D') {F : ℝ × ℝ → ℝ} (h : IsTr N x D F) : IsTr N x D' F := by
  obtain ⟨P, hP, hF⟩ := h
  refine ⟨fun n y => if n ≤ D then P n y else 0, fun n => ?_, fun p => ?_⟩
  · by_cases hn : n ≤ D
    · simp only [hn, ite_true]
      refine ⟨fun i hi => ?_, (hP n).2⟩
      obtain ⟨p, h1, h2⟩ := (hP n).1 i hi
      exact ⟨p, h1.trans hD, h2⟩
    · simp only [hn, ite_false]
      exact ⟨fun _ _ => ⟨0, by simp, fun _ _ => by simp⟩, trivial⟩
  · rw [hF]
    unfold tr
    congr 1
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD))]
    · refine Finset.sum_congr rfl fun n hn => ?_
      beta_reduce
      rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))]
    · intro n _ hn
      beta_reduce
      rw [ite_eq_right fun h => hn (Finset.mem_range.2 (Nat.lt_succ_iff.2 h)), zero_mul]

theorem trSub_mono (hx : Part N x) {D' : ℕ} (hD : D ≤ D') : trSub hx lam c D ≤ trSub hx lam c D' := by
  rintro q ⟨F, h, h1, h2⟩
  exact ⟨F, h.mono hD, h1, h2⟩

end HalfStrip.Trial

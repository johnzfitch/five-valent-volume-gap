/-
"The Other Conserved Quantity" (`conserved.tex`), Corollary 6.1, the exact part: on a simple state with four equal outer spins the mean of `D` is half the value of the digamma sum,
minus `L`, plus the mean of `log (1 + l) - ψ(1 + l)` over the shares of the two pairs (`mean_eq`).
-/
import ConservedQuantity.Digamma
import ConservedQuantity.DigammaState
import ConservedQuantity.ReadReduce
import ConservedQuantity.ShareMain

namespace ConservedQuantity.MeanC

open Matrix Finset VolumeGap ThreePairings PairingMeasurements HalfStrip

variable {a : Fin 5 → ℕ} {I K : Fin 5}

/-- `log (1 + l) - ψ(1 + l)`. -/
noncomputable def gap (l : ℝ) : ℝ := Real.log (1 + l) - psi (1 + l)

lemma pairFun_smul (c : ℂ) (f : ℝ → ℂ) : pairFun a I K (fun l => c * f l) = c • pairFun a I K f := by
  rw [← pairFun_mul, pairFun_const, smul_mul, Matrix.one_mul]

lemma pairFun_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) : pairFun a I K (fun l => ∑ j ∈ s, f j l) = ∑ j ∈ s, pairFun a I K (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pairFun_const (a := a) (I := I) (K := K) 0
  | insert j s hj ih => simp only [sum_insert hj]; rw [← pairFun_add, ih]

/-- Functions that agree on the spins of the pair give the same operator. -/
lemma pairFun_congr (hIK : I ≠ K) {f g : ℝ → ℂ} (h : ∀ x : ℕ, x ≤ a I + a K → (x + a I + a K) % 2 = 0 → f ((x : ℝ) / 2) = g ((x : ℝ) / 2)) : pairFun a I K f = pairFun a I K g := by
  refine matFun_congr _ fun i => ?_
  obtain ⟨x, -, h1, h2, h3⟩ := (pairSpin_spec a hIK).2 i
  simp only [h3]
  exact h x h1 h2

open Classical in
/-- A function of the spin of a pair with equal spins is a sum over the integers. -/
lemma pairFun_split (hIK : I ≠ K) {b : ℕ} (hI : a I = b) (hK : a K = b) (g : ℝ → ℝ) :
    pairFun a I K (fun l => (g l : ℂ)) = ∑ l ∈ range (b + 1), (g l : ℂ) • pairFun a I K (fun x => if x = l then 1 else 0) := by
  simp_rw [← pairFun_smul]
  rw [← pairFun_sum]
  refine pairFun_congr hIK fun x h1 h2 => ?_
  rw [hI, hK] at h1 h2
  obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
  have hk : ((2 * k : ℕ) : ℝ) / 2 = k := by push_cast; ring
  rw [hk, sum_eq_single_of_mem k (mem_range.2 (by omega)) fun l _ hl => ?_]
  · simp
  · rw [ite_eq_right (fun h => hl (by exact_mod_cast h.symm)), mul_zero]

lemma act_comp (A B : Op a) (φ : EuclideanSpace ℂ (SpinIndex a)) : act (A * B) φ = act A (act B φ) := by
  unfold act; rw [toLpLin_mul_same]; rfl

open Classical in
/-- The mean of a projection is the square of a norm. -/
lemma proj_mean (l : ℝ) (ψ : EuclideanSpace ℂ (SpinIndex a)) : inner ℂ ψ (act (pairFun a I K (fun x => if x = l then 1 else 0)) ψ) =
    ((‖act (pairFun a I K (fun x => if x = l then 1 else 0)) ψ‖ ^ 2 : ℝ) : ℂ) := by
  set P : Op a := pairFun a I K (fun x => if x = l then 1 else 0) with hP
  have h1 : Pᴴ = P := by
    rw [hP, pairFun_conjTranspose]; congr 1; funext x; split_ifs <;> simp
  have h2 : P * P = P := by
    rw [hP, pairFun_mul]; congr 1; funext x; split_ifs <;> simp
  have h3 : inner ℂ (act P ψ) (act P ψ) = inner ℂ ψ (act P ψ) := by
    conv_rhs => rw [← h2, act_comp]
    unfold act
    rw [inner_adjoint ψ, h1]
  rw [← h3, inner_self_eq_norm_sq_to_K]; push_cast; rfl

open Classical in
lemma mean_split (hIK : I ≠ K) {b : ℕ} (hI : a I = b) (hK : a K = b) (g : ℝ → ℝ) (ψ : EuclideanSpace ℂ (SpinIndex a)) :
    inner ℂ ψ (act (pairFun a I K (fun l => (g l : ℂ))) ψ) = ((∑ l ∈ range (b + 1), g l * ‖act (pairFun a I K (fun x => if x = l then 1 else 0)) ψ‖ ^ 2 : ℝ) : ℂ) := by
  have h : act (pairFun a I K (fun l => (g l : ℂ))) ψ = ∑ l ∈ range (b + 1), (g l : ℂ) • act (pairFun a I K (fun x => if x = l then 1 else 0)) ψ := by
    rw [pairFun_split hIK hI hK]
    unfold act
    rw [map_sum, LinearMap.sum_apply]
    exact sum_congr rfl fun l _ => by rw [map_smul, LinearMap.smul_apply]
  rw [h, inner_sum, Complex.ofReal_sum]
  exact sum_congr rfl fun l _ => by rw [inner_smul_right, proj_mean, Complex.ofReal_mul]

/-- `D` is half the digamma sum, up to `L` and the gaps. -/
lemma opD_split (L : ℝ) : opD a L 0 = halfSum a + pairFun a 1 2 (fun l => (gap l : ℂ)) + pairFun a 2 3 (fun l => (gap l : ℂ)) - (L : ℂ) • (1 : Op a) := by
  have h : opD a L 0 = pairFun a 1 2 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) + pairFun a 2 3 (fun l => ((Real.log (1 + l) - L : ℝ) : ℂ)) := by
    simp only [opD, funX, funY, logFun, cons_val_zero]
  have h1 : pairFun a 1 2 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) = pairFun a 1 2 (fun l => (psi (1 + l) : ℂ)) + pairFun a 1 2 (fun l => (gap l : ℂ)) := by
    rw [pairFun_add]; congr 1; funext l; unfold gap; push_cast; ring
  have h2 : pairFun a 2 3 (fun l => ((Real.log (1 + l) - L : ℝ) : ℂ)) = pairFun a 2 3 (fun l => (psi (1 + l) : ℂ)) + pairFun a 2 3 (fun l => (gap l : ℂ)) - (L : ℂ) • (1 : Op a) := by
    rw [← pairFun_const (a := a) (I := 2) (K := 3), pairFun_add, eq_sub_iff_add_eq, pairFun_add]; congr 1; funext l; unfold gap; push_cast; ring
  rw [h, h1, h2]; unfold halfSum; abel

/-- The states at the fixed levels are simple on the invariant space, for four equal outer spins. -/
theorem state_simple {S : ℕ} (hS : 0 < S) (hS2 : Even S) (i : ℕ) : ∀ᶠ b in Filter.atTop, ∀ s ∈ ({1, -1} : Set ℝ), ∀ ψ, IsUnitEigen (spins S 0 b) (s * q S 0 b i) ψ →
    ∀ φ ∈ invariantSpace (spins S 0 b), (8 : ℂ) • toEuclideanLin (opT (spins S 0 b)) φ = ((s * q S 0 b i : ℝ) : ℂ) • φ → ∃ c : ℂ, φ = c • ψ := by
  have hp := equal_pattern hS hS2
  obtain ⟨π, hπ⟩ := hp.eventually
  obtain ⟨B₁, hsim⟩ := IsPatternOf.simple hp.1 hp.2.2.1 hp.parity hp.2.2.2.1 i
  filter_upwards [hπ B₁] with b hb s hs ψ hψ φ hφ hφt
  have h := hsim _ _ _ _ hb.1 hb.2.1
  rw [hb.2.2.2 i] at h
  exact ⟨_, inv_simple (a := spins S 0 b) (simple_signs hS h (by simpa using hs)) hψ.1 hφ hψ.2.1 hψ.2.2 hφt⟩

/-- **The mean of `D` on a state.** -/
theorem mean_eq {S b : ℕ} {t e L : ℝ} {ψ : EuclideanSpace ℂ (SpinIndex (spins S 0 b))} (hψ : IsUnitEigen (spins S 0 b) t ψ)
    (hs : ∀ φ ∈ invariantSpace (spins S 0 b), (8 : ℂ) • toEuclideanLin (opT (spins S 0 b)) φ = (t : ℂ) • φ → ∃ c : ℂ, φ = c • ψ)
    (he : toEuclideanLin (digammaSum (spins S 0 b)) ψ = (e : ℂ) • ψ) (hL : L = bigL 0 b) :
    L * (inner ℂ ψ (act (opD (spins S 0 b) L 0) ψ)).re = L * (e / 2 - L) + ∑ l ∈ range (b + 1), gap l * ((pairShare S b l ψ + Share.pairShare34 S b l ψ) / 2) := by
  obtain ⟨h1, h2, h3⟩ := hψ
  have h0 : ψ ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
  have hin : (inner ℂ ψ ψ : ℂ) = 1 := by rw [inner_self_eq_norm_sq_to_K, h2]; simp
  have ht : toEuclideanLin (opT (spins S 0 b)) ψ = ((t / 8 : ℝ) : ℂ) • ψ := by
    have : ψ = ψ := rfl
    have h4 := congrArg (fun x => (8 : ℂ)⁻¹ • x) h3
    simp only [smul_smul] at h4
    rw [inv_mul_cancel₀ (by norm_num : (8 : ℂ) ≠ 0), one_smul] at h4
    rw [h4]; congr 1; push_cast; ring
  obtain ⟨e', V, c, k1, k2, k3, k4, k5, k6⟩ := half_sum (a := spins S 0 b) rfl rfl rfl h1 h0 ht fun φ hφ h4 => hs φ hφ (by rw [h4, smul_smul]; congr 1; push_cast; ring)
  have hee : (e' : ℂ) = e := by
    have := k1.symm.trans he
    exact smul_left_injective ℂ h0 this
  have hK : inner ℂ ψ (toEuclideanLin (halfSum (spins S 0 b)) ψ) = ((e / 2 : ℝ) : ℂ) := by
    have h4 := k6 ψ
    have hc : c * (starRingEnd ℂ) c = 1 := by rw [Complex.mul_conj']; rw [k3]; simp
    rw [k4, map_smul, inner_smul_left, ← mul_assoc, hc, one_mul, hin, mul_one, hee] at h4
    rw [inner_adjoint, halfSum_isHermitian]
    push_cast
    linear_combination (-1 / 2 : ℂ) * h4
  have hD : inner ℂ ψ (act (opD (spins S 0 b) L 0) ψ) = ((e / 2 : ℝ) : ℂ) + inner ℂ ψ (act (pairFun (spins S 0 b) 1 2 (fun l => (gap l : ℂ))) ψ) +
      inner ℂ ψ (act (pairFun (spins S 0 b) 2 3 (fun l => (gap l : ℂ))) ψ) - L := by
    rw [opD_split]
    unfold act
    rw [map_sub, map_add, map_add, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.add_apply, inner_sub_right, inner_add_right, inner_add_right, hK, map_smul, LinearMap.smul_apply, toLpLin_one,
      LinearMap.id_apply, inner_smul_right, hin, mul_one]
  rw [hD, mean_split (a := spins S 0 b) (b := b) (by decide) rfl rfl, mean_split (a := spins S 0 b) (b := b) (by decide) rfl rfl]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  have h5 : ∀ l ∈ range (b + 1), gap l * ((pairShare S b l ψ + Share.pairShare34 S b l ψ) / 2) =
      L * (gap l * ‖act (pairFun (spins S 0 b) 1 2 (fun x => if x = l then 1 else 0)) ψ‖ ^ 2) + L * (gap l * ‖act (pairFun (spins S 0 b) 2 3 (fun x => if x = l then 1 else 0)) ψ‖ ^ 2) := fun l _ => by
    unfold pairShare Share.pairShare34
    rw [← hL]; ring
  rw [sum_congr rfl h5, sum_add_distrib, ← mul_sum, ← mul_sum]
  ring

end ConservedQuantity.MeanC

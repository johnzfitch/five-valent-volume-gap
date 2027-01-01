/-
"The Other Conserved Quantity" (`conserved.tex`), the proof of Theorem 1.3: an eigenvector of `T` at a fixed level is an eigenvector of `Q`, and it is given by a function on
the grid in the good order of the outer spins, an eigenvector of the grid matrix at the positive level and of the operator `act` (`reduce`).
-/
import ConservedQuantity.ReadGrid
import ThreePairings.Levels

namespace ConservedQuantity

open Matrix VolumeGap Set Filter Topology HalfStrip ThreePairings

variable {a : Fin 5 → ℕ}

/-- The complex conjugate function has the opposite eigenvalue. -/
theorem conj_level {S x y z w : ℕ} {t : ℝ} {v : ℤ × ℤ → ℂ}
    (h : ∀ s : gridSite S x y z w, ∑ s' : gridSite S x y z w, (gridMatrix 2 2 S x y z w s s' : ℂ) * (chi S s' * v s') = t * (chi S s * v s)) (s : gridSite S x y z w) :
    ∑ s' : gridSite S x y z w, (gridMatrix 2 2 S x y z w s s' : ℂ) * (chi S s' * (starRingEnd ℂ) (v s')) = (-t : ℝ) * (chi S s * (starRingEnd ℂ) (v s)) := by
  have key : ∀ (f : gridSite S x y z w → ℂ), ∑ s' : gridSite S x y z w, (gridMatrix 2 2 S x y z w s s' : ℂ) * (chi S s' * f s') =
      chi S s * ∑ s' : gridSite S x y z w, 8 * Complex.I * (skewK S x y z w s s' : ℂ) * f s' := fun f => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have e := chi_skew (S := S) (a₂ := x) (a₃ := y) (a₄ := z) (a₅ := w) s s'
    have e2 : gridMatrix 2 2 S x y z w s s' = 2 * gridMatrix 1 1 S x y z w s s' := by rw [ThreeSpin.gridMatrix_two]; rfl
    rw [e2]; push_cast
    linear_combination (2 * chi S s * f s') * e - (2 * (gridMatrix 1 1 S x y z w s s' : ℂ) * chi S s' * f s') * chi_unit (S := S) s.1
  have hu : star (chi S s) * chi S s = 1 := chi_unit _
  have h1 : ∑ s' : gridSite S x y z w, 8 * Complex.I * (skewK S x y z w s s' : ℂ) * v s' = t * v s := by
    have := (key fun s' => v s').symm.trans (h s)
    linear_combination star (chi S s) * this - (∑ s' : gridSite S x y z w, 8 * Complex.I * (skewK S x y z w s s' : ℂ) * v s' - t * v s) * hu
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [map_sum, map_mul, Complex.conj_ofReal] at h2
  rw [key fun s' => (starRingEnd ℂ) (v s')]
  have h3 : ∑ s' : gridSite S x y z w, 8 * Complex.I * (skewK S x y z w s s' : ℂ) * (starRingEnd ℂ) (v s') = -(t * (starRingEnd ℂ) (v s)) := by
    rw [← h2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s' _ => ?_
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; ring
  rw [h3]; push_cast; ring

/-- `Q` preserves the invariant space. -/
theorem opQ_mem {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) : toEuclideanLin (opQ a) ψ ∈ invariantSpace a := by
  obtain ⟨U, hr, -, -, hQ, -⟩ := exists_links a
  rw [← hr] at hψ ⊢
  obtain ⟨w, rfl⟩ := hψ
  exact ⟨_, (hQ w).symm⟩

/-- An eigenvalue of `act` with an eigenvector of norm one is real. -/
theorem act_real {S x y z w : ℕ} {v : ℤ × ℤ → ℂ} {c : ℂ} (hv : ∑ s : gridSite S x y z w, ‖v s‖ ^ 2 = 1) (h : ∀ p : gridSite S x y z w, Middle.act S x y z w v p = c * v p) :
    ∃ r : ℝ, c = r := by
  have h1 := Middle.act_symm (S := S) (x := x) (y := y) (z := z) (w := w) v v
  simp only [h, map_mul] at h1
  have e : ∑ s : gridSite S x y z w, (starRingEnd ℂ) (v s) * v s = 1 := by
    rw [← Complex.ofReal_one, ← hv, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Complex.conj_mul']; push_cast; rfl
  have e1 : ∑ s : gridSite S x y z w, (starRingEnd ℂ) c * (starRingEnd ℂ) (v s) * v s = (starRingEnd ℂ) c := by
    simp only [mul_assoc]; rw [← Finset.mul_sum, e, mul_one]
  have e2 : ∑ s : gridSite S x y z w, (starRingEnd ℂ) (v s) * (c * v s) = c := by
    simp only [mul_left_comm _ c]; rw [← Finset.mul_sum, e, mul_one]
  rw [e1, e2] at h1
  exact ⟨c.re, (Complex.conj_eq_iff_re.1 h1).symm⟩

/-- The five spins in the order `π` of the four outer spins. -/
theorem spins_perm (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) (π : Equiv.Perm (Fin 4)) : (spins S d b ∘ extPerm π) = ![S, b + d (π 0), b + d (π 1), b + d (π 2), b + d (π 3)] := by
  have h : ∀ i : Fin 4, spins S d b i.succ = b + d i := fun i => by fin_cases i <;> rfl
  ext k
  refine Fin.cases ?_ (fun i => ?_) k
  · rw [Function.comp_apply, extPerm_zero]; rfl
  · rw [Function.comp_apply, extPerm_succ, h]
    fin_cases i <;> rfl

/-- Simplicity at a level and at its negative. -/
theorem simple_signs {S x y z w : ℕ} (hS : 0 < S) {t : ℝ} (h : ∀ u u' : gridSite S x y z w → ℂ, (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = t * u s) →
      (∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u' s' = t * u' s) → ∑ s, ‖u s‖ ^ 2 = 1 → ∑ s, ‖u' s‖ ^ 2 = 1 → ∑ s, (starRingEnd ℂ) (u s) * u' s ≠ 0)
    {r : ℝ} (hr : r = 1 ∨ r = -1) (u u' : gridSite S x y z w → ℂ) (h1 : ∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u s' = ((r * t : ℝ) : ℂ) * u s)
    (h2 : ∀ s, ∑ s', (gridMatrix 2 2 S x y z w s s' : ℂ) * u' s' = ((r * t : ℝ) : ℂ) * u' s) (h3 : ∑ s, ‖u s‖ ^ 2 = 1) (h4 : ∑ s, ‖u' s‖ ^ 2 = 1) :
    ∑ s, (starRingEnd ℂ) (u s) * u' s ≠ 0 := by
  rcases hr with rfl | rfl
  · rw [one_mul] at h1 h2; exact h u u' h1 h2 h3 h4
  · have hn : ∀ n : ℕ, ‖(-1 : ℂ) ^ n‖ = 1 := fun n => by rw [norm_pow, norm_neg, norm_one, one_pow]
    have e : ((-1 * t : ℝ) : ℂ) = -(t : ℂ) := by push_cast; ring
    rw [e] at h1 h2
    have := h (fun s => (-1) ^ TwoReflections.Mode.dia S s * u s) (fun s => (-1) ^ TwoReflections.Mode.dia S s * u' s) (TwoReflections.Count.flip_eigen hS h1) (TwoReflections.Count.flip_eigen hS h2)
      (by simpa only [norm_mul, hn, one_mul] using h3) (by simpa only [norm_mul, hn, one_mul] using h4)
    refine fun h0 => this ?_
    rw [← h0]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e2 : ((-1 : ℂ) ^ TwoReflections.Mode.dia S s) * (-1) ^ TwoReflections.Mode.dia S s = 1 := by rw [← mul_pow]; norm_num
    rw [map_mul, map_pow, map_neg, map_one]
    linear_combination ((starRingEnd ℂ) (u s) * u' s) * e2

/-- The reduction for one vertex. -/
theorem reduce_one {a' : Fin 5 → ℕ} (σ : Equiv.Perm (Fin 4)) (ha : a ∘ extPerm σ = a') (hS : 0 < a' 0) {t : ℝ}
    (h : ∀ u u' : gridSite (a' 0) (a' 1) (a' 2) (a' 3) (a' 4) → ℂ, (∀ s, ∑ s', (gridMatrix 2 2 (a' 0) (a' 1) (a' 2) (a' 3) (a' 4) s s' : ℂ) * u s' = t * u s) →
      (∀ s, ∑ s', (gridMatrix 2 2 (a' 0) (a' 1) (a' 2) (a' 3) (a' 4) s s' : ℂ) * u' s' = t * u' s) → ∑ s, ‖u s‖ ^ 2 = 1 → ∑ s, ‖u' s‖ ^ 2 = 1 → ∑ s, (starRingEnd ℂ) (u s) * u' s ≠ 0)
    {r : ℝ} (hr : r = 1 ∨ r = -1) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : IsUnitEigen a (r * t) ψ) : ∃ (x : ℝ) (v : ℤ × ℤ → ℂ),
      toEuclideanLin (calQ a) ψ = ((x + (shiftQ a - shiftQ a') : ℝ) : ℂ) • ψ ∧ ∑ p : gridSite (a' 0) (a' 1) (a' 2) (a' 3) (a' 4), ‖v p‖ ^ 2 = 1 ∧
        (∀ p : gridSite (a' 0) (a' 1) (a' 2) (a' 3) (a' 4), Middle.act (a' 0) (a' 1) (a' 2) (a' 3) (a' 4) v p = x * v p) ∧
          ∀ p : gridSite (a' 0) (a' 1) (a' 2) (a' 3) (a' 4), ∑ p' : gridSite (a' 0) (a' 1) (a' 2) (a' 3) (a' 4),
            (gridMatrix 2 2 (a' 0) (a' 1) (a' 2) (a' 3) (a' 4) p p' : ℂ) * (chi (a' 0) p' * v p') = t * (chi (a' 0) p * v p) := by
  have hmap := order_map (a := a) σ
  have hA : scaleA a' = scaleA a := by rw [← ha]; exact (shiftS_perm a σ).2
  rw [ha] at hmap
  obtain ⟨W, w1, w2⟩ := hmap
  obtain ⟨i1, i2, i3⟩ := hψ
  obtain ⟨j1, j2, j3⟩ := w2 ψ i1
  have hφT : (8 : ℂ) • toEuclideanLin (opT a') (W ψ) = ((r * t : ℝ) : ℂ) • W ψ := by rw [j2, ← map_smul, i3, map_smul]
  have hχT : (8 : ℂ) • toEuclideanLin (opT a') (toEuclideanLin (opQ a') (W ψ)) = ((r * t : ℝ) : ℂ) • toEuclideanLin (opQ a') (W ψ) := by
    rw [← opQ_opT_comm a' j1, ← map_smul, hφT, map_smul]
  have hc := inv_simple (a := a') (simple_signs hS h hr) j1 (opQ_mem j1) (by rw [w1, i2]) hφT hχT
  set c : ℂ := inner ℂ (W ψ) (toEuclideanLin (opQ a') (W ψ)) with hcd
  have hQ : toEuclideanLin (opQ a) ψ = c • ψ := by
    have h0 : ‖W (toEuclideanLin (opQ a) ψ - c • ψ)‖ = 0 := by rw [map_sub, map_smul, ← j3, ← hc, sub_self, norm_zero]
    rw [w1] at h0
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  have hcal : ∀ (a₀ : Fin 5 → ℕ) (θ : EuclideanSpace ℂ (SpinIndex a₀)), toEuclideanLin (opQ a₀) θ = c • θ →
      toEuclideanLin (calQ a₀) θ = (((8 / scaleA a₀ ^ 2 : ℝ) : ℂ) * c + ((shiftQ a₀ : ℝ) : ℂ)) • θ := fun a₀ θ hθ => by
    rw [calQ_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, toLpLin_one, LinearMap.id_apply, hθ, smul_smul, ← add_smul]
  obtain ⟨G, hG⟩ := grid_map a'
  obtain ⟨g1, g2, g3⟩ := hG (W ψ) j1
  have hn : ∑ p : gridSite (a' 0) (a' 1) (a' 2) (a' 3) (a' 4), ‖G (W ψ) p‖ ^ 2 = 1 := by
    have e := g1 (W ψ) j1
    rw [inner_self_eq_norm_sq_to_K, w1, i2] at e
    have e2 : ((∑ p : gridSite (a' 0) (a' 1) (a' 2) (a' 3) (a' 4), ‖G (W ψ) p‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, ← (e.trans (by simp : _ = (1 : ℂ)))]
      exact Finset.sum_congr rfl fun p _ => by rw [Complex.conj_mul']; push_cast; rfl
    exact_mod_cast e2
  have hact := g3 _ (hcal a' (W ψ) hc)
  obtain ⟨x, hx⟩ := act_real hn hact
  rw [hx] at hact
  have hval : toEuclideanLin (calQ a) ψ = ((x + (shiftQ a - shiftQ a') : ℝ) : ℂ) • ψ := by
    rw [hcal a ψ hQ, ← hA]
    congr 1
    rw [Complex.ofReal_add, Complex.ofReal_sub, ← hx]; ring
  have hT := g2 _ hφT
  rcases hr with rfl | rfl
  · exact ⟨x, G (W ψ), hval, hn, hact, by simpa only [one_mul] using hT⟩
  · refine ⟨x, fun p => (starRingEnd ℂ) (G (W ψ) p), hval, by simpa only [RCLike.norm_conj] using hn, fun p => ?_, fun p => ?_⟩
    · rw [Middle.act_conj, hact, map_mul, Complex.conj_ofReal]
    · have := conj_level hT p
      rwa [show -(-1 * t) = t by ring] at this

/-- **The reduction.** -/
theorem reduce {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) (i : ℕ) : ∃ (π : Equiv.Perm (Fin 4)) (C : ℝ), 0 ≤ C ∧ ∀ B₀ : ℕ, ∀ᶠ b in atTop,
    HasPattern m dn lam (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)) ∧ B₀ ≤ secondSmallest (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)) ∧
      ((secondSmallest (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)) : ℕ) : ℝ) + 1 = bigM d b ∧
      level (gridMatrix 2 2 S (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3))) i = q S d b i ∧
      Middle.scA (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)) = scaleA (spins S d b) ∧
      ∀ s ∈ ({1, -1} : Set ℝ), ∀ ψ, IsUnitEigen (spins S d b) (s * q S d b i) ψ → ∃ (x x' : ℝ) (v : ℤ × ℤ → ℂ),
        toEuclideanLin (calQ (spins S d b)) ψ = (x : ℂ) • ψ ∧ |x - x'| ≤ C / scaleA (spins S d b) ∧
          ∑ p : gridSite S (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)), ‖v p‖ ^ 2 = 1 ∧
          (∀ p : gridSite S (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)),
            Middle.act S (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)) v p = x' * v p) ∧
          ∀ p : gridSite S (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)),
            ∑ p' : gridSite S (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)), (gridMatrix 2 2 S (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3)) p p' : ℂ) * (chi S p' * v p') =
              level (gridMatrix 2 2 S (b + d (π 0)) (b + d (π 1)) (b + d (π 2)) (b + d (π 3))) i * (chi S p * v p) := by
  obtain ⟨π, hπ⟩ := hp.eventually
  obtain ⟨B₁, hsim⟩ := IsPatternOf.simple hp.1 hp.2.2.1 hp.parity hp.2.2.2.1 i
  -- a bound of the differences of the outer spins
  set E : ℝ := ∑ i, (d i : ℝ) with hE
  have hd : ∀ i j (b : ℕ), |((b + d i : ℕ) : ℝ) - ((b + d j : ℕ) : ℝ)| ≤ E := fun i j b => by
    have h1 : ∀ i, (d i : ℝ) ≤ E := fun i => Finset.single_le_sum (f := fun i => (d i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    have h2 : ∀ i, (0 : ℝ) ≤ d i := fun i => Nat.cast_nonneg _
    push_cast
    exact abs_le.2 ⟨by linarith [h1 j, h2 i], by linarith [h1 i, h2 j]⟩
  obtain ⟨C, hC, hsh⟩ := shift_near E
  refine ⟨π, 2 * C, by positivity, fun B₀ => ?_⟩
  filter_upwards [hπ (max B₀ B₁)] with b hb
  obtain ⟨h1, h2, h3, h4⟩ := hb
  have hsp := spins_perm S d b π
  set a' : Fin 5 → ℕ := ![S, b + d (π 0), b + d (π 1), b + d (π 2), b + d (π 3)] with ha'
  have hA : scaleA a' = scaleA (spins S d b) := by rw [← hsp]; exact (shiftS_perm _ π).2
  have hSs : shiftS a' = shiftS (spins S d b) := by rw [← hsp]; exact (shiftS_perm _ π).1
  refine ⟨h1, (le_max_left _ _).trans h2, h3, h4 i, hA, fun s hs ψ hψ => ?_⟩
  rw [← h4 i] at hψ
  obtain ⟨x, v, k1, k2, k3, k4⟩ := reduce_one (a' := a') π hsp hp.1 (hsim _ _ _ _ h1 ((le_max_right _ _).trans h2)) (by simpa using hs) hψ
  refine ⟨_, x, v, k1, ?_, k2, k3, k4⟩
  have s1 := hsh (spins S d b) (hd 0 1 b) (hd 0 2 b) (hd 0 3 b)
  have s2 := hsh a' (hd (π 0) (π 1) b) (hd (π 0) (π 2) b) (hd (π 0) (π 3) b)
  rw [hSs, hA] at s2
  rw [show x + (shiftQ (spins S d b) - shiftQ a') - x = (shiftQ (spins S d b) - shiftS (spins S d b)) - (shiftQ a' - shiftS (spins S d b)) by ring, two_mul, add_div]
  exact (abs_sub _ _).trans (add_le_add s1 s2)

end ConservedQuantity

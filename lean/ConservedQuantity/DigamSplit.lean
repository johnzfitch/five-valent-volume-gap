/-
"The Other Conserved Quantity" (`conserved.tex`), Theorem 1.4, part 9: for four equal outer spins the forms of the pairs `(1, 2)` and `(2, 3)` are sums over the sectors (`form_split`,
`mass_split`), and the windows of the pairs `(1, 2)` and `(3, 4)` are close to each other (`win_other`).
-/
import ConservedQuantity.DigamWin
import ConservedQuantity.Main

namespace ConservedQuantity.Digam

open Matrix Finset VolumeGap ThreePairings PairingMeasurements PairingMeasurements.Radial PairingMeasurements.Wave PairingMeasurements.State PairingMeasurements.StateSite SectorRow SectorDat

/-- Functions that agree on the possible spins of the pair give the same operator. -/
lemma pairFun_congr' {a : Fin 5 → ℕ} {I K : Fin 5} (hIK : I ≠ K) {f g : ℝ → ℂ}
    (h : ∀ x : ℕ, |(a I : ℤ) - a K| ≤ x → x ≤ a I + a K → (x + a I + a K) % 2 = 0 → f ((x : ℝ) / 2) = g ((x : ℝ) / 2)) : pairFun a I K f = pairFun a I K g := by
  refine matFun_congr _ fun i => ?_
  obtain ⟨x, h0, h1, h2, h3⟩ := (pairSpin_spec a hIK).2 i
  simp only [h3]
  exact h x h0 h1 h2

/-- A state is the sum of its parts in the sectors. -/
lemma pr_sum {S b : ℕ} (hb : S ≤ b) (v : EuclideanSpace ℂ (SpinIndex (spins S 0 b))) : ∑ H ∈ sectors S, pr (spins S 0 b) (yy 0 b H) v = v := by
  have h1 : ∑ H ∈ sectors S, pr (spins S 0 b) (yy 0 b H) v = op (spins S 0 b) 0 4 (fun l => ∑ H ∈ sectors S, if 2 * l = (yy 0 b H : ℕ) then 1 else 0) v := (op_sum _ _ _ _ _ _).symm
  have h2 : op (spins S 0 b) 0 4 (fun l => ∑ H ∈ sectors S, if 2 * l = (yy 0 b H : ℕ) then 1 else 0) v = op (spins S 0 b) 0 4 (fun _ => 1) v := by
    unfold op
    congr 2
    refine pairFun_congr' (by decide) fun x h0 h3 h4 => ?_
    change |(S : ℤ) - (b + 0 : ℕ)| ≤ x at h0
    change x ≤ S + (b + 0) at h3
    change (x + S + (b + 0)) % 2 = 0 at h4
    rw [abs_le] at h0
    have hyy : ∀ H ∈ sectors S, ((yy 0 b H : ℕ) : ℤ) = b + H := fun H hH => by
      unfold sectors at hH
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hH
      unfold yy; rw [Pi.zero_apply]; omega
    have hmem : ((x : ℤ) - b) ∈ sectors S := by
      unfold sectors
      refine mem_image.2 ⟨(x + S - b) / 2, mem_range.2 (by omega), by omega⟩
    refine congrArg Complex.ofReal ?_
    change ∑ H ∈ sectors S, (if 2 * ((x : ℝ) / 2) = (yy 0 b H : ℕ) then (1 : ℝ) else 0) = 1
    rw [sum_eq_single_of_mem _ hmem fun H hH hne => ?_]
    · rw [ite_eq_left]
      have := hyy _ hmem
      have h5 : yy 0 b ((x : ℤ) - b) = x := by omega
      rw [h5]; ring
    · refine ite_eq_right fun h5 => hne ?_
      have h6 : x = yy 0 b H := by
        have : (x : ℝ) = (yy 0 b H : ℕ) := by linarith
        exact_mod_cast this
      have := hyy H hH
      omega
  rw [h1, h2, op_const]; simp

variable {a : Fin 5 → ℕ} {y : ℕ} {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {e : ℕ → SpinIndex a → ℂ}

lemma inner_vec (φ : EuclideanSpace ℂ (SpinIndex a)) (u : ℕ → ℂ) : inner ℂ φ (SectorRow.vec D e u) = ∑ i ∈ range D.n, star (co e φ i) * u i := by
  have h1 : SectorRow.vec D e u = ∑ i ∈ range D.n, u i • eb e i := by
    refine WithLp.ofLp_injective 2 ?_
    rw [WithLp.ofLp_sum]; rfl
  rw [h1, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, co_inner, ← inner_conj_symm, mul_comm]; rfl

/-- The form in one sector. -/
lemma form_sec (h : Pair a y 1 2 2 3 D D' P P' e) (τ : ℝ) (φ : EuclideanSpace ℂ (SpinIndex a)) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    inner ℂ φ (op a 1 2 (fun l => dg (1 + l)) (pr a y ψ) + op a 2 3 (fun l => dg (1 + l)) (pr a y ψ) - (τ : ℂ) • pr a y ψ) = Bd D P τ (fun i => star (co e φ i)) (co e ψ) := by
  have h1 := opA_vec h.frame (fun l => ((dg (1 + l) : ℝ) : ℂ)) (co e ψ)
  have h2 := opB_vec h.frame h.pres h.two.sys (fun κ _ => h.kay_nonneg κ) (fun l => ((dg (1 + l) : ℝ) : ℂ)) (co e ψ)
  rw [opc_real] at h1 h2
  rw [pr_vec h.frame hψ, h1, h2, inner_sub_right, inner_add_right, inner_smul_right, inner_vec, inner_vec, inner_vec]
  unfold Bd
  congr 2
  · exact sum_congr rfl fun i _ => by ring
  · have : ∀ κ, tv D P (fun i => star (co e φ i)) κ = ∑ i ∈ range D.n, (om D P i κ : ℂ) * star (co e φ i) := fun κ => rfl
    simp only [this, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun κ _ => sum_congr rfl fun i _ => by ring

/-- The mass of a function of the first pair spin in one sector. -/
lemma mass_sec {Y : Op a} (h : Frame a y (pairCas a 1 2) Y D e) (f : ℝ → ℝ) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    inner ℂ ψ (op a 1 2 f (pr a y ψ)) = ((∑ i ∈ range D.n, f (D.ell i) * ‖co e ψ i‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := opA_vec h (fun l => ((f l : ℝ) : ℂ)) (co e ψ)
  rw [opc_real] at h1
  rw [pr_vec h hψ, h1, inner_vec, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  have h2 : star (co e ψ i) * co e ψ i = ((‖co e ψ i‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast at h2 ⊢
  linear_combination (f (D.ell i) : ℂ) * h2

/-- **The windows of two opposite pairs.** -/
lemma win_other (a : Fin 5 → ℕ) {x z : ℝ} {φ : EuclideanSpace ℂ (SpinIndex a)} (hφ : φ ∈ invariantSpace a) (hw : op a 3 4 (win x z) φ = φ) :
    op a 1 2 (win (x / (1 + a 0)) ((1 + a 0) * z)) φ = φ := by
  obtain ⟨U, hr, h1, h2, -, -⟩ := exists_links a
  have hS : (0 : ℝ) ≤ a 0 := Nat.cast_nonneg _
  have key : ∀ p : gridSite (a 0) (a 1) (a 2) (a 3) (a 4), op a 1 2 (win (x / (1 + a 0)) ((1 + a 0) * z)) (op a 3 4 (win x z) (U (EuclideanSpace.single p 1))) = op a 3 4 (win x z) (U (EuclideanSpace.single p 1)) := fun p => by
    obtain ⟨m1, m2, m3⟩ := (mem_filter.1 p.2).2
    have m0 := mem_product.1 (mem_filter.1 p.2).1
    have n1 : (0 : ℝ) ≤ (p.1.1 : ℝ) / 2 := by
      have : (0 : ℝ) ≤ p.1.1 := by exact_mod_cast (mem_Icc.1 m0.1).1
      positivity
    have n2 : (0 : ℝ) ≤ (p.1.2 : ℝ) / 2 := by
      have : (0 : ℝ) ≤ p.1.2 := by exact_mod_cast (mem_Icc.1 m0.2).1
      positivity
    have e2 : op a 3 4 (win x z) (U (EuclideanSpace.single p 1)) = (win x z (p.1.2 / 2) : ℂ) • U (EuclideanSpace.single p 1) := by
      refine WithLp.ofLp_injective 2 ?_
      exact pairFun_mulVec_of_spin a 3 4 n2 (congrArg WithLp.ofLp (h2 p)) fun l => (win x z l : ℂ)
    have e1 : op a 1 2 (win (x / (1 + a 0)) ((1 + a 0) * z)) (U (EuclideanSpace.single p 1)) = (win (x / (1 + a 0)) ((1 + a 0) * z) (p.1.1 / 2) : ℂ) • U (EuclideanSpace.single p 1) := by
      refine WithLp.ofLp_injective 2 ?_
      exact pairFun_mulVec_of_spin a 1 2 n1 (congrArg WithLp.ofLp (h1 p)) fun l => (win (x / (1 + a 0)) ((1 + a 0) * z) l : ℂ)
    rw [e2]
    have e3 : op a 1 2 (win (x / (1 + a 0)) ((1 + a 0) * z)) ((win x z (p.1.2 / 2) : ℂ) • U (EuclideanSpace.single p 1)) = (win x z (p.1.2 / 2) : ℂ) • op a 1 2 (win (x / (1 + a 0)) ((1 + a 0) * z)) (U (EuclideanSpace.single p 1)) := map_smul _ _ _
    rw [e3, e1]
    by_cases h0 : win x z (p.1.2 / 2) = 0
    · rw [h0]; simp
    · obtain ⟨w1, w2⟩ := win_supp h0
      have q1 : (p.1.1 : ℝ) - p.1.2 ≤ a 0 := by exact_mod_cast m3.1
      have q2 : (p.1.2 : ℝ) - p.1.1 ≤ a 0 := by exact_mod_cast m3.2.1
      have : win (x / (1 + a 0)) ((1 + a 0) * z) (p.1.1 / 2) = 1 := by
        unfold win
        refine ite_eq_left ⟨?_, ?_⟩
        · rw [div_le_iff₀ (by linarith)]; nlinarith
        · nlinarith
      rw [this, Complex.ofReal_one, one_smul]
  have key2 : ∀ v, op a 1 2 (win (x / (1 + a 0)) ((1 + a 0) * z)) (op a 3 4 (win x z) (U v)) = op a 3 4 (win x z) (U v) := by
    intro v
    let A : EuclideanSpace ℂ (gridSite (a 0) (a 1) (a 2) (a 3) (a 4)) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex a) := (toEuclideanLin (pairFun a 3 4 fun l => (win x z l : ℂ))) ∘ₗ U.toLinearMap
    let A' := (toEuclideanLin (pairFun a 1 2 fun l => (win (x / (1 + a 0)) ((1 + a 0) * z) l : ℂ))) ∘ₗ A
    have hA : A' = A := (EuclideanSpace.basisFun _ ℂ).toBasis.ext fun p => by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]; exact key p
    exact congrArg (fun B => B v) hA
  rw [← hr] at hφ
  obtain ⟨v, hv⟩ := hφ
  have hv' : U v = φ := hv
  have h3 := key2 v
  rwa [hv', hw] at h3

end ConservedQuantity.Digam

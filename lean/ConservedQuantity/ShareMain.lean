/-
"The Other Conserved Quantity" (`conserved.tex`), Corollary 6.1: the limits `U(l)²` of the shares of the pairs `23` and `34` for four equal outer spins, the uniform bound for the
tails, and the values for the common spin one.
-/
import ConservedQuantity.ShareOne
import ThreePairings.WaveOrder

namespace ConservedQuantity.Share

open Matrix VolumeGap PairingMeasurements ThreePairings ThreePairings.Wave TwoReflections TwoReflections.Left TwoReflections.Count Filter Topology Finset

variable {S R : ℕ}

open Classical in
/-- `2 log M` times the probability of `l₃₄ = l`. -/
noncomputable def pairShare34 (S b l : ℕ) (ψ : EuclideanSpace ℂ (SpinIndex (spins S 0 b))) : ℝ :=
  2 * bigL 0 b * ‖act (pairFun (spins S 0 b) 2 3 fun x => if x = l then 1 else 0) ψ‖ ^ 2

/-- The cyclic shift of four equal outer spins: the pair `34` on a state is the pair `23` on another state at the same level. -/
lemma state_shift {b i : ℕ} {ψ : EuclideanSpace ℂ (SpinIndex (spins S 0 b))} (h : IsState S 0 b i ψ) :
    ∃ φ, IsState S 0 b i φ ∧ ∀ f, ‖act (pairFun (spins S 0 b) 2 3 f) ψ‖ = ‖act (pairFun (spins S 0 b) 1 2 f) φ‖ := by
  have hM := move_rot (spins S 0 b)
  have e : spins S 0 b ∘ extPerm (finRotate 4) = spins S 0 b := (spins_comp S 0 (finRotate 4) b).symm
  rw [e] at hM
  obtain ⟨W, h1, h2, h3⟩ := hM
  have key : ∀ t, IsUnitEigen (spins S 0 b) t ψ → IsUnitEigen (spins S 0 b) t (W ψ) := fun t hψ =>
    ⟨(h2 ψ hψ.1).1, (h1 ψ).trans hψ.2.1, by rw [(h2 ψ hψ.1).2, ← map_smul, hψ.2.2, map_smul]⟩
  refine ⟨W ψ, h.imp (key _) (key _), fun f => ?_⟩
  have h4 := h3 ((1, 2), (2, 3)) (Or.inl rfl) f ψ
  change _ = ‖toEuclideanLin (pairFun (spins S 0 b) 1 2 f) (W ψ)‖
  rw [h4, h1]

lemma share_shift {b i : ℕ} {ψ : EuclideanSpace ℂ (SpinIndex (spins S 0 b))} (h : IsState S 0 b i ψ) :
    ∃ φ, IsState S 0 b i φ ∧ ∀ l, pairShare34 S b l ψ = pairShare S b l φ := by
  obtain ⟨φ, h1, h2⟩ := state_shift h
  exact ⟨φ, h1, fun l => by unfold pairShare34 pairShare; rw [h2]⟩

/-- Every level has a record, for each pattern. -/
theorem exists_record_of (d : Fin 4 → ℕ) {m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    ∃ r, IsRecordOf S d m dn lam i r := by
  obtain ⟨e, he, hm, hsep, -⟩ := exists_gap (m := m) (lam := lam) hS hn hpar hmn
  have hT := Word.bigM_tendsto d
  refine ⟨(e i).1, (e i).2, ?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp hT).eventually ((predictedLevel_eq he hm hsep i).and (pred_spec (S := S) (m := m) (dn := dn) (lam := lam) (e i).1)),
    hT.eventually_gt_atTop 0] with b h h0
  rw [Function.comp_apply, Real.exp_log h0] at h
  rw [h.1]
  exact h.2.1

/-- **Corollary 6.1, the limits.** For each frequency `R` there is one sequence `U ≥ 0`, `U l ≤ A / (1 + l)`, such that at each level with the frequency `R` the shares of both
pairs tend to `U`, with tails that are uniformly small. -/
theorem share_limits (hS : 0 < S) (hS2 : Even S) (hR : 0 < R) (hRS : R ≤ S) (hR2 : Even R) : ∃ U : ℕ → ℝ, (∀ l, 0 ≤ U l) ∧ (∃ A : ℝ, 0 ≤ A ∧ ∀ l, U l ≤ A / (1 + l)) ∧
    Summable (fun l : ℕ => U l / (1 + l)) ∧ ∀ i j, IsRecordOf S 0 0 0 0 i (R, j) →
      (∀ l, ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S 0 b i ψ → |pairShare S b l ψ - U l| < ε ∧ |pairShare34 S b l ψ - U l| < ε) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ l₀ : ℕ, ∀ᶠ b in atTop, ∀ ψ, IsState S 0 b i ψ →
        ∑ l ∈ range (b + 1) with l₀ ≤ l, pairShare S b l ψ / (1 + l) ≤ C / (1 + l₀) ∧ ∑ l ∈ range (b + 1) with l₀ ≤ l, pairShare34 S b l ψ / (1 + l) ≤ C / (1 + l₀) := by
  obtain ⟨t, ht⟩ : ∃ t, IsLim S R t := left_limit hS2 hR hRS hR2
  obtain ⟨A, hA, hU⟩ := shareLim_bound hS hS2 ht
  refine ⟨shareLim S R t, shareLim_nonneg t, ⟨A, hA, hU⟩, ?_, fun i j hr => ?_⟩
  · have h1 : Summable fun l : ℕ => A * (1 / ((l : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
      push_cast at this
      exact this.mul_left A
    refine Summable.of_nonneg_of_le (fun l => div_nonneg (shareLim_nonneg t l) (by positivity)) (fun l => ?_) h1
    refine (div_le_div_of_nonneg_right (hU l) (by positivity)).trans (le_of_eq ?_)
    rw [div_div]; ring
  · obtain ⟨h1, C, hC, h2⟩ := shares hS hS2 ht hr
    refine ⟨fun l ε hε => ?_, C, hC, fun l₀ => ?_⟩
    · filter_upwards [h1 l ε hε] with b hb ψ hψ
      obtain ⟨φ, k1, k2⟩ := share_shift hψ
      exact ⟨hb ψ hψ, by rw [k2]; exact hb φ k1⟩
    · filter_upwards [h2 l₀] with b hb ψ hψ
      obtain ⟨φ, k1, k2⟩ := share_shift hψ
      exact ⟨hb ψ hψ, by simp_rw [k2]; exact hb φ k1⟩

/-- The limits for one level with its record, in the form of `mean_correction`. -/
theorem share_limits_record (hS : 0 < S) (hS2 : Even S) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S 0 0 0 0 i r) : ∃ U : ℕ → ℝ, (∀ l, 0 ≤ U l) ∧
    (∀ l, ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S 0 b i ψ → |pairShare S b l ψ - U l| < ε) ∧ Summable (fun l : ℕ => U l / (1 + l)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ l₀ : ℕ, ∀ᶠ b in atTop, ∀ ψ, IsState S 0 b i ψ → ∑ l ∈ range (b + 1) with l₀ ≤ l, pairShare S b l ψ / (1 + l) ≤ C / (1 + l₀) := by
  obtain ⟨r1, r2, r3⟩ := hr.1
  obtain ⟨U, h0, -, h1, h2⟩ := share_limits hS hS2 r1 r2 (Nat.even_iff.2 (r3.trans (Nat.even_iff.1 hS2)))
  obtain ⟨h3, C, hC, h4⟩ := h2 i r.2 hr
  exact ⟨U, h0, fun l ε hε => (h3 l ε hε).mono fun _ h ψ hψ => (h ψ hψ).1, h1, C, hC, fun l₀ => (h4 l₀).mono fun _ h ψ hψ => (h ψ hψ).1⟩

/-- For the common spin one, both pairs. -/
theorem share_one_both (i l : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ →
    |pairShare 2 b l ψ - if l = 0 then 1 else (2 * (l : ℝ) + 1) / (l * (l + 1))| < ε ∧ |pairShare34 2 b l ψ - if l = 0 then 1 else (2 * (l : ℝ) + 1) / (l * (l + 1))| < ε := by
  obtain ⟨⟨R, j⟩, hr⟩ := exists_record_of (S := 2) 0 (m := 0) (dn := 0) (lam := 0) two_pos rfl (by simp) (by simp) i
  obtain ⟨r1, r2, r3⟩ := hr.1
  obtain rfl : R = 2 := by dsimp only at r1 r2 r3; omega
  obtain ⟨t, ht⟩ : ∃ t, IsLim 2 2 t := left_limit even_two two_pos le_rfl even_two
  have h := (shares two_pos even_two ht hr).1 l ε hε
  rw [shareLim_one ht l] at h
  filter_upwards [h] with b hb ψ hψ
  obtain ⟨φ, k1, k2⟩ := share_shift hψ
  exact ⟨hb ψ hψ, by rw [k2]; exact hb φ k1⟩

/-- The statement `share_one` of `Mean.lean`. -/
theorem share_one (i l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ → |pairShare 2 b l ψ - if l = 0 then 1 else (2 * (l : ℝ) + 1) / (l * (l + 1))| < ε :=
  (share_one_both i l hε).mono fun _ h ψ hψ => (h ψ hψ).1

end ConservedQuantity.Share

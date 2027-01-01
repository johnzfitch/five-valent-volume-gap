/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the operator `D` on a state, from the waves in the sectors (`NearState`) and from the energies in the bands
(`EnergyState`): `d_order`.
-/
import PairingMeasurements.StateStartB
import ThreePairings.WaveSum
import ThreePairings.WordScale

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip

/-- The energies of the states in the bands of the pair `(1, 2)`. -/
def EnergyState (S : ℕ) (d : Fin 4 → ℕ) (i : ℕ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ H ∈ sectors S,
  Energy (spins S d b) 1 2 3 (scl b) (C / √(bigL d b)) (pr (spins S d b) (yy d b H) ψ)

lemma yy_val {S : ℕ} (d : Fin 4 → ℕ) {b : ℕ} (hb : S ≤ b) {H : ℤ} (hH : H ∈ sectors S) : ((yy d b H : ℕ) : ℤ) = (b + d 3 : ℕ) + H := by
  unfold sectors at hH
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hH
  unfold yy; push_cast; omega

/-- A vector is the sum of its parts in the sectors. -/
lemma pr_sum {S : ℕ} (d : Fin 4 → ℕ) {b : ℕ} (hb : S ≤ b) (v : EuclideanSpace ℂ (SpinIndex (spins S d b))) : ∑ H ∈ sectors S, pr (spins S d b) (yy d b H) v = v := by
  have h1 : ∑ H ∈ sectors S, pr (spins S d b) (yy d b H) v = op (spins S d b) 0 4 (fun l => ∑ H ∈ sectors S, if 2 * l = (yy d b H : ℕ) then 1 else 0) v := (op_sum _ _ _ _ _ _).symm
  have h2 : op (spins S d b) 0 4 (fun l => ∑ H ∈ sectors S, if 2 * l = (yy d b H : ℕ) then 1 else 0) v = op (spins S d b) 0 4 (fun _ => 1) v := by
    refine congrArg (fun B : Op (spins S d b) => toEuclideanLin B v) (Form.fn_congr (by decide) fun x h0 h3 h4 => ?_)
    change |(S : ℤ) - (b + d 3 : ℕ)| ≤ x at h0
    change x ≤ S + (b + d 3) at h3
    change (x + S + (b + d 3)) % 2 = 0 at h4
    rw [abs_le] at h0
    have hmem : ((x : ℤ) - (b + d 3 : ℕ)) ∈ sectors S := by
      unfold sectors
      exact mem_image.2 ⟨(x + S - (b + d 3)) / 2, mem_range.2 (by omega), by omega⟩
    rw [sum_eq_single_of_mem _ hmem fun H hH hne => ?_]
    · have h5 := yy_val d hb hmem
      have h6 : yy d b ((x : ℤ) - (b + d 3 : ℕ)) = x := by omega
      rw [ite_eq_left (by rw [h6]; ring)]
    · refine ite_eq_right fun h5 => hne ?_
      have h6 : x = yy d b H := by
        have : (x : ℝ) = (yy d b H : ℕ) := by linarith
        exact_mod_cast this
      have h7 := yy_val d hb hH
      omega
  rw [h1, h2, op_const, Complex.ofReal_one, one_smul]

/-- The sizes of the spins at the scale `log (b + 1)`. -/
lemma size_near {S : ℕ} (d : Fin 4 → ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {b n : ℕ} (hb : 8 * (2 + (d 0 + d 1 + d 2 + d 3)) ≤ b) (hn : (n : ℝ) ≤ 2 * b) (hn0 : 1 ≤ n) (h : |bigL d b - Real.log n| ≤ C₀ / n) :
    Size (spins S d b) 1 2 3 n (C₀ + 2 * (d 0 + d 1 + d 2 + d 3 : ℕ)) (scl b) := by
  have hb' : (8 * (2 + ((d 0 : ℝ) + d 1 + d 2 + d 3))) ≤ b := by exact_mod_cast hb
  have g0 := (d 0).cast_nonneg (α := ℝ); have g1 := (d 1).cast_nonneg (α := ℝ); have g2 := (d 2).cast_nonneg (α := ℝ); have g3 := (d 3).cast_nonneg (α := ℝ)
  have hb0 : (0 : ℝ) < b := by linarith
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn0
  have e0 : ((spins S d b 1 : ℕ) : ℝ) = b + d 0 := by change ((b + d 0 : ℕ) : ℝ) = _; push_cast; ring
  have e1 : ((spins S d b 2 : ℕ) : ℝ) = b + d 1 := by change ((b + d 1 : ℕ) : ℝ) = _; push_cast; ring
  have e2 : ((spins S d b 3 : ℕ) : ℝ) = b + d 2 := by change ((b + d 2 : ℕ) : ℝ) = _; push_cast; ring
  have hE : Real.exp (scl b) = b + 1 := Real.exp_log (by linarith)
  have hi : ∀ x : ℝ, 0 < x → x ≤ 2 * (b + 1) → Real.log x ≤ scl b + 1 := fun x hx h2 => by
    rw [Real.log_le_iff_le_exp hx, Real.exp_add, hE]
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  refine ⟨Real.log_nonneg (by linarith), ?_, hi _ (by rw [e0, e1]; linarith) (by rw [e0, e1]; linarith), hi _ (by rw [e1, e2]; linarith) (by rw [e1, e2]; linarith), ?_⟩
  · rw [hE, e0, e2, pow_two]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  · have h1 := HalfStrip.Op.secondSmallest_mem (b + d 0) (b + d 1) (b + d 2) (b + d 3)
    have h4 : (HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) : ℝ) ≤ (b + (d 0 + d 1 + d 2 + d 3) : ℕ) := by exact_mod_cast (by omega : _ ≤ _)
    push_cast at h4
    have h5 := scl_le d b
    have h6 : bigL d b - scl b ≤ (d 0 + d 1 + d 2 + d 3) / (b + 1) := by
      have h7 : bigM d b ≤ (b + 1) + (d 0 + d 1 + d 2 + d 3) := by unfold bigM; linarith
      have h8 : 0 < bigM d b := by unfold bigM; positivity
      unfold bigL scl
      rw [← Real.log_div h8.ne' (by linarith)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h7 : ((d 0 : ℝ) + d 1 + d 2 + d 3) / (b + 1) ≤ 2 * (d 0 + d 1 + d 2 + d 3) / n := by
      rw [div_le_div_iff₀ (by linarith) hnp]
      have : 0 ≤ (d 0 : ℝ) + d 1 + d 2 + d 3 := by linarith
      nlinarith
    have h8 := abs_le.1 h
    push_cast
    rw [add_div, abs_le]
    constructor <;> linarith [h8.1, h8.2]

/-- **The operator `D` on the states.** -/
theorem d_order {S : ℕ} {d : Fin 4 → ℕ} (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {i : ℕ} (h1 : NearState S d i) (h2 : EnergyState S d i) : DOrder S d i := by
  obtain ⟨θ, C₁, A, hθ, -, hC₁, hA, h1⟩ := h1
  obtain ⟨C₂, hC₂, h2⟩ := h2
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  have key : ∀ H ∈ sectors S, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      ‖op (spins S d b) 1 2 (fun x => Real.log (1 + x)) (pr (spins S d b) (yy d b H) ψ) + op (spins S d b) 2 3 (fun x => Real.log (1 + x) - bigL d b) (pr (spins S d b) (yy d b H) ψ) -
        (tau d 0 H : ℂ) • pr (spins S d b) (yy d b H) ψ‖ ≤ C / √(bigL d b) := fun H hH => by
    obtain ⟨al, be, Δ, C₀, hbe, hΔ, hC₀, hτ, hmod⟩ := model_par hev hH
    obtain ⟨C, n₀, hC, ht⟩ := sector_test hθ al be Δ (C₀ + 2 * (d 0 + d 1 + d 2 + d 3 : ℕ)) (2 * A) 0 hbe hΔ (by positivity) (by positivity) le_rfl
    refine ⟨C * (C₁ + C₂), by positivity, ?_⟩
    filter_upwards [h1, h2, hmod (max n₀ (⌈C₀⌉₊ + 1)), hL.eventually_ge_atTop 1, eventually_ge_atTop (8 * (2 + (d 0 + d 1 + d 2 + d 3)))] with b k1 k2 k3 k4 k5 ψ hψ
    obtain ⟨m⟩ := k3.1
    obtain ⟨p1, p2, p3, p4, p5⟩ := k3.2 m
    obtain ⟨P, P', hP⟩ := model_pair m
    obtain ⟨t, c, ht1, ht2⟩ := k1 ψ hψ H hH m
    have hn1 : 1 ≤ (dat _ _ _ _ m.F).n := (Nat.succ_pos _).trans_le ((le_max_right _ _).trans p2)
    have hsz := size_near (S := S) d hC₀ k5 p4 hn1 p3
    generalize dat _ _ _ _ m.F = D at *
    have hnp : (0 : ℝ) < D.n := by exact_mod_cast hn1
    have hsL : 0 < √(bigL d b) := Real.sqrt_pos.2 (by linarith)
    have hC₀n : C₀ / D.n ≤ 1 := by
      rw [div_le_one hnp]
      have : (⌈C₀⌉₊ : ℝ) + 1 ≤ D.n := by exact_mod_cast (le_max_right _ _).trans p2
      linarith [Nat.le_ceil C₀]
    have ht3 : |t| ≤ A := by nlinarith [abs_nonneg t]
    have hlog : Real.log D.n ≤ 2 * bigL d b := by linarith [(abs_le.1 p3).1]
    have ht4 : |t| * √(Real.log D.n) ≤ 2 * A := by
      have h5 : √(Real.log D.n) ≤ 2 * bigL d b := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
      have := mul_le_mul_of_nonneg_left h5 (abs_nonneg t)
      linarith
    have hs : 0 ≤ (C₁ + C₂) / √(bigL d b) := by positivity
    have w1 : C₁ / √(bigL d b) ≤ (C₁ + C₂) / √(bigL d b) := div_le_div_of_nonneg_right (by linarith) hsL.le
    have w2 : C₂ / √(bigL d b) ≤ (C₁ + C₂) / √(bigL d b) := div_le_div_of_nonneg_right (by linarith) hsL.le
    have r := (ht _ _ 1 2 3 D _ P P' m.e hP (by decide) p1 ((le_max_left _ _).trans p2) (scl b) hsz (bigL d b) (p3.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hnp.le)) t (by linarith) ht4 _ c _ hs (near_mono ht2 w1)
      (fun k hk => (k2 ψ hψ H hH k hk).trans (mul_le_mul_of_nonneg_right w2 (Real.exp_pos _).le))).1
    rw [hτ, ← mul_div_assoc] at r
    exact r
  choose! C hC hb using key
  refine ⟨∑ H ∈ sectors S, C H, ?_⟩
  filter_upwards [(eventually_all_finset _).2 hb, eventually_ge_atTop S] with b hb hbS ψ hψ
  have e : act (opD (spins S d b) (bigL d b) 0 - ∑ H ∈ sectors S, (tau d 0 H : ℂ) • sector (spins S d b) H) ψ =
      ∑ H ∈ sectors S, (op (spins S d b) 1 2 (fun x => Real.log (1 + x)) (pr (spins S d b) (yy d b H) ψ) + op (spins S d b) 2 3 (fun x => Real.log (1 + x) - bigL d b) (pr (spins S d b) (yy d b H) ψ) -
        (tau d 0 H : ℂ) • pr (spins S d b) (yy d b H) ψ) := by
    have e1 : ∀ (I K : Fin 5) (f : ℝ → ℝ), op (spins S d b) I K f ψ = ∑ H ∈ sectors S, op (spins S d b) I K f (pr (spins S d b) (yy d b H) ψ) := fun I K f => by
      conv_lhs => rw [← pr_sum d hbS ψ]
      unfold op; rw [map_sum]
    have e2 : ∀ H ∈ sectors S, act (sector (spins S d b) H) ψ = pr (spins S d b) (yy d b H) ψ := fun H hH => by
      have h5 : ((yy d b H : ℕ) : ℝ) = (spins S d b 4 : ℝ) + H := by
        change _ = ((b + d 3 : ℕ) : ℝ) + H
        exact_mod_cast yy_val d hbS hH
      unfold pr op Form.fn sector act
      rw [h5]
      refine congrArg (fun f => toEuclideanLin (pairFun (spins S d b) 0 4 f) ψ) (funext fun l => ?_)
      by_cases h6 : 2 * l = (spins S d b 4 : ℝ) + H
      · rw [ite_eq_left h6]; exact ((congrArg Complex.ofReal (ite_eq_left h6)).trans Complex.ofReal_one).symm
      · rw [ite_eq_right h6]; exact ((congrArg Complex.ofReal (ite_eq_right h6)).trans Complex.ofReal_zero).symm
    have e3 : act (opD (spins S d b) (bigL d b) 0) ψ = op (spins S d b) 1 2 (fun x => Real.log (1 + x)) ψ + op (spins S d b) 2 3 (fun x => Real.log (1 + x) - bigL d b) ψ := by
      have h6 : opD (spins S d b) (bigL d b) 0 = Form.fn (spins S d b) 1 2 (fun x => Real.log (1 + x)) + Form.fn (spins S d b) 2 3 (fun x => Real.log (1 + x) - bigL d b) := by
        unfold opD funX funY logFun Form.fn
        simp only [Matrix.cons_val_zero]
      rw [h6]; unfold op act; rw [map_add, LinearMap.add_apply]
    have e4 : act (opD (spins S d b) (bigL d b) 0 - ∑ H ∈ sectors S, (tau d 0 H : ℂ) • sector (spins S d b) H) ψ = act (opD (spins S d b) (bigL d b) 0) ψ - ∑ H ∈ sectors S, (tau d 0 H : ℂ) • act (sector (spins S d b) H) ψ := by
      unfold act; rw [map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
      refine congrArg _ (sum_congr rfl fun H _ => ?_)
      rw [map_smul, LinearMap.smul_apply]
    rw [e4, e3, e1 1 2, e1 2 3, sum_sub_distrib, sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun H hH => by rw [e2 H hH])
  rw [e, sum_div]
  exact (norm_sum_le _ _).trans (sum_le_sum fun H hH => hb H hH ψ hψ)

end PairingMeasurements.StateSite

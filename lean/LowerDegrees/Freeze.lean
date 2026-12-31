/-
"The Cost of Lower Degrees in the Five-Spin Problem", Lemma 2.1: a transfer whose vertical ratios are
`O(1/N)` close to `1/2` for `j ≤ c N` has the local expansion (7), `b_{i-1} = i^{-3/2} [γ + O(i/N + 1/i)]`.

The quantities of Section 2.1 are written as in the paper, with `B = b/2` and `A = a/2`.
-/
import LowerDegrees.FreezeStep
import LowerDegrees.Profile
import LowerDegrees.SimZero
import SharpSlope.ExtLink

namespace LowerDegrees

open SharpSlope Finset

/-! ### The transfer of Section 2.1 -/

/-- `h = 2k - 1`. -/
noncomputable def frzH (k : ℕ) : ℝ := 2 * k - 1

/-- `s = B + k`. -/
noncomputable def frzS (b k : ℕ) : ℝ := (b : ℝ) / 2 + k

/-- `A_j = h/(2j + h) + j (j + h)/(s (2j + h))`. -/
noncomputable def frzA (b k j : ℕ) : ℝ :=
  frzH k / (2 * j + frzH k) + j * (j + frzH k) / (frzS b k * (2 * j + frzH k))

/-- `Z_j = 2 β_{r+1-j} - 1`, `β_j = M_{j+1}(s)/(s M_j(s))` for the weight `ν_s`. -/
noncomputable def frzZ (ν : ℤ → ℚ) (b m a r k j : ℕ) : ℝ := 2 * betaV ν b m a k (r + 1 - j) - 1

/-- `D_j = ½ √((1 + A_j)(1 + Z_j))`. -/
noncomputable def frzD (ν : ℤ → ℚ) (b m a r k j : ℕ) : ℝ :=
  1 / 2 * √((1 + frzA b k j) * (1 + frzZ ν b m a r k j))

/-- `E_j = ½ √((1 - A_j)(1 - Z_j))`. -/
noncomputable def frzE (ν : ℤ → ℚ) (b m a r k j : ℕ) : ℝ :=
  1 / 2 * √((1 - frzA b k j) * (1 - frzZ ν b m a r k j))

/-- `V_j = (A_j + Z_j)/2`. -/
noncomputable def frzV (ν : ℤ → ℚ) (b m a r k j : ℕ) : ℝ := (frzA b k j + frzZ ν b m a r k j) / 2

/-- `t_j = E_j/D_j`. -/
noncomputable def frzT (ν : ℤ → ℚ) (b m a r k j : ℕ) : ℝ := frzE ν b m a r k j / frzD ν b m a r k j

/-- The first line of (4): `u_i = ∑_{l ≤ i} (o_l/D_l) ∏_{l < j ≤ i} t_j`. -/
noncomputable def frzU (ν : ℤ → ℚ) (b m a r k : ℕ) (o : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ l ∈ range (i + 1), o l / frzD ν b m a r k l * ∏ j ∈ Ioc l i, frzT ν b m a r k j

/-- The coefficients `b_i^{(k)}` of (4), zero for `i > r`: `b^{(0)} = 1_{i = 0}` and
`b_i^{(k)} = (V_{i+1}/D_{i+1}) u_i - t_{i+1} o_{i+1}`, `o = b^{(k-1)}`. -/
noncomputable def frzB (ν : ℤ → ℚ) (b m a r : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i = 0 then 1 else 0
  | k + 1 => fun i =>
      if i ≤ r then
        frzV ν b m a r (k + 1) (i + 1) / frzD ν b m a r (k + 1) (i + 1) *
            frzU ν b m a r (k + 1) (frzB ν b m a r k) i -
          frzT ν b m a r (k + 1) (i + 1) * frzB ν b m a r k (i + 1)
      else 0

/-! ### Comparison with the recursive form -/

section Compare

variable {ν : ℤ → ℚ} {b m a r k n : ℕ}

/-- `(1 + A_j)/2`. -/
noncomputable def frzα (b k j : ℕ) : ℝ := (1 + frzA b k j) / 2

lemma beta_eq (ν : ℤ → ℚ) (b m a r k j : ℕ) : betaV ν b m a k (r + 1 - j) = (1 + frzZ ν b m a r k j) / 2 := by
  unfold frzZ; ring

lemma half_sqrt (x y : ℝ) : √(x / 2 * (y / 2)) = 1 / 2 * √(x * y) := by
  rw [show x / 2 * (y / 2) = (1 / 2) ^ 2 * (x * y) by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

lemma frzD_eq (ν : ℤ → ℚ) (b m a r k j : ℕ) :
    frzD ν b m a r k j = fstD (frzα b k) (fun j => betaV ν b m a k (r + 1 - j)) j := by
  unfold fstD frzD; dsimp only; rw [beta_eq, frzα, half_sqrt]

lemma frzE_eq (ν : ℤ → ℚ) (b m a r k j : ℕ) :
    frzE ν b m a r k j = fstE (frzα b k) (fun j => betaV ν b m a k (r + 1 - j)) j := by
  unfold fstE frzE; dsimp only
  rw [beta_eq, frzα, show 1 - (1 + frzA b k j) / 2 = (1 - frzA b k j) / 2 by ring,
    show 1 - (1 + frzZ ν b m a r k j) / 2 = (1 - frzZ ν b m a r k j) / 2 by ring, half_sqrt]

lemma frzU_eq (ν : ℤ → ℚ) (b m a r k : ℕ) (o : ℕ → ℝ) (i : ℕ) :
    frzU ν b m a r k o i = stepZ (frzD ν b m a r k) (frzE ν b m a r k) o i := by
  induction i with
  | zero => simp [frzU, stepZ]
  | succ i ih =>
    rw [stepZ, ← ih]; unfold frzU
    rw [sum_range_succ, Ioc_self, prod_empty, mul_one, add_div, add_comm, mul_div_right_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have hl : l ≤ i := by have := mem_range.1 hl; omega
    rw [← Order.succ_eq_add_one i, ← Finset.insert_Ioc_right_eq_Ioc_succ hl, prod_insert (by simp)]
    unfold frzT; simp only [Order.succ_eq_add_one]; ring

lemma frzB_eq (hi : i ≤ r) : frzB ν b m a r (k + 1) i =
    frzOut (frzα b (k + 1)) (fun j => betaV ν b m a (k + 1) (r + 1 - j)) (frzB ν b m a r k) i := by
  have eD : frzD ν b m a r (k + 1) = fstD (frzα b (k + 1)) (fun j => betaV ν b m a (k + 1) (r + 1 - j)) :=
    funext (frzD_eq ν b m a r (k + 1))
  have eE : frzE ν b m a r (k + 1) = fstE (frzα b (k + 1)) (fun j => betaV ν b m a (k + 1) (r + 1 - j)) :=
    funext (frzE_eq ν b m a r (k + 1))
  simp only [frzB]
  rw [ite_eq_left hi, frzU_eq, frzT, eD, eE]
  unfold frzOut
  have eV : frzV ν b m a r (k + 1) (i + 1) =
      frzα b (k + 1) (i + 1) + betaV ν b m a (k + 1) (r + 1 - (i + 1)) - 1 := by
    rw [beta_eq]; unfold frzV frzα; ring
  rw [eV]; ring

lemma frzLoc_mono {ρ C : ℝ} {A B : ℕ → ℝ} (h : FrzLoc k n ρ C A B) (hρ : 0 < ρ) {n' : ℕ} (hn : n' ≤ n) :
    FrzLoc k n' ρ C A B :=
  ⟨fun i hi => h.A_half i (hi.trans hn), fun i hi => h.B_half i (hi.trans hn),
    fun i hi => h.A_near i (hi.trans hn), fun i hi => h.B_near i (hi.trans hn), by
      have : (n' : ℝ) ≤ n := by exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_left (by linarith) hρ.le).trans h.small⟩

/-- The hypotheses of all steps on the range `j ≤ n`. -/
def FrzAll (ν : ℤ → ℚ) (b m a r n : ℕ) (ρ C : ℝ) : Prop :=
  ∀ k < m, FrzLoc k n ρ C (frzα b (k + 1)) fun j => betaV ν b m a (k + 1) (r + 1 - j)

/-- All steps against the frozen model. -/
theorem all_near (m : ℕ) {C : ℝ} (hC : 0 ≤ C) : ∀ k ≤ m, ∃ M : ℝ, 0 ≤ M ∧
    ∀ (ν : ℤ → ℚ) (b a r n : ℕ) (ρ : ℝ), 0 < ρ → n ≤ r → FrzAll ν b m a r n ρ C →
      ∀ i, i + k ≤ n → |frzB ν b m a r k i - firstO k i| ≤ M * firstP i * ρ := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, le_rfl, fun ν b a r n ρ _ _ _ i _ => ?_⟩
    simp [frzB, firstO]
  | succ k ih =>
    intro hk
    obtain ⟨M, M0, h⟩ := ih (by omega)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨3 * ((2 * k + 1 + 2 * C) * (6 * (M + 8 * C + 16 * (2 * k + 3) * C) * Real.exp (8 * C)) + 4 * C +
      4 * C * (k + 2) + 4 * (2 * k + 3) * C * (k + 1) + M), by positivity, fun ν b a r n ρ hρ hnr hall i hi => ?_⟩
    rw [frzB_eq (by omega)]
    exact (frzLoc_mono (hall k (by omega)) hρ (Nat.sub_le n k)).out_near hρ hC M0
      (fun j hj => h ν b a r n ρ hρ hnr hall j (by omega)) (by omega)

lemma stepZ_congr {D E o D' E' o' : ℕ → ℝ} : ∀ i, (∀ j ≤ i, D j = D' j ∧ E j = E' j ∧ o j = o' j) →
    stepZ D E o i = stepZ D' E' o' i := by
  intro i
  induction i with
  | zero => intro h; obtain ⟨h1, -, h3⟩ := h 0 le_rfl; simp [stepZ, h1, h3]
  | succ i ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := h (i + 1) le_rfl
    rw [stepZ, stepZ, h1, h2, h3, ih fun j hj => h j (by omega)]

lemma stepA_frz (hb : 1 ≤ b) {i : ℕ} (hi : i ≤ b + 1) : stepA b (k + 1) i = frzα b (k + 1) i := by
  rw [stepA_closed hb k hi]
  unfold frzα frzA frzH frzS
  have h1 : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 : 2 * (k : ℝ) + 2 * i + 1 ≠ 0 := by positivity
  push_cast
  rw [show 2 * (i : ℝ) + (2 * (k + 1) - 1) = 2 * k + 2 * i + 1 by ring]
  field_simp; ring

/-- The transfer in the form used elsewhere (`transferV`) agrees with (4) on the range. -/
theorem transferV_eq {ρ C : ℝ} (_hρ : 0 < ρ) (hb : 1 ≤ b) (hnr : n ≤ r) (hnb : n ≤ b + 1)
    (hall : FrzAll ν b m a r n ρ C) : ∀ k ≤ m, ∀ i, i + k ≤ n → transferV ν b m a r k i = frzB ν b m a r k i := by
  intro k
  induction k with
  | zero => intro _ i _; rfl
  | succ k ih =>
    intro hk i hi
    have hl := hall k (by omega)
    obtain ⟨A, hA⟩ : ∃ A, A = frzα b (k + 1) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℕ → ℝ, B = fun j => betaV ν b m a (k + 1) (r + 1 - j) := ⟨_, rfl⟩
    rw [frzB_eq (by omega)]
    rw [← hA, ← hB] at hl ⊢
    have eD : ∀ j ≤ n, stepDV ν b m a r (k + 1) j = fstD A B j := fun j hj => by
      unfold stepDV fstD; rw [stepA_frz hb (by omega), hA, hB]
    have eE : ∀ j ≤ n, stepEV ν b m a r (k + 1) j = fstE A B j := fun j hj => by
      unfold stepEV fstE; rw [stepA_frz hb (by omega), hA, hB]
    have ez : ∀ j, j + k ≤ n → stepZ (stepDV ν b m a r (k + 1)) (stepEV ν b m a r (k + 1)) (transferV ν b m a r k) j =
        stepZ (fstD A B) (fstE A B) (frzB ν b m a r k) j := fun j hj =>
      stepZ_congr j fun l hl => ⟨eD l (by omega), eE l (by omega), ih (by omega) l (by omega)⟩
    simp only [transferV]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ez i (by omega), ez (i + 1) (by omega),
      eD _ (by omega), eE _ (by omega), stepZ]
    unfold frzOut
    have hD := hl.D_sq (i := i + 1) (by omega)
    have hE := hl.E_sq (i := i + 1) (by omega)
    have d0 : fstD A B (i + 1) ≠ 0 := by have := hl.D_low (i := i + 1) (by omega); linarith
    rw [eq_div_iff d0, sub_mul, mul_assoc (fstE A B (i + 1)), div_mul_cancel₀ _ d0]
    linear_combination (stepZ (fstD A B) (fstE A B) (frzB ν b m a r k) i) * (hD - hE)

end Compare

/-- The hypotheses of Lemma 2.1 give the local hypotheses of all steps. -/
theorem all_of_scale {ν : ℤ → ℚ} {b m a r : ℕ} {K c N : ℝ} (hK : 0 < K) (hN1 : 2 * K + 2 ≤ N)
    (hNb : N ^ 2 ≤ K * b) (hNr : N ≤ K * (r + 1)) {n : ℕ} (hn : (n : ℝ) ≤ min (min c (1 / 2)) (1 / (2 * K)) * N)
    (hZ : ∀ k ∈ Icc 1 m, ∀ j : ℕ, j ≤ r + 1 → (j : ℝ) ≤ c * N → |frzZ ν b m a r k j| ≤ K / N) :
    n ≤ r ∧ n ≤ b ∧ FrzAll ν b m a r n (1 / N) K := by
  have N0 : 0 < N := by linarith
  have b0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have n1 : (n : ℝ) ≤ c * N := hn.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) N0.le)
  have n2 : (n : ℝ) ≤ 1 / 2 * N := hn.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) N0.le)
  have n3 : (n : ℝ) ≤ 1 / (2 * K) * N := hn.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) N0.le)
  have hbN : N ≤ b := by
    have h1 : K * N ≤ K * b := le_trans (by nlinarith) hNb
    exact le_of_mul_le_mul_left h1 hK
  have hnr : n ≤ r := by
    have h1 : 2 * (n : ℝ) ≤ r + 1 := by
      calc 2 * (n : ℝ) ≤ 2 * (1 / (2 * K) * N) := by linarith
        _ ≤ 2 * (1 / (2 * K) * (K * (r + 1))) := by gcongr
        _ = _ := by field_simp
    have : 2 * n ≤ r + 1 := by exact_mod_cast h1
    omega
  have hnb : n ≤ b := by
    have : (n : ℝ) ≤ b := by linarith
    exact_mod_cast this
  refine ⟨hnr, hnb, fun k hk => ?_⟩
  have hbeta : ∀ j ≤ n, |betaV ν b m a (k + 1) (r + 1 - j) - 1 / 2| ≤ K / N / 2 := fun j hj => by
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have := hZ (k + 1) (mem_Icc.2 ⟨by omega, by omega⟩) j (by omega) (by linarith)
    rw [beta_eq, show (1 + frzZ ν b m a r (k + 1) j) / 2 - 1 / 2 = frzZ ν b m a r (k + 1) j / 2 by ring, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith
  have hKN : K / N ≤ 1 / 2 := by rw [div_le_iff₀ N0]; linarith
  have hKN0 : 0 < K / N := by positivity
  have eK : K * (1 / N) = K / N := by ring
  have hα : ∀ j ≤ n, 0 ≤ frzα b (k + 1) j - frz0 k j ∧ frzα b (k + 1) j - frz0 k j ≤ K / N ∧
      frzα b (k + 1) j ≤ 1 := fun j hj => by
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have b1 : (0 : ℝ) < b := by linarith
    have hs : 0 < (b : ℝ) + 2 * k + 2 := by positivity
    have h2 : 2 * (k : ℝ) + 2 * j + 1 ≠ 0 := by positivity
    have h3 : 0 < 2 * (k : ℝ) + 2 * j + 1 := by positivity
    have e : frzα b (k + 1) j - frz0 k j = j * (j + (2 * k + 1)) / ((b + 2 * k + 2) * (2 * k + 2 * j + 1)) := by
      unfold frzα frz0 frzA frzH frzS; push_cast
      rw [show 2 * (j : ℝ) + (2 * (k + 1) - 1) = 2 * k + 2 * j + 1 by ring,
        show 2 * (j : ℝ) + (2 * k + 1) = 2 * k + 2 * j + 1 by ring]
      field_simp; ring
    have e2 : 1 - frz0 k j = j / (2 * k + 2 * j + 1) := by
      unfold frz0
      rw [show 2 * (j : ℝ) + (2 * k + 1) = 2 * k + 2 * j + 1 by ring]; field_simp; ring
    refine ⟨by rw [e]; positivity, ?_, ?_⟩
    · rw [e]
      have h4 : (j : ℝ) * (j + (2 * k + 1)) / ((b + 2 * k + 2) * (2 * k + 2 * j + 1)) ≤ N / b := by
        rw [div_le_div_iff₀ (by positivity) b1]
        have h5 : (j : ℝ) * (j + (2 * k + 1)) ≤ N * (2 * k + 2 * j + 1) :=
          mul_le_mul (by linarith) (by linarith) (by positivity) N0.le
        calc _ ≤ N * (2 * k + 2 * j + 1) * b := mul_le_mul_of_nonneg_right h5 b0
          _ = N * (b * (2 * k + 2 * j + 1)) := by ring
          _ ≤ _ := by gcongr; linarith
      refine h4.trans ?_
      rw [div_le_div_iff₀ b1 N0]; linarith
    · have h6 : frzα b (k + 1) j - frz0 k j ≤ 1 - frz0 k j := by
        rw [e, e2, div_le_div_iff₀ (by positivity) h3]
        have h7 : (j : ℝ) + (2 * k + 1) ≤ b + 2 * k + 2 := by linarith
        calc _ ≤ (j : ℝ) * (b + 2 * k + 2) * (2 * k + 2 * j + 1) := by gcongr
          _ = _ := by ring
      linarith
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · obtain ⟨h1, -, h3⟩ := hα j hj
    have := (firstA_half k j).1
    exact ⟨by unfold frz0 at h1; linarith, h3⟩
  · have := abs_le.1 (hbeta j hj)
    constructor <;> linarith
  · obtain ⟨h1, h2, -⟩ := hα j hj
    rw [abs_of_nonneg h1, eK]; exact h2
  · rw [eK]; exact (hbeta j hj).trans (by linarith)
  · rw [one_div, inv_mul_le_iff₀ N0]; linarith

/-- The common proof of the two forms below. -/
theorem freeze_core (m : ℕ) (hm : 1 ≤ m) {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ K' c' N₀ : ℝ, 0 < K' ∧ 0 < c' ∧ c' ≤ c ∧ ∀ (ν : ℤ → ℚ) (b a r : ℕ) (N : ℝ), N₀ ≤ N → N ^ 2 ≤ K * b →
      N ≤ K * (r + 1) →
      (∀ k ∈ Icc 1 m, ∀ j : ℕ, j ≤ r + 1 → (j : ℝ) ≤ c * N → |frzZ ν b m a r k j| ≤ K / N) →
      ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ c' * N → i ≤ r + 1 ∧ transferV ν b m a r m (i - 1) = frzB ν b m a r m (i - 1) ∧
        |frzB ν b m a r m (i - 1) - (i : ℝ) ^ (-(3 / 2) : ℝ) * (m / √2)| ≤
          K' * ((i : ℝ) ^ (-(3 / 2) : ℝ) * (i / N + 1 / i)) := by
  obtain ⟨M, M0, h⟩ := all_near m hK.le m le_rfl
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨C, C0, hC⟩ := firstO_asymp m'
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = min (min c (1 / 2)) (1 / (2 * K)) := ⟨_, rfl⟩
  have c0 : 0 < c₁ := by rw [hc₁]; positivity
  have c1 : c₁ ≤ c := by rw [hc₁]; exact (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨M + C + 1, c₁ / 2, 2 * K + 2 + 2 * (m' + 1 : ℕ) / c₁, by positivity, by positivity, by linarith, ?_⟩
  intro ν b a r N hN hNb hNr hZ i hi hiN
  have q0 : 0 ≤ 2 * ((m' + 1 : ℕ) : ℝ) / c₁ := by positivity
  have N1 : 2 * K + 2 ≤ N := by linarith
  have N0 : 0 < N := by linarith
  have N2 : 2 * ((m' + 1 : ℕ) : ℝ) ≤ c₁ * N := by
    have : 2 * ((m' + 1 : ℕ) : ℝ) / c₁ ≤ N := by linarith
    rw [div_le_iff₀ c0] at this; linarith
  obtain ⟨h1, h2, h3⟩ := all_of_scale hK N1 hNb hNr (n := ⌊c₁ * N⌋₊)
    (by rw [← hc₁]; exact Nat.floor_le (by positivity)) hZ
  have hin : i + (m' + 1) ≤ ⌊c₁ * N⌋₊ := Nat.le_floor (by push_cast at N2 ⊢; linarith)
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hb1 : 1 ≤ b := by omega
  refine ⟨by omega, transferV_eq (one_div_pos.2 N0) hb1 h1 (by omega) h3 _ le_rfl l (by omega), ?_⟩
  have a1 := h ν b a r _ (1 / N) (one_div_pos.2 N0) h1 h3 l (by omega)
  have a2 := hC l
  have hp := sim_rpow_half (n := l + 1) (by omega)
  rw [hp]
  push_cast at a2 ⊢
  have l0 : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have pp := firstP_pos l
  change |firstO (m' + 1) l - ((m' : ℝ) + 1) / √2 * (firstP l * (1 / ((l : ℝ) + 1)))| ≤
    C * (firstP l * (1 / ((l : ℝ) + 1)) * (1 / ((l : ℝ) + 1))) at a2
  change |frzB ν b (m' + 1) a r (m' + 1) l - firstP l * (1 / ((l : ℝ) + 1)) * (((m' : ℝ) + 1) / √2)| ≤
    (M + C + 1) * (firstP l * (1 / ((l : ℝ) + 1)) * (((l : ℝ) + 1) / N + 1 / ((l : ℝ) + 1)))
  have e1 : M * firstP l * (1 / N) = M * (firstP l * (1 / ((l : ℝ) + 1)) * (((l : ℝ) + 1) / N)) := by field_simp
  rw [e1] at a1
  obtain ⟨p, hp'⟩ : ∃ p, p = firstP l * (1 / ((l : ℝ) + 1)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = ((l : ℝ) + 1) / N := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / ((l : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hy] at hp' a1 a2 ⊢
  rw [← hx] at a1 ⊢
  rw [← hp'] at a1 a2 ⊢
  have p0 : 0 < p := by rw [hp', hy]; positivity
  have x0 : 0 < x := by rw [hx]; positivity
  have y0 : 0 < y := by rw [hy]; positivity
  have tri := abs_sub_le (frzB ν b (m' + 1) a r (m' + 1) l) (firstO (m' + 1) l) (p * (((m' : ℝ) + 1) / √2))
  rw [mul_comm p (((m' : ℝ) + 1) / √2)] at tri ⊢
  have s1 : 0 ≤ M * (p * y) := by positivity
  have s2 : 0 ≤ C * (p * x) := by positivity
  have s3 : 0 ≤ p * x + p * y := by positivity
  linarith

/-- **Lemma 2.1.** For the constants `K` of (5) and of `|Z_j| ≤ K/N` and for `c > 0`: if
`|Z_j| ≤ K/N` for `0 ≤ j ≤ c N` (existing indices, `j ≤ r + 1`) at each step `k = 1, …, m`, `N² ≤ K b`
and `N ≤ K (r + 1)`, then for large `N` and `1 ≤ i ≤ c' N`
`b_{i-1} = i^{-3/2} [γ + O_m(i/N + 1/i)]`, `γ = m/√2`. The constants depend only on `m, K, c`. -/
theorem lemma_freeze (m : ℕ) (hm : 1 ≤ m) {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ K' c' N₀ : ℝ, 0 < K' ∧ 0 < c' ∧ c' ≤ c ∧ ∀ (ν : ℤ → ℚ) (b a r : ℕ) (N : ℝ), N₀ ≤ N → N ^ 2 ≤ K * b →
      N ≤ K * (r + 1) →
      (∀ k ∈ Icc 1 m, ∀ j : ℕ, j ≤ r + 1 → (j : ℝ) ≤ c * N → |frzZ ν b m a r k j| ≤ K / N) →
      ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ c' * N →
        |frzB ν b m a r m (i - 1) - (i : ℝ) ^ (-(3 / 2) : ℝ) * (m / √2)| ≤
          K' * ((i : ℝ) ^ (-(3 / 2) : ℝ) * (i / N + 1 / i)) := by
  obtain ⟨K', c', N₀, h1, h2, h3, h⟩ := freeze_core m hm hK hc
  exact ⟨K', c', N₀, h1, h2, h3, fun ν b a r N a1 a2 a3 a4 i a5 a6 => (h ν b a r N a1 a2 a3 a4 i a5 a6).2.2⟩

/-- The same for `transferV`, the transfer that the rest of the formal proof uses (field `near` of
`Profile`). -/
theorem lemma_freeze_transfer (m : ℕ) (hm : 1 ≤ m) {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ K' c' N₀ : ℝ, 0 < K' ∧ 0 < c' ∧ c' ≤ c ∧ ∀ (ν : ℤ → ℚ) (b a r : ℕ) (N : ℝ), N₀ ≤ N → N ^ 2 ≤ K * b →
      N ≤ K * (r + 1) →
      (∀ k ∈ Icc 1 m, ∀ j : ℕ, j ≤ r + 1 → (j : ℝ) ≤ c * N → |frzZ ν b m a r k j| ≤ K / N) →
      ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ c' * N →
        |transferV ν b m a r m (i - 1) - (i : ℝ) ^ (-(3 / 2) : ℝ) * (m / √2)| ≤
          K' * ((i : ℝ) ^ (-(3 / 2) : ℝ) * (i / N + 1 / i)) := by
  obtain ⟨K', c', N₀, h1, h2, h3, h⟩ := freeze_core m hm hK hc
  refine ⟨K', c', N₀, h1, h2, h3, fun ν b a r N a1 a2 a3 a4 i a5 a6 => ?_⟩
  obtain ⟨-, e, b1⟩ := h ν b a r N a1 a2 a3 a4 i a5 a6
  rw [e]; exact b1

end LowerDegrees

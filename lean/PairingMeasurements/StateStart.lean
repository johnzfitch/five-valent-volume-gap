/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: in a good order of the outer spins an eigenvector is, in every sector, an exact wave in the pair `(1, 2)`, up to
a small error in the bands (`start_near`).
-/
import PairingMeasurements.StateModel
import PairingMeasurements.StateEw
import ThreePairings.Levels
import ThreePairings.WordScale
import ConservedQuantity.MiddleFlat
import TwoReflections.CountCluster
import TwoReflections.CountFlip

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip TwoReflections TwoReflections.Mode PhaseRule
open ConservedQuantity.Middle (nu site_pos alphaW betaW norm_alphaW norm_betaW flat_wave)
open VolumeGap hiding ph ph_mul

/-- Alternating signs exchange the two columns. -/
lemma dia_col (S R : ℕ) (s : ℝ) (k : ℕ) (q : ℤ × ℤ) :
    ((-1 : ℂ) ^ (k * dia S q)) * Middle.col S R s (q.1 - q.2) = Middle.col S R ((-1) ^ k * s) (q.1 - q.2) := by
  unfold Middle.col
  split_ifs with h
  · have e : ((S + (q.1 - q.2)) / 2).toNat = dia S q := by unfold dia; congr 2; ring
    rw [e, mul_pow, ← pow_mul]; push_cast; ring
  · rw [mul_zero]

lemma wf_wave (S R : ℕ) (p : ℝ) (α β : ℂ) {q : ℤ × ℤ} (hq : 0 < nu q) : Middle.wave S R p α β q = α * wf p (nu q) * Middle.col S R 1 (q.1 - q.2) + β * wf (-p) (nu q) * Middle.col S R (-1) (q.1 - q.2) := by
  unfold Middle.wave wf
  rw [Real.rpow_neg hq.le, ← Real.sqrt_eq_rpow]; ring

/-- `F` is, up to the gauge, a wave with two columns. -/
def IsWaveF (S R : ℕ) (M C σ p : ℝ) (α β : ℂ) (F : ℤ × ℤ → ℂ) (q : ℤ × ℤ) : Prop :=
  ‖star (chi S q) * F q - (α * wf p (nu q) * Middle.col S R σ (q.1 - q.2) + β * wf (-p) (nu q) * Middle.col S R (-σ) (q.1 - q.2))‖ ≤ C * (1 / nu q + 1 / √M)

/-- **The wave of an eigenvector on the grid**, in a good order. -/
theorem start_core {S m dn : ℕ} {lam : ℤ} {d : Fin 4 → ℕ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (hp : HasPattern m dn lam (d 0) (d 1) (d 2) (d 3)) (i : ℕ) :
    ∃ (R : ℕ) (C A : ℝ), 0 < R ∧ R ≤ S ∧ R % 2 = S % 2 ∧ 0 ≤ C ∧ 0 ≤ A ∧ ∀ᶠ b in atTop, ∀ (k : ℕ) (u : gridSite S (b + d 0) (b + d 1) (b + d 2) (b + d 3) → ℂ), ∑ s, ‖u s‖ ^ 2 = 1 →
      (∀ s : gridSite S (b + d 0) (b + d 1) (b + d 2) (b + d 3), ∑ s' : gridSite S (b + d 0) (b + d 1) (b + d 2) (b + d 3), (gridMatrix 2 2 S (b + d 0) (b + d 1) (b + d 2) (b + d 3) s s' : ℂ) * ((-1) ^ (k * dia S s') * u s') =
        level (gridMatrix 2 2 S (b + d 0) (b + d 1) (b + d 2) (b + d 3)) i * ((-1) ^ (k * dia S s) * u s)) →
      ∃ (σ p : ℝ) (α β g : ℂ) (F : ℤ × ℤ → ℂ), (σ = 1 ∨ σ = -1) ∧ |p| ≤ 1 ∧ |p| * bigL d b ≤ A ∧ ‖α‖ = 1 ∧ ‖β‖ = 1 ∧ ‖g‖ ≤ 1 / √(bigL d b) ∧
        (∀ q ∈ gridSite S (b + d 0) (b + d 1) (b + d 2) (b + d 3), IsWaveF S R (bigM d b) C σ p α β F q) ∧
        ∑ s : gridSite S (b + d 0) (b + d 1) (b + d 2) (b + d 3), ‖u s - g * F s‖ ^ 2 ≤ C * bigM d b ^ (-(1 / 4) : ℝ) := by
  obtain ⟨e, -, -, h⟩ := Count.cluster_wave (m := m) (lam := lam) hS hn hpar hmn
  obtain ⟨J, -, C, hC, B₀, h⟩ := h i
  obtain ⟨hR0, hR, hR2⟩ := (e i).2
  have hL := Real.tendsto_log_atTop.comp (ThreePairings.Word.bigM_tendsto d)
  obtain ⟨h0, -, K, hK0, hK⟩ := Count.psi_facts S m dn lam (e i).1.1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Real.pi * ((e i).1.2 + 1 - delta m dn lam (e i).1.1 / 2) := ⟨_, rfl⟩
  refine ⟨(e i).1.1, 2 * (√C + 1) + C, |T| + K, hR0, hR, hR2, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop B₀, hL.eventually_ge_atTop (C + 1), eventually_ge_atTop 1] with b hb hbL hb1 k u hu2 hu3
  have hbL' : C + 1 ≤ Real.log (bigM d b) := hbL
  obtain ⟨-, p, hp0, heq, -, W, hW, -, -, hN, hu, -⟩ := h (b + d 0) (b + d 1) (b + d 2) (b + d 3) (pattern_shift hp b) (hb.trans le_secondSmallest) (bigM d b) rfl
  have hLp : 0 < bigL d b := by unfold bigL; linarith
  have hM1 : 0 < bigM d b := by
    by_contra hc
    have h1 : Real.log (bigM d b) = Real.log (-(bigM d b)) := (Real.log_neg_eq_log _).symm
    have h2 : (0 : ℝ) ≤ HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) := Nat.cast_nonneg _
    unfold bigM at hc; linarith
  obtain ⟨N, hN'⟩ : ∃ N : ℝ, N = ∑ s : gridSite S (b + d 0) (b + d 1) (b + d 2) (b + d 3), ‖W s‖ ^ 2 := ⟨_, rfl⟩
  rw [← hN'] at hN hu
  have hNL : bigL d b ≤ N := by
    have h1 := (abs_le.1 hN).1
    have h2 := kappa_pos S (e i).1.1
    have h3 : Real.log (bigM d b) ≤ kappa S (e i).1.1 * Real.log (bigM d b) := le_mul_of_one_le_left (by linarith) h2
    unfold bigL; linarith
  have sg : ∀ n : ℕ, ‖(-1 : ℂ) ^ n‖ = 1 := fun n => by rw [norm_pow, norm_neg, norm_one, one_pow]
  have sq : ∀ n : ℕ, (-1 : ℂ) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  obtain ⟨ζ, z1, z2⟩ := hu (fun s => (-1) ^ (k * dia S s) * u s) hu3 ((sum_congr rfl fun s _ => by rw [norm_mul, sg, one_mul]).trans hu2)
  have hN0 : 0 < N := hLp.trans_le hNL
  refine ⟨(-1) ^ k, p, alphaW S (e i).1.1 lam p (bigM d b), betaW p (bigM d b), ζ * ((√N)⁻¹ : ℝ), fun q => (-1) ^ (k * dia S q) * W q, ?_, ?_, ?_,
    norm_alphaW _ _ _ hp0.1 _, norm_betaW _ _, ?_, fun q hq => ?_, ?_⟩
  · rcases Nat.even_or_odd k with hk | hk
    · exact Or.inl hk.neg_one_pow
    · exact Or.inr hk.neg_one_pow
  · rw [abs_of_pos hp0.1]; exact hp0.2.le
  · rw [abs_of_pos hp0.1]
    have h5 := hK 0 ⟨le_rfl, zero_le_one⟩ p ⟨hp0.1.le, hp0.2.le⟩
    rw [h0, sub_zero, sub_zero, abs_of_pos hp0.1] at h5
    have h6 : p * bigL d b = T - Count.psi S m dn lam (e i).1.1 p := by unfold Count.psi bigL; rw [hT]; linarith
    rw [h6]
    have h7 : K * p ≤ K := mul_le_of_le_one_right hK0.le hp0.2.le
    linarith [le_abs_self T, (abs_le.1 h5).1]
  · rw [norm_mul, z1, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
    exact inv_anti₀ (Real.sqrt_pos.2 hLp) (Real.sqrt_le_sqrt hNL)
  · have hnu : 1 / 2 < nu q := site_pos hS hq
    have hnu0 : 0 < nu q := by linarith
    have w1 := flat_wave hS (e i).1.1 lam p hM1 hq
    have e1 : (alphaW S (e i).1.1 lam p (bigM d b)) * wf p (nu q) * Middle.col S (e i).1.1 ((-1) ^ k) (q.1 - q.2) + betaW p (bigM d b) * wf (-p) (nu q) * Middle.col S (e i).1.1 (-(-1) ^ k) (q.1 - q.2) =
        star (chi S q) * ((-1) ^ (k * dia S q) * flat S (e i).1.1 lam p (bigM d b) q) := by
      have c1 := dia_col S (e i).1.1 1 k q
      have c2 := dia_col S (e i).1.1 (-1) k q
      rw [mul_one] at c1
      rw [mul_neg_one] at c2
      rw [wf_wave S _ p _ _ hnu0] at w1
      rw [← c1, ← c2]; linear_combination (-(-1) ^ (k * dia S q)) * w1
    have hchi : ‖star (chi S q)‖ = 1 := by rw [norm_star]; unfold ConservedQuantity.chi; rw [norm_pow, Complex.norm_I, one_pow]
    change ‖star (chi S q) * ((-1) ^ (k * dia S q) * W q) - _‖ ≤ _
    rw [e1, ← mul_sub, ← mul_sub, norm_mul, norm_mul, hchi, sg, one_mul, one_mul]
    have h5 := hW q hq
    have h6 : Mode.row q = nu q := by unfold Mode.row Middle.nu; ring
    rw [h6] at h5
    have h7 : nu q ^ (-(5 / 2) : ℝ) ≤ 4 * (1 / nu q) ^ 2 := by
      have h8 : nu q ^ (-(5 / 2) : ℝ) = (1 / nu q) ^ 2 * (√(nu q))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hnu0.le, one_div, ← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hnu0.le, ← Real.rpow_add hnu0]; norm_num
      have h9 : (√(nu q))⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (Real.sqrt_pos.2 hnu0) (by norm_num)]
        exact Real.le_sqrt_of_sq_le (by linarith)
      rw [h8, mul_comm]; exact mul_le_mul_of_nonneg_right h9 (sq_nonneg _)
    have t0 : 0 ≤ 1 / nu q := by positivity
    have t1 : 0 ≤ 1 / √(bigM d b) := by positivity
    have t2 : (1 / √(bigM d b)) ^ 2 = 1 / bigM d b := by rw [div_pow, one_pow, Real.sq_sqrt hM1.le]
    refine le_of_sq_le_sq (h5.trans ?_) (by positivity)
    rw [← t2]
    calc C * (nu q ^ (-(5 / 2) : ℝ) + (1 / √(bigM d b)) ^ 2) ≤ C * (4 * (1 / nu q + 1 / √(bigM d b)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hC
          nlinarith [mul_nonneg t0 t1, sq_nonneg (1 / √(bigM d b))]
      _ = (2 * √C * (1 / nu q + 1 / √(bigM d b))) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hC]; ring
      _ ≤ _ := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
  · have hMp : 0 ≤ bigM d b ^ (-(1 / 4) : ℝ) := by positivity
    refine le_trans (le_of_eq (sum_congr rfl fun s _ => ?_)) (z2.trans (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg C]) hMp))
    congr 1
    rw [← one_mul ‖u s - _‖, ← sg (k * dia S s), ← norm_mul]
    congr 1
    linear_combination (-(ζ * ((√N)⁻¹ : ℝ) * W s.1)) * sq (k * dia S s)

end PairingMeasurements.StateSite

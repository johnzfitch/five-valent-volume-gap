/-
"The Cost of Lower Degrees in the Five-Spin Problem", Theorem 1.1 (the five-spin bound `q ≥ c_m J B^{1/4}`):
from the preimages on the sources to the eigenvalues of the grid matrix.
-/
import LowerDegrees.SpinRow
import UniformGap.ReductionPair
import UniformGap.FreeRow
import VolumeGap.Permute

namespace LowerDegrees

open Matrix Finset Module.End UniformGap ThreeSpin SharpSlope UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

/-- The spins in the order `b, b + 2m, a, d`. -/
def spinCfg (S a b m d : ℕ) : Spins := ⟨S, b, b + 2 * m, a, d⟩

variable {S a b m d : ℕ}

theorem spin_pt (had : a ≤ d) (i j : ℕ) :
    (spinCfg S a b m d).rowPt i j = (2 * (m : ℤ) + 2 * i, ((d - a : ℕ) : ℤ) + 2 * j) := by
  unfold Spins.rowPt spinCfg
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [show (b : ℤ) - (b + 2 * m : ℕ) = -(2 * m) by push_cast; ring, abs_neg, abs_of_nonneg (by positivity)]
  · dsimp only
    rw [abs_sub_comm, abs_of_nonneg (by omega)]; omega

theorem spin_n1 : (spinCfg S a b m d).rowN₁ = b + 1 := by unfold Spins.rowN₁ spinCfg; dsimp only; omega
theorem spin_n2 (had : a ≤ d) : (spinCfg S a b m d).rowN₂ = a + 1 := by
  unfold Spins.rowN₂ spinCfg; dsimp only; omega
theorem spin_cm : (spinCfg S a b m d).m = m := by
  unfold Spins.m spinCfg
  dsimp only
  rw [show (b : ℝ) - (b + 2 * m : ℕ) = -(2 * m) by push_cast; ring, abs_neg, abs_of_nonneg (by positivity)]
  ring
theorem spin_cn (had : a ≤ d) : (spinCfg S a b m d).n = ((d - a : ℕ) : ℝ) / 2 := by
  unfold Spins.n spinCfg
  dsimp only
  rw [abs_sub_comm, abs_of_nonneg (by have : (a : ℝ) ≤ d := by exact_mod_cast had
                                      linarith), Nat.cast_sub had]

/-- The sites in the indices. -/
theorem spin_mem_sites (had : a ≤ d) (hp : (d - a) % 2 = S % 2) {i j : ℕ} (hi : i < b + 1) (hj : j < a + 1) :
    (spinCfg S a b m d).rowPt i j ∈ (spinCfg S a b m d).sites ↔ spinIn S m (d - a) i j := by
  rw [Spins.row_mem_sites, spin_pt had]
  unfold spinCfg spinIn
  dsimp only
  omega

/-- The size of the diagonal: `D² ≥ (J/4) min(ℓ(ℓ + 1), k(k + 1))^{1/4}`. -/
theorem spin_diag (hS : 1 ≤ S) (had : a ≤ d) {i j : ℕ}
    (hs : (spinCfg S a b m d).rowPt i j ∈ (spinCfg S a b m d).sites) :
    (S : ℝ) / 8 * √√(spinW m (((d - a : ℕ) : ℝ) / 2) i j) ≤
      (spinCfg S a b m d).Dsq ((spinCfg S a b m d).rowPt i j) := by
  have h1 := (diag_bounds (c := spinCfg S a b m d) hS hs).1
  have h2 := rho_lower (c := spinCfg S a b m d) hS hs
  have ej : ex ((spinCfg S a b m d).rowPt i j) = m + i + 1 := by
    rw [spin_pt had]; unfold ex el; push_cast; ring
  have ek' : ew ((spinCfg S a b m d).rowPt i j) = ((d - a : ℕ) : ℝ) / 2 + j + 1 / 2 := by
    rw [spin_pt had]; unfold ew UniformGap.ek; push_cast; ring
  have eh : (spinCfg S a b m d).h = (S : ℝ) / 2 + 1 / 2 := rfl
  rw [ej, ek', eh] at h2
  set n : ℝ := ((d - a : ℕ) : ℝ) / 2 with hn
  have n0 : 0 ≤ n := by positivity
  set x : ℝ := m + i + 1 with hx
  set w : ℝ := n + j + 1 / 2 with hw
  set h : ℝ := (S : ℝ) / 2 + 1 / 2 with hh
  have x0 : 0 < x := by positivity
  have w0 : 0 < w := by positivity
  have h0 : 0 < h := by positivity
  set t := min x w with ht
  have t0 : 0 < t := lt_min x0 w0
  have hWt : √(spinW m n i j) ≤ t := by
    refine Real.sqrt_le_iff.2 ⟨t0.le, ?_⟩
    unfold spinW ThreeSpin.cas spinLam
    rcases le_total x w with hxw | hxw
    · rw [ht, min_eq_left hxw]
      refine (min_le_left _ _).trans ?_
      rw [hx]
      nlinarith [(by positivity : (0 : ℝ) ≤ (m : ℝ) + i)]
    · rw [ht, min_eq_right hxw]
      refine (min_le_right _ _).trans ?_
      rw [hw]
      nlinarith
  have key : h * √t ≤ (x + h) * √(min x (min w h)) := by
    rw [← min_assoc, ← ht]
    rcases le_total t h with hth | hth
    · rw [min_eq_left hth]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    · rw [min_eq_right hth]
      have s1 := Real.sq_sqrt h0.le
      have s2 := Real.sq_sqrt t0.le
      have s3 := Real.sqrt_pos.2 h0
      have s4 := Real.sqrt_pos.2 t0
      have hxt : t ≤ x := min_le_left _ _
      have : √h * √t ≤ x + h := by nlinarith [sq_nonneg (√h - √t)]
      calc h * √t = √h * √t * √h := by rw [mul_right_comm, ← sq, s1]
        _ ≤ _ := mul_le_mul_of_nonneg_right this s3.le
  have s5 : √√(spinW m n i j) ≤ √t := Real.sqrt_le_sqrt hWt
  have s6 : (S : ℝ) / 8 * √√(spinW m n i j) ≤ h / 4 * √t :=
    mul_le_mul (by rw [hh]; linarith) s5 (Real.sqrt_nonneg _) (by positivity)
  linarith

/-- The image under `Z` in the indices. -/
theorem spin_Z (had : a ≤ d) {v : ℤ × ℤ → ℝ} (hv : ∀ p ∉ (spinCfg S a b m d).sites, v p = 0)
    (i : Fin (b + 1)) (j : Fin (a + 1)) :
    (spinCfg S a b m d).Z v ((spinCfg S a b m d).rowPt i j) =
      genZ (starkLink (a + 1) (((d - a : ℕ) : ℝ) / 2)) b m a
        (Matrix.of fun i j => v ((spinCfg S a b m d).rowPt i j)) i j := by
  have e : ∀ i j : ℕ, v ((spinCfg S a b m d).rowPt i j) =
      ext0 (N := b + 1) (K := a + 1) (Matrix.of fun i j => v ((spinCfg S a b m d).rowPt i j)) i j := fun i j => by
    unfold ext0
    split_ifs with h
    · rfl
    · exact hv _ (pt_not_mem _ (by rw [spin_n1, spin_n2 had]; omega))
  rw [Spins.row_Z_pt, genZ_apply, spin_n1, spin_n2 had, spin_cm, spin_cn had]
  exact congrArg (fun w : ℕ → ℕ → ℝ => chainOp (starkLink (b + 1) m) (fun i => w i j) i +
    chainOp (starkLink (a + 1) (((d - a : ℕ) : ℝ) / 2)) (w i) j) (funext fun i => funext fun j => e i j)

/-- **Theorem 1.1.** -/
theorem spin_growth' {m : ℕ} (hm : 1 ≤ m) : ∃ κ : ℝ, 0 < κ ∧ ∀ S a b d : ℕ, 1 ≤ S → 1 ≤ a → a < b →
    (b - a) % 2 = 0 → b + 2 * m ≤ d → (S % 2 = 0 ∨ a + b + (b + 2 * m) ≤ S + d) →
    GapAtLeast (gridMatrix 2 2 S a b (b + 2 * m) d)
      (κ * ((S : ℝ) / 2) * ((b : ℝ) / 2) ^ ((1 : ℝ) / 4)) := by
  obtain ⟨K, hK, H⟩ := spin_preimage hm
  have sK := Real.sqrt_pos.2 hK
  refine ⟨1 / (2 * √K), by positivity, fun S a b d hS ha hab hpar hd hcase => ?_⟩
  have had : a ≤ d := by omega
  obtain ⟨σ, s0, s1, s2, s3⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 ∧ σ 3 = 3 := by
    decide +kernel
  have hperm := gap_perm S ![a, b, b + 2 * m, d] σ (1 / (2 * √K) * ((S : ℝ) / 2) * ((b : ℝ) / 2) ^ ((1 : ℝ) / 4))
  rw [s0, s1, s2, s3] at hperm
  refine hperm.1 ?_
  change GapAtLeast (gridMatrix 2 2 S b (b + 2 * m) a d) _
  intro μ' hμ' hμ0'
  -- the matrix with coefficients one
  obtain ⟨u, hu0, hu⟩ := hasEigenvalue_iff_mulVec.1 hμ'
  rw [gridMatrix_two, Matrix.smul_mulVec] at hu
  have hμ : HasEigenvalue (toLin' (gridMatrix 1 1 S b (b + 2 * m) a d)) (μ' / 2) := by
    refine hasEigenvalue_iff_mulVec.2 ⟨u, hu0, ?_⟩
    calc _ = (1 / 2 : ℝ) • ((2 : ℝ) • (gridMatrix 1 1 S b (b + 2 * m) a d *ᵥ u)) := by
          rw [smul_smul]; norm_num
      _ = _ := by rw [hu, smul_smul]; congr 1; ring
  have h0 : μ' / 2 ≠ 0 := div_ne_zero hμ0' two_ne_zero
  set μ := μ' / 2 with hμd
  have hμp := abs_pos.2 h0
  set c := spinCfg S a b m d with hc
  obtain ⟨v, e, v0, e0, v1, e1, hve, hev⟩ := red_singular (c := c) hμ h0
  have hp : (d - a) % 2 = S % 2 := by
    obtain ⟨p, -⟩ := Function.ne_iff.1 hu0
    have h1 := (Spins.row_mem_sites (c := c) (p := p.1)).1 p.2
    rw [hc] at h1
    unfold spinCfg at h1
    dsimp only at h1
    omega
  have hss : c.src ⊆ c.sites := filter_subset _ _
  have hts : c.tgt ⊆ c.sites := filter_subset _ _
  have hD : ∀ (i : Fin (b + 1)) (j : Fin (a + 1)), c.rowPt i j ∈ c.sites →
      (S : ℝ) / 8 * √√(spinW m (((d - a : ℕ) : ℝ) / 2) i j) ≤ c.Dsq (c.rowPt i j) := fun i j hs =>
    spin_diag hS had hs
  have hSp : (0 : ℝ) < S := by exact_mod_cast hS
  have a1 : (0 : ℝ) < (d - a : ℕ) := by exact_mod_cast (by omega : 0 < d - a)
  have hWp : ∀ i j : ℕ, 0 < √√(spinW m (((d - a : ℕ) : ℝ) / 2) i j) := fun i j => by
    refine Real.sqrt_pos.2 (Real.sqrt_pos.2 (lt_min (cas_pos hm i) ?_))
    unfold spinLam; positivity
  have hDp : ∀ p ∈ c.sites, 0 < c.Dsq p := fun p hp => by
    obtain ⟨i, hi, j, hj, rfl⟩ := c.row_sites_eq_pt hp
    rw [hc, spin_n1] at hi
    rw [hc, spin_n2 had] at hj
    exact lt_of_lt_of_le (mul_pos (by positivity) (hWp i j)) (hD ⟨i, hi⟩ ⟨j, hj⟩ hp)
  -- sums over sites
  have hsum : ∀ g : ℤ × ℤ → ℝ, (∀ p ∉ c.sites, g p = 0) →
      ∑ p ∈ c.sites, g p = ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), g (c.rowPt i j) := fun g hg => by
    rw [c.row_sum_sites_eq hg, hc, spin_n1, spin_n2 had, ← Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ range (a + 1), g ((spinCfg S a b m d).rowPt i j))]
    exact sum_congr rfl fun i _ => (Fin.sum_univ_eq_sum_range
      (fun j => g ((spinCfg S a b m d).rowPt i j)) (a + 1)).symm
  -- the sources
  have hsrc : ∀ (i : Fin (b + 1)) (j : Fin (a + 1)), c.rowPt i j ∈ c.src ↔ spinSrc S m (d - a) i j :=
    fun i j => by
    rw [Spins.row_mem_src, hc, spin_mem_sites had hp i.2 j.2, spin_pt had]
    unfold spinSrc
    refine and_congr_right fun hin => ?_
    unfold spinIn at hin
    unfold spinOdd spinCfg
    dsimp only
    omega
  set V : ℤ × ℤ → ℝ := fun p => √(c.Dsq p) * v p with hV
  have hV0 : ∀ p ∉ c.sites, V p = 0 := fun p hp => by
    rw [hV]; dsimp only; rw [v0 p fun h => hp (hss h), mul_zero]
  obtain ⟨φ, k1, k2, k3⟩ := H S a b d ha hab hpar hd hcase hp (Matrix.of fun i j => V (c.rowPt i j))
    (fun i j hs => by
      rw [of_apply, hV]; dsimp only
      rw [v0 _ fun h => hs ((hsrc i j).1 h), mul_zero])
  -- back to the lattice
  set F : ℤ × ℤ → ℝ := fun p => ext0 φ ((p.1 - 2 * m) / 2).toNat ((p.2 - (d - a : ℕ)) / 2).toNat with hF
  set f : ℤ × ℤ → ℝ := fun p => if p ∈ c.src then F p else 0 with hf
  have hfp : ∀ (i : Fin (b + 1)) (j : Fin (a + 1)), f (c.rowPt i j) = φ i j := fun i j => by
    have h1 : F (c.rowPt i j) = φ i j := by
      rw [← ext0_apply φ, hF, hc, spin_pt had]
      dsimp only
      congr 1 <;> omega
    rw [hf]
    dsimp only
    split_ifs with h
    · exact h1
    · exact (k1 i j fun hs => h ((hsrc i j).2 hs)).symm
  have hf0' : ∀ p ∉ c.src, f p = 0 := fun p hp => ite_eq_right hp
  have hf0 : ∀ p ∉ c.sites, f p = 0 := fun p hp => hf0' p fun h => hp (hss h)
  have hZ : ∀ p ∈ c.sites, c.Z f p = c.Z V p := fun p hp => by
    obtain ⟨i, hi, j, hj, rfl⟩ := c.row_sites_eq_pt hp
    rw [hc, spin_n1] at hi
    rw [hc, spin_n2 had] at hj
    have z1 := spin_Z had hf0 ⟨i, hi⟩ ⟨j, hj⟩
    have z2 := spin_Z had hV0 ⟨i, hi⟩ ⟨j, hj⟩
    have z3 : (Matrix.of fun (i : Fin (b + 1)) (j : Fin (a + 1)) => f ((spinCfg S a b m d).rowPt i j)) = φ := by
      ext i j; exact hfp i j
    rw [z3, k2] at z1
    exact z1.trans z2.symm
  -- the pairing of `v` with the new vector
  set g : ℤ × ℤ → ℝ := fun p => f p / √(c.Dsq p) with hg
  have e2 : ∑ p ∈ c.src, v p * g p = 1 := by
    refine mul_left_cancel₀ hμp.ne' ?_
    have t1 : |μ| * ∑ p ∈ c.src, v p * g p = ∑ p ∈ c.sites, f p * c.Z (fun q => √(c.Dsq q) * e q) p := by
      rw [← sum_subset hss fun p _ hp => by rw [hf0' p hp, zero_mul], mul_sum]
      refine sum_congr rfl fun p hp => ?_
      have := Real.sqrt_pos.2 (hDp p (hss hp))
      rw [← mul_assoc, ← hev p hp, hg]
      field_simp
    rw [t1, red_Z_symm hf0 (fun p hp => by rw [e0 p fun h => hp (hts h), mul_zero]), mul_one,
      ← sum_subset hts fun p _ hp => by rw [e0 p hp]; ring]
    calc _ = ∑ p ∈ c.tgt, |μ| * e p ^ 2 := sum_congr rfl fun p hp => by
          rw [hZ p (hts hp)]
          linear_combination e p * hve p hp
      _ = _ := by rw [← mul_sum, e1, mul_one]
  have e3 : 1 ≤ ∑ p ∈ c.src, g p ^ 2 := by
    have : 0 ≤ ∑ p ∈ c.src, (v p - g p) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ p ∈ c.src, (v p - g p) ^ 2 =
        ∑ p ∈ c.src, v p ^ 2 - 2 * ∑ p ∈ c.src, v p * g p + ∑ p ∈ c.src, g p ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by ring
    rw [h1, v1, e2] at this
    linarith
  -- the two weighted sums
  have e4 : ∑ p ∈ c.src, g p ^ 2 ≤ 8 / S *
      ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), φ i j ^ 2 / √√(spinW m (((d - a : ℕ) : ℝ) / 2) i j) := by
    rw [sum_subset hss fun p _ hp => by rw [hg]; dsimp only; rw [hf0' p hp]; simp,
      hsum _ fun p hp => by rw [hg]; dsimp only; rw [hf0 p hp]; simp, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have w := hWp i j
    rw [hg]
    dsimp only
    rw [hfp]
    by_cases hs : c.rowPt i j ∈ c.src
    · have h1 := hD i j (hss hs)
      have h2 := hDp _ (hss hs)
      rw [div_pow, Real.sq_sqrt h2.le]
      calc _ ≤ φ i j ^ 2 / ((S : ℝ) / 8 * √√(spinW m (((d - a : ℕ) : ℝ) / 2) i j)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h1
        _ = _ := by field_simp
    · rw [k1 i j fun h => hs ((hsrc i j).2 h)]; simp
  have e5 : ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), √√(spinW m (((d - a : ℕ) : ℝ) / 2) i j) *
      genZ (starkLink (a + 1) (((d - a : ℕ) : ℝ) / 2)) b m a (Matrix.of fun i j => V (c.rowPt i j)) i j ^ 2 ≤
      8 / S * μ ^ 2 := by
    have t1 : ∑ p ∈ c.sites, (if p ∈ c.tgt then (|μ| * e p) ^ 2 else 0) = μ ^ 2 := by
      rw [← sum_subset hts fun p _ hp => ite_eq_right hp]
      calc _ = ∑ p ∈ c.tgt, μ ^ 2 * e p ^ 2 := sum_congr rfl fun p hp => by
            rw [ite_eq_left hp, mul_pow, sq_abs]
        _ = _ := by rw [← mul_sum, e1, mul_one]
    rw [← t1, hsum _ fun p hp => ite_eq_right fun h => hp (hts h), mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have w := hWp i j
    by_cases ht : c.rowPt i j ∈ c.tgt
    · rw [ite_eq_left ht, ← hve _ ht]
      have h1 := hD i j (hts ht)
      have h2 := hDp _ (hts ht)
      have z := spin_Z had hV0 i j
      have z' : genZ (starkLink (a + 1) (((d - a : ℕ) : ℝ) / 2)) b m a
          (Matrix.of fun i j => V (c.rowPt i j)) i j = c.Z V (c.rowPt i j) := z.symm
      rw [z', mul_pow, Real.sq_sqrt h2.le, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [div_mul_eq_mul_div, le_div_iff₀ hSp]
      linarith
    · rw [ite_eq_right ht, mul_zero, spin_image (S := S) (N := d - a) ?_ hp ?_ i j ?_]
      · simp
      · rcases hcase with h | h
        · exact Or.inl ⟨(b - a) / 2, (d - b - 2 * m) / 2, by omega, by omega⟩
        · exact Or.inr (by omega)
      · intro i j hs
        rw [of_apply, hV]; dsimp only
        rw [v0 _ fun h => hs ((hsrc i j).1 h), mul_zero]
      · rintro ⟨t2, t3⟩
        refine ht (c.row_mem_tgt.2 ⟨(spin_mem_sites had hp i.2 j.2).2 t2, ?_⟩)
        rw [hc, spin_pt had]
        unfold spinEven at t3
        unfold spinCfg
        dsimp only
        omega
  -- the constants
  have hB : (0 : ℝ) < b + 1 := by positivity
  have sB := Real.sqrt_pos.2 hB
  have fin1 : 1 ≤ 8 / S * (K / √(b + 1) * (8 / S * μ ^ 2)) :=
    e3.trans (e4.trans (mul_le_mul_of_nonneg_left (k3.trans (mul_le_mul_of_nonneg_left e5 (by positivity)))
      (by positivity)))
  have fin2 : (S : ℝ) ^ 2 * √(b + 1) ≤ 64 * K * μ ^ 2 := by
    have : 8 / S * (K / √(b + 1) * (8 / S * μ ^ 2)) = 64 * K * μ ^ 2 / ((S : ℝ) ^ 2 * √(b + 1)) := by
      field_simp; ring
    rw [this, le_div_iff₀ (by positivity), one_mul] at fin1
    exact fin1
  have hr : ((b : ℝ) / 2) ^ ((1 : ℝ) / 4) ≤ √√(b + 1) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hB.le]
    norm_num
    exact Real.rpow_le_rpow (by positivity) (by linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]) (by norm_num)
  have fin3 : (S : ℝ) * √√(b + 1) ≤ 8 * √K * |μ| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, mul_pow, sq_abs, Real.sq_sqrt sB.le, Real.sq_sqrt hK.le]
    linarith
  have hμ2 : |μ'| = 2 * |μ| := by
    rw [hμd, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
  rw [hμ2]
  calc _ ≤ 1 / (2 * √K) * ((S : ℝ) / 2) * √√(b + 1) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (S : ℝ) * √√(b + 1) / (4 * √K) := by field_simp; ring
    _ ≤ 8 * √K * |μ| / (4 * √K) := div_le_div_of_nonneg_right fin3 (by positivity)
    _ = _ := by field_simp; ring

end LowerDegrees

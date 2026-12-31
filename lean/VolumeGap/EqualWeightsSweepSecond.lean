/-
The slices `j₁ = 3/2` and `j₁ = 2`, small legs: the second chain from a successful run of the checker.
-/
import VolumeGap.EqualWeightsSweepSound

namespace VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

lemma enZ_pos (hS : S = 3 ∨ S = 4) {B : ℤ} (hB : 3 ≤ B) : 0 < edZ S B ∧ 0 < enZ S B ∧
    tE1 (S / 2) ((B : ℝ) / 2) = ((enZ S B : ℤ) : ℝ) / ((edZ S B : ℤ) : ℝ) := by
  have h3 : (3 : ℝ) ≤ B := by exact_mod_cast hB
  rcases hS with rfl | rfl
  · have : nnB (((3 : ℕ) : ℤ) - 4) = false := by decide +kernel
    unfold enZ edZ
    rw [this, Bool.cond_false, Bool.cond_false]
    refine ⟨by omega, by omega, ?_⟩
    rw [show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num, tE1_three]
    push_cast
    field_simp
  · have : nnB (((4 : ℕ) : ℤ) - 4) = true := by decide +kernel
    unfold enZ edZ
    rw [this, Bool.cond_true, Bool.cond_true]
    refine ⟨mul_pos (by omega) (by omega), mul_pos (by omega) (by omega), ?_⟩
    rw [show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num, tE1_two]
    push_cast
    congr 1 <;> ring

set_option maxHeartbeats 800000 in
/-- The second chain from a run. -/
theorem second_sweep (hS : S = 3 ∨ S = 4) {ex : Bool} {g : ℝ} {G m N1 M M' e1 e2 B0 : ℤ}
    (hg2 : ∀ ε x : ℝ, 0 ≤ ε → (G : ℝ) / 1000 * (1 + ε) ≤ x → g ^ 2 * (1 + ε) ≤ 24 * (S / 2 - 1 : ℝ) * x)
    (hm : (a₂ : ℤ) - a₃ = m ∨ (a₃ : ℤ) - a₂ = m) (hM' : (a₄ : ℤ) - a₅ = M' ∨ (a₅ : ℤ) - a₄ = M')
    (hm0 : 0 ≤ m) (hN1 : (a₄ : ℤ) + a₅ + 2 ≤ N1) (hM0 : 0 ≤ M) (hM : M ≤ M')
    (h1 : 0 < e1) (h2 : 0 < e2) (hB0 : 3 ≤ B0) (hMB : M ≤ B0 + S - 4) (hmB : m ≤ B0)
    (hcol : ∀ B, ColX S a₂ a₃ a₄ a₅ B → B0 ≤ B ∧ (B - B0) % 2 = 0)
    (hex : ex = false ∨ N1 = a₄ + a₅ + 2 ∧ M = M' ∧
      ∀ i : ℕ, ColX S a₂ a₃ a₄ a₅ (B0 + 2 * i + 2) → ColX S a₂ a₃ a₄ a₅ (B0 + 2 * i))
    (hc : swX ex S G (a₂ + a₃ + 2) m N1 M e1 e2 B0 = true) :
    SecondChain S a₂ a₃ a₄ a₅ g (e1 / e2) := by
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = a₂ + a₃ + 2 := ⟨_, rfl⟩
  obtain ⟨N, hN'⟩ : ∃ N : ℤ, N = a₄ + a₅ + 2 := ⟨_, rfl⟩
  have hS1 : (S : ℤ) = 3 ∨ (S : ℤ) = 4 := by rcases hS with rfl | rfl <;> simp
  rw [← hv] at hc
  rw [← hN'] at hN1 hex
  have hBd : ∀ B, ColX S a₂ a₃ a₄ a₅ B → 3 ≤ B ∧ m ≤ B ∧ B ≤ v - 2 ∧ M' ≤ B + S - 6 ∧ B ≤ N - S + 4 := fun B hB => by
    have := mem_gridSite.1 hB
    dsimp only at this
    have := hcol B hB
    omega
  simp only [swX, fI_eq] at hc
  cases hl : nnB (min (v - 2) (N1 - S + 4) - B0)
  · have hl' : ¬0 ≤ min (v - 2) (N1 - S + 4) - B0 := fun h0 => by rw [nnB_iff.2 h0] at hl; exact absurd hl (by simp)
    have hno : ∀ B, ¬ColX S a₂ a₃ a₄ a₅ B := fun B hB => by
      have := hBd B hB
      have := hcol B hB
      omega
    exact ⟨0, 0, fun B hB => absurd hB (hno _), fun B hB => absurd hB (hno _), fun B hB => absurd hB (hno _)⟩
  rw [hl, Bool.cond_true] at hc
  have n1 : nSq a₂ a₃ = (v : ℝ) ^ 2 / 4 := by rw [nSq_v, hv]
  have n2 : nSq a₄ a₅ = (N : ℝ) ^ 2 / 4 := by rw [nSq_v, hN']
  have m1 : mSq a₂ a₃ = (m : ℝ) ^ 2 / 4 := mSq_v hm
  have m2 : mSq a₄ a₅ = (M' : ℝ) ^ 2 / 4 := mSq_v hM'
  have hP : ∀ B : ℤ, rowP1 S a₂ a₃ (B / 2) =
      ((B : ℝ) + S) * (B - 1) / ((B + 1) * (B + 3)) * (((zT v m (B + 2) : ℤ) : ℝ) / 16) := fun B => by
    have t := tP_zT v m (B + 2)
    push_cast at t
    unfold rowP1 tR1
    rw [n1, m1, show (B : ℝ) / 2 + 1 = (B + 2) / 2 by ring, t]
    congr 2 <;> ring
  have hQ : ∀ B : ℤ, 3 ≤ B → rowQ1 S a₄ a₅ (B / 2) =
      ((enZ S B : ℤ) : ℝ) / ((edZ S B : ℤ) : ℝ) * (((zT N M' (B + S - 4) : ℤ) : ℝ) / 16) := fun B hB => by
    have t := tP_zT N M' (B + S - 4)
    push_cast at t
    unfold rowQ1
    rw [n2, m2, show (B : ℝ) / 2 + (S / 2 - 2) = (B + S - 4) / 2 by ring, t, (enZ_pos hS hB).2.2]
  have hSr : (3 : ℝ) ≤ S := by rcases hS with rfl | rfl <;> norm_num
  obtain ⟨u, w, l1, l2, l3⟩ := run_links hc (Col := ColX S a₂ a₃ a₄ a₅) (q := fun B => rowQ1 S a₄ a₅ (B / 2))
    (p := fun B => rowP1 S a₂ a₃ (B / 2)) (fun B hB => by
      have h3 := hBd B hB
      have h4 := hcol B hB
      exact ⟨((B - B0) / 2).toNat, by omega, by omega⟩)
    (fun B hB => (enZ_pos hS (hB0.trans hB)).1) (fun B hB => mul_pos (by omega) (by omega)) (fun B hB hB' => by
      have a1 : 0 ≤ N1 * N1 - (B + S - 4) * (B + S - 4) := by nlinarith [show B + S - 4 ≤ N1 by omega]
      have a2 : 0 ≤ (B + S - 4) * (B + S - 4) - M * M := by nlinarith [show M ≤ B + S - 4 by omega]
      have := mul_nonneg a1 a2
      unfold zT
      exact mul_nonneg (by linarith) (enZ_pos hS (hB0.trans hB)).2.1.le) (fun B hB => by
      obtain ⟨h3, h4, h5, h6, h7⟩ := hBd B hB
      have h8 : 0 ≤ M' := hM0.trans hM
      have z0 : 0 ≤ zT N M' (B + S - 4) := mul_nonneg (by nlinarith) (by nlinarith)
      have z1 : zT N M' (B + S - 4) ≤ zT N1 M (B + S - 4) :=
        zT_mono (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      have z0' : (0 : ℝ) ≤ ((zT N M' (B + S - 4) : ℤ) : ℝ) := by exact_mod_cast z0
      have z1' : ((zT N M' (B + S - 4) : ℤ) : ℝ) ≤ ((zT N1 M (B + S - 4) : ℤ) : ℝ) := by exact_mod_cast z1
      obtain ⟨p1, p2, -⟩ := enZ_pos hS h3
      have p1' : (0 : ℝ) < ((edZ S B : ℤ) : ℝ) := by exact_mod_cast p1
      have p2' : (0 : ℝ) < ((enZ S B : ℤ) : ℝ) := by exact_mod_cast p2
      simp only [hQ B h3]
      rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
      refine ⟨by positivity, ?_⟩
      rw [show 64 * (((enZ S B : ℤ) : ℝ) / ((edZ S B : ℤ) : ℝ) * (((zT N M' (B + S - 4) : ℤ) : ℝ) / 16)) =
        4 * ((zT N M' (B + S - 4) : ℤ) : ℝ) * ((enZ S B : ℤ) : ℝ) / ((edZ S B : ℤ) : ℝ) by ring]
      gcongr)
    (fun he => by
      rcases hex with h0 | ⟨h0, h3, h4⟩
      · rw [he] at h0; exact absurd h0 (by simp)
      · refine ⟨fun B hB => ?_, h4⟩
        simp only [hQ B (hBd B hB).1]
        rw [h0, h3, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]; ring)
    (fun B hB hB2 => by
      obtain ⟨h3, h4, h5, h6, h7⟩ := hBd _ hB2
      have h3' : (3 : ℝ) ≤ B := by exact_mod_cast hB0.trans hB
      have z0 : 0 ≤ zT v m (B + 2) := mul_nonneg (by nlinarith) (by nlinarith)
      have z0' : (0 : ℝ) ≤ ((zT v m (B + 2) : ℤ) : ℝ) := by exact_mod_cast z0
      have h9 : (0 : ℝ) ≤ B - 1 := by linarith
      simp only [hP]
      push_cast
      exact ⟨by ring, by positivity⟩)
    (fun hB => by
      have := ediv_le_real (x := 4 * zT v m B0 * ((B0 - 2 + S) * (B0 - 3))) (y := (B0 - 1) * (B0 + 1))
        (mul_pos (by omega) (by omega))
      refine this.trans (le_of_eq ?_)
      simp only [hP]
      rw [show B0 - 2 + 2 = B0 by ring]
      push_cast
      rw [show (B0 : ℝ) - 2 - 1 = B0 - 3 by ring, show (B0 : ℝ) - 2 + 1 = B0 - 1 by ring,
        show (B0 : ℝ) - 2 + 3 = B0 + 1 by ring]
      ring)
  refine ⟨u, w, fun B hB => ?_, fun B hB _ => (l2 B hB).le, fun B hB => hg2 _ _ ?_ ?_⟩
  · rcases l1 B hB with ⟨h3, h4, h5⟩ | ⟨h3, h4, -⟩
    · left
      intro x _ hx _
      rw [hx (hBd B h3).1]
      exact ⟨h4, h5⟩
    · exact Or.inr ⟨h3, h4⟩
  · have : (0 : ℝ) < e1 := by exact_mod_cast h1
    have : (0 : ℝ) < e2 := by exact_mod_cast h2
    positivity
  · rw [l3 B hB]
    have h1' : (0 : ℝ) < e1 := by exact_mod_cast h1
    have h2' : (0 : ℝ) < e2 := by exact_mod_cast h2
    have key := ediv_add_one_ge (x := 64 * G * (e1 + e2)) (y := 1000 * e1) (by positivity)
    have h := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ (e1 : ℝ) / e2 / 64)
    push_cast at h ⊢
    refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
    · field_simp; ring
    · ring

end VolumeGap

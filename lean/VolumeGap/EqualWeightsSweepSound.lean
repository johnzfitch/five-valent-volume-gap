/-
The slices `j₁ = 3/2` and `j₁ = 2`, small legs: the two chains from successful runs of the checker.
-/
import VolumeGap.EqualWeightsSweepReal

namespace VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

lemma zT_mono {N' M' N1 M x : ℤ} (hx : 0 ≤ N' * N' - x * x) (hN : N' * N' ≤ N1 * N1) (hM : M * M ≤ M' * M')
    (hM' : M' * M' ≤ x * x) : zT N' M' x ≤ zT N1 M x := by
  unfold zT
  exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)

lemma nSq_v (a b : ℕ) : nSq a b = ((((a : ℤ) + b + 2 : ℤ)) : ℝ) ^ 2 / 4 := by
  unfold nSq; push_cast; ring
lemma mSq_v {a b : ℕ} {m : ℤ} (h : (a : ℤ) - b = m ∨ (b : ℤ) - a = m) : mSq a b = (m : ℝ) ^ 2 / 4 := by
  unfold mSq
  rcases h with h | h
  · have : (m : ℝ) = a - b := by rw [← h]; push_cast; ring
    rw [this]; ring
  · have : (m : ℝ) = b - a := by rw [← h]; push_cast; ring
    rw [this]; ring

set_option maxHeartbeats 800000 in
/-- The first chain from a run. `m` and `M'` are the differences, `N0 ≤ a₄ + a₅ + 2 ≤ N1`, `M ≤ M'`. -/
theorem first_sweep (hS : S = 3 ∨ S = 4) {ex : Bool} {g : ℝ} {G m N0 N1 M M' e1 e2 B0 : ℤ}
    (hg1 : ∀ x : ℝ, (G : ℝ) / 1000 ≤ x → g ^ 2 ≤ 8 * (S / 2 : ℝ) * x)
    (hm : (a₂ : ℤ) - a₃ = m ∨ (a₃ : ℤ) - a₂ = m) (hM' : (a₄ : ℤ) - a₅ = M' ∨ (a₅ : ℤ) - a₄ = M')
    (hm0 : 0 ≤ m) (hN0 : 0 ≤ N0) (hN : N0 ≤ a₄ + a₅ + 2) (hN1 : (a₄ : ℤ) + a₅ + 2 ≤ N1) (hM0 : 0 ≤ M) (hM : M ≤ M')
    (h1 : 0 < e1) (h2 : 0 < e2) (hB0 : 2 ≤ B0 ∨ B0 = 1 ∧ m = 1) (hMB : M ≤ B0 + S - 2) (hmB : m ≤ B0)
    (hcol : ∀ B, ColA S a₂ a₃ a₄ a₅ B → B0 ≤ B ∧ (B - B0) % 2 = 0)
    (hex : ex = false ∧ 2 ≤ B0 ∨ N0 = a₄ + a₅ + 2 ∧ N1 = a₄ + a₅ + 2 ∧ M = M' ∧
      ∀ i : ℕ, ColA S a₂ a₃ a₄ a₅ (B0 + 2 * i + 2) → ColA S a₂ a₃ a₄ a₅ (B0 + 2 * i))
    (hc : swA ex S G (a₂ + a₃ + 2) m N0 N1 M e1 e2 B0 = true) :
    FirstChain S a₂ a₃ a₄ a₅ g (e1 / e2) := by
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = a₂ + a₃ + 2 := ⟨_, rfl⟩
  obtain ⟨N, hN'⟩ : ∃ N : ℤ, N = a₄ + a₅ + 2 := ⟨_, rfl⟩
  have hS1 : (S : ℤ) = 3 ∨ (S : ℤ) = 4 := by rcases hS with rfl | rfl <;> simp
  rw [← hv] at hc
  rw [← hN'] at hN hN1 hex
  have hBd : ∀ B, ColA S a₂ a₃ a₄ a₅ B → 1 ≤ B ∧ m ≤ B ∧ B ≤ v - 2 ∧ M' ≤ B + S - 2 ∧ B ≤ N - S := fun B hB => by
    have := mem_gridSite.1 hB
    dsimp only at this
    omega
  simp only [swA, fI_eq, Bool.and_eq_true, posB_iff] at hc
  obtain ⟨hd, hrun⟩ := hc
  cases hl : nnB (min (v - 2) (N1 - S) - B0)
  · -- no columns
    have hl' : ¬0 ≤ min (v - 2) (N1 - S) - B0 := fun h0 => by rw [nnB_iff.2 h0] at hl; exact absurd hl (by simp)
    have hno : ∀ B, ¬ColA S a₂ a₃ a₄ a₅ B := fun B hB => by
      have := hBd B hB
      have := hcol B hB
      omega
    exact ⟨0, 0, fun B hB => absurd hB (hno _), fun B hB => absurd hB (hno _), fun B hB => absurd hB (hno _)⟩
  rw [hl, Bool.cond_true] at hrun
  have n1 : nSq a₂ a₃ = (v : ℝ) ^ 2 / 4 := by rw [nSq_v, hv]
  have n2 : nSq a₄ a₅ = (N : ℝ) ^ 2 / 4 := by rw [nSq_v, hN']
  have m1 : mSq a₂ a₃ = (m : ℝ) ^ 2 / 4 := mSq_v hm
  have m2 : mSq a₄ a₅ = (M' : ℝ) ^ 2 / 4 := mSq_v hM'
  have hP : ∀ B : ℤ, rowP0 S a₂ a₃ (B / 2) = ((B : ℝ) + S + 2) / (B + 3) * (((zT v m (B + 2) : ℤ) : ℝ) / 16) := fun B => by
    have t := tP_zT v m (B + 2)
    push_cast at t
    unfold rowP0 tR0
    rw [n1, m1, show (B : ℝ) / 2 + 1 = (B + 2) / 2 by ring, t]
    congr 2 <;> ring
  have hQ : ∀ B : ℤ, rowQ0 S a₄ a₅ (B / 2) = (B : ℝ) / (B + S - 1) * (((zT N M' (B + S) : ℤ) : ℝ) / 16) := fun B => by
    have t := tP_zT N M' (B + S)
    push_cast at t
    unfold rowQ0 tE0
    rw [n2, m2, show (B : ℝ) / 2 + S / 2 = (B + S) / 2 by ring, t]
    congr 2 <;> ring
  have hSr : (3 : ℝ) ≤ S := by rcases hS with rfl | rfl <;> norm_num
  obtain ⟨u, w, l1, l2, l3⟩ := run_links hrun (Col := ColA S a₂ a₃ a₄ a₅) (q := fun B => rowQ0 S a₄ a₅ (B / 2))
    (p := fun B => rowP0 S a₂ a₃ (B / 2)) (fun B hB => by
      have h3 := hBd B hB
      have h4 := hcol B hB
      exact ⟨((B - B0) / 2).toNat, by omega, by omega⟩)
    (fun B hB => by omega) (fun B hB => by omega) (fun B hB hB' => by
      have a1 : 0 ≤ N1 * N1 - (B + S) * (B + S) := by nlinarith [show B + S ≤ N1 by omega]
      have a2 : 0 ≤ (B + S) * (B + S) - M * M := by nlinarith [show M ≤ B + S by omega]
      have := mul_nonneg a1 a2
      unfold zT
      exact mul_nonneg (by linarith) (by omega)) (fun B hB => by
      obtain ⟨h3, h4, h5, h6, h7⟩ := hBd B hB
      have h3' : (1 : ℝ) ≤ B := by exact_mod_cast h3
      have z0 : 0 ≤ zT N M' (B + S) := mul_nonneg (by nlinarith) (by nlinarith)
      have z1 : zT N M' (B + S) ≤ zT N1 M (B + S) :=
        zT_mono (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
      have z0' : (0 : ℝ) ≤ ((zT N M' (B + S) : ℤ) : ℝ) := by exact_mod_cast z0
      have z1' : ((zT N M' (B + S) : ℤ) : ℝ) ≤ ((zT N1 M (B + S) : ℤ) : ℝ) := by exact_mod_cast z1
      have hpos : (0 : ℝ) < B + S - 1 := by linarith
      simp only [hQ]
      push_cast
      refine ⟨by positivity, ?_⟩
      rw [show 64 * ((B : ℝ) / (B + S - 1) * (((zT N M' (B + S) : ℤ) : ℝ) / 16)) =
        4 * ((zT N M' (B + S) : ℤ) : ℝ) * B / (B + S - 1) by ring]
      gcongr)
    (fun he => by
      rcases hex with ⟨h0, -⟩ | ⟨-, h0, h3, h4⟩
      · rw [he] at h0; exact absurd h0 (by simp)
      · refine ⟨fun B hB => ?_, h4⟩
        simp only [hQ]
        rw [h0, h3]; push_cast; ring)
    (fun B hB hB2 => by
      obtain ⟨h3, h4, h5, h6, h7⟩ := hBd _ hB2
      have h3' : (0 : ℝ) ≤ B := by exact_mod_cast (show 0 ≤ B by omega)
      have z0 : 0 ≤ zT v m (B + 2) := mul_nonneg (by nlinarith) (by nlinarith)
      have z0' : (0 : ℝ) ≤ ((zT v m (B + 2) : ℤ) : ℝ) := by exact_mod_cast z0
      simp only [hP]
      push_cast
      exact ⟨by ring, by positivity⟩)
    (fun hB => by
      have hb : (0 : ℝ) < B0 := by exact_mod_cast (show 0 < B0 by omega)
      have := ediv_le_real (x := 4 * zT v m B0 * (B0 + S)) (y := B0 + 1) (by omega)
      refine this.trans (le_of_eq ?_)
      simp only [hP]
      rw [show B0 - 2 + 2 = B0 by ring]
      push_cast
      rw [show (B0 : ℝ) - 2 + S + 2 = B0 + S by ring, show (B0 : ℝ) - 2 + 3 = B0 + 1 by ring]
      ring)
  refine ⟨u, w, fun B hB => ?_, fun B hB _ => (l2 B hB).le, fun B hB => hg1 _ ?_⟩
  · rcases l1 B hB with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · exact Or.inl ⟨by have := hBd B h3; omega, h4, h5⟩
    · refine Or.inr ⟨h3, ?_⟩
      by_cases hB0' : 0 ≤ B
      · exact Or.inr ⟨hB0', h4⟩
      · left
        have h6 := hBd _ hB
        have h7 := hcol _ hB
        rw [h5 (by omega)]
        obtain ⟨hb1, hm1⟩ : B0 = 1 ∧ m = 1 := by omega
        rw [hb1, hm1]
        have : zT v 1 1 = 0 := by unfold zT; ring
        rw [this]; simp
  · rw [l3 B hB, n1, m1, n2, m2]
    obtain ⟨h3, h4, h5, h6, h7⟩ := hBd B hB
    refine (ndA_ge hS (v := v) (m := m) (N := N0) (M := M) h3 h2 hd).trans (sub_le_sub_left ?_ _)
    refine mul_le_mul_of_nonneg_left ?_ (by have : (0 : ℝ) < e1 := by exact_mod_cast h1
                                            have : (0 : ℝ) < e2 := by exact_mod_cast h2
                                            positivity)
    rcases hex with ⟨-, h0⟩ | ⟨h0, -, h8, -⟩
    · have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast h0.trans (hcol B hB).1
      have q1 : (N0 : ℝ) ≤ N := by exact_mod_cast hN
      have q2 : (M : ℝ) ≤ M' := by exact_mod_cast hM
      have q3 : (0 : ℝ) ≤ N0 := by exact_mod_cast hN0
      have q4 : (0 : ℝ) ≤ M := by exact_mod_cast hM0
      exact tLam_mono hS (by linarith) (by gcongr) (by gcongr) (by positivity) (by positivity)
    · rw [h0, h8]

end VolumeGap

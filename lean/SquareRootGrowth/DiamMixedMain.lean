/-
"Square-root growth for four outer spins of bounded diameter", Section 3: the localized moments for integral `J` and
two residues, `MixedMoments`.
-/
import SquareRootGrowth.DiamMixedPairing

namespace SquareRootGrowth.Diam

open Finset VolumeGap UniformGap

/-! ### The test function -/

/-- The truncation to `[-1, 1]`. -/
noncomputable def clp (x : ℝ) : ℝ := max (-1) (min 1 x)
/-- The cut-off: `1` on `[-1, 1]` and `0` outside `[-3/2, 3/2]`. -/
noncomputable def cut (x : ℝ) : ℝ := max 0 (min 1 (3 - 2 * |x|))

lemma clp_abs (x : ℝ) : |clp x| ≤ 1 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
lemma clp_eq {x : ℝ} (h : |x| ≤ 1) : clp x = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 h; unfold clp; rw [min_eq_right h2, max_eq_right h1]
lemma clp_lip (x y : ℝ) : |clp x - clp y| ≤ |x - y| := by
  unfold clp
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
lemma cut_abs (x : ℝ) : |cut x| ≤ 1 := by
  rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)
lemma cut_one {x : ℝ} (h : |x| ≤ 1) : cut x = 1 := by
  unfold cut; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
lemma cut_zero {x : ℝ} (h : cut x ≠ 0) : |x| ≤ 3 / 2 := by
  by_contra hc
  exact h (max_eq_left ((min_le_right _ _).trans (by linarith)))
lemma cut_lip (x y : ℝ) : |cut x - cut y| ≤ 2 * |x - y| := by
  unfold cut
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [show 3 - 2 * |x| - (3 - 2 * |y|) = -(2 * (|x| - |y|)) by ring, abs_neg, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le _ _) two_pos.le
lemma bump_lip (x y : ℝ) : |bump x - bump y| ≤ 4 * |x - y| := by
  unfold bump
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  rw [show 1 - |4 * x - 3| - (1 - |4 * y - 3|) = -(|4 * x - 3| - |4 * y - 3|) by ring, abs_neg]
  refine (abs_abs_sub_abs_le _ _).trans (le_of_eq ?_)
  rw [show 4 * x - 3 - (4 * y - 3) = 4 * (x - y) by ring, abs_mul]; norm_num
lemma bump_supp {x : ℝ} (h : bump x ≠ 0) : 1 / 2 ≤ x ∧ x ≤ 1 := by
  by_contra hc
  refine h (max_eq_left ?_)
  rcases not_and_or.1 hc with h1 | h1
  · linarith [neg_le_abs (4 * x - 3)]
  · linarith [le_abs_self (4 * x - 3)]

lemma prod_lip {a b a' b' : ℝ} (hb : |b| ≤ 1) (ha' : |a'| ≤ 1) : |a * b - a' * b'| ≤ |a - a'| + |b - b'| := by
  rw [show a * b - a' * b' = (a - a') * b + a' * (b - b') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb) (mul_le_of_le_one_left (abs_nonneg _) ha')

/-- The profile in the second label. -/
noncomputable def prf (j : ℕ) (x : ℝ) : ℝ := clp x ^ j * cut x

lemma prf_abs (j : ℕ) (x : ℝ) : |prf j x| ≤ 1 := by
  unfold prf; rw [abs_mul, abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (clp_abs x))).trans (cut_abs x)

lemma pow_lip (j : ℕ) (x y : ℝ) : |clp x ^ j - clp y ^ j| ≤ j * |x - y| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_succ]
    refine (prod_lip (clp_abs x) (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (clp_abs y))).trans ?_
    have := clp_lip x y
    push_cast; linarith

lemma prf_lip (j : ℕ) (x y : ℝ) : |prf j x - prf j y| ≤ (j + 2) * |x - y| := by
  unfold prf
  refine (prod_lip (cut_abs x) (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (clp_abs y))).trans ?_
  have := pow_lip j x y; have := cut_lip x y
  linarith

/-- The test function of the moment `j` at the scale `T`. -/
noncomputable def tst (T : ℝ) (J j k ℓ : ℕ) : ℝ := bump ((k : ℝ) / T) * prf j (((ℓ : ℝ) - J) / T)

lemma tst_test {δ κ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) {J j q : ℕ} (hj : j < q) (hκd : κ = (J : ℝ) + 1 / 2) (hκ : 8 ≤ κ) :
    Test ((q + 6) / δ) (min (δ / 2) (1 / 8)) 2 κ (tst (δ * κ) J j) := by
  have hκ0 : 0 < κ := by linarith
  have hT : 0 < δ * κ := by positivity
  have hTκ : δ * κ ≤ κ / 2 := by nlinarith
  have hjq : (j : ℝ) ≤ q := by exact_mod_cast hj.le
  have ba : ∀ x, |bump x| ≤ 1 := fun x => by rw [abs_of_nonneg (bump_nonneg x)]; exact bump_le_one x
  have hinv : 1 / (δ * κ) = 1 / δ / κ := by field_simp
  have hpos : 0 < 1 / (δ * κ) := by positivity
  have hm1 := mul_le_mul_of_nonneg_right (min_le_left (δ / 2) (1 / 8)) hκ0.le
  have hm2 := mul_le_mul_of_nonneg_right (min_le_right (δ / 2) (1 / 8)) hκ0.le
  have big : ∀ x : ℝ, x ≤ q + 6 → x * (1 / (δ * κ)) ≤ (q + 6) / δ / κ := fun x hx => by
    calc x * (1 / (δ * κ)) ≤ (q + 6) * (1 / (δ * κ)) := by gcongr
      _ = _ := by field_simp
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨fun k ℓ => ?_, fun k ℓ => ?_, fun k ℓ => ?_, fun k ℓ h => ?_, fun k ℓ h => ?_⟩
  · unfold tst; rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (ba _)).trans (prf_abs _ _)
  · unfold tst
    rw [← sub_mul, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (prf_abs _ _)).trans ((bump_lip _ _).trans ?_)
    rw [show ((k + 1 : ℕ) : ℝ) / (δ * κ) - k / (δ * κ) = 1 / (δ * κ) by push_cast; ring, abs_of_pos hpos]
    exact big 4 (by linarith)
  · unfold tst
    rw [← mul_sub, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (ba _)).trans ((prf_lip _ _ _).trans ?_)
    rw [show (((ℓ + 1 : ℕ) : ℝ) - J) / (δ * κ) - ((ℓ : ℝ) - J) / (δ * κ) = 1 / (δ * κ) by push_cast; ring, abs_of_pos hpos]
    exact big _ (by linarith)
  · obtain ⟨h1, h2⟩ := bump_supp (left_ne_zero_of_mul h)
    rw [le_div_iff₀ hT] at h1; rw [div_le_iff₀ hT] at h2
    constructor <;> linarith
  · have h1 := cut_zero (right_ne_zero_of_mul (right_ne_zero_of_mul h))
    rw [abs_div, abs_of_pos hT, div_le_iff₀ hT] at h1
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    constructor <;> linarith

/-- On the sources the test function is the one of the moment. -/
lemma tst_eq {T : ℝ} (hT : 0 < T) {J i l : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l) (hlJ : l ≤ J) (j : ℕ) :
    tst T J j (i + l - 1) (J + i - l) = bump (((i : ℝ) + l - 1) / T) * (((i : ℝ) - l) / T) ^ j := by
  have e1 : ((i + l - 1 : ℕ) : ℝ) = (i : ℝ) + l - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((J + i - l : ℕ) : ℝ) - J = (i : ℝ) - l := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  unfold tst
  rw [e1, e2]
  by_cases h : bump (((i : ℝ) + l - 1) / T) = 0
  · rw [h, zero_mul, zero_mul]
  have h2 := (bump_supp h).2
  rw [div_le_iff₀ hT] at h2
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h3 : |((i : ℝ) - l) / T| ≤ 1 := by
    rw [abs_div, abs_of_pos hT, div_le_one hT, abs_le]; constructor <;> linarith
  unfold prf; rw [clp_eq h3, cut_one h3, mul_one]

/-- **The moments for two residues.** -/
theorem mixedMoments (q D : ℕ) (Γ : ℝ) : MixedMoments q D Γ := by
  intro δ hδ hδ1 ε hε
  set G : ℝ := 2 * |Γ| + D + 1 with hGd
  have hG : 1 ≤ G := by have := abs_nonneg Γ; have : (0 : ℝ) ≤ D := Nat.cast_nonneg D; linarith
  have hα : 0 < min (δ / 2) (1 / 8) := lt_min (by positivity) (by norm_num)
  obtain ⟨C, hC⟩ := mixed_pairing D (L := (q + 6) / δ) (β := 2) (ε := ε * δ ^ 2) hG hα two_pos.le (by positivity)
  refine ⟨C / δ ^ 2, max (8 * G) (1 / min (δ / 2) (1 / 8)), fun c w hW hq hK hw hS2 h4 h2 j hj => ?_⟩
  have hc := hW.fit
  obtain ⟨f1, f2, f3⟩ := hc
  have hκG : 8 * G ≤ kap c := (le_max_left _ _).trans hK
  have hακ : 1 ≤ min (δ / 2) (1 / 8) * kap c := by
    have := (le_max_right _ _).trans hK
    rwa [div_le_iff₀ hα, mul_comm] at this
  have hκ0 := kap_pos c
  have hκd : kap c = ((c.S / 2 : ℕ) : ℝ) + 1 / 2 := by
    have : (c.S : ℝ) = 2 * ((c.S / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : c.S = 2 * (c.S / 2))
    unfold kap; rw [this]; ring
  obtain ⟨p, N', hp⟩ : ∃ p N', c.a₂ + c.a₃ + 2 = 2 * p + 2 * N' ∧ (c.a₂ = c.a₃ + 2 * p ∨ c.a₃ = c.a₂ + 2 * p) := by
    rcases le_total c.a₂ c.a₃ with h | h
    · exact ⟨(c.a₃ - c.a₂) / 2, c.a₂ + 1, by omega, by omega⟩
    · exact ⟨(c.a₂ - c.a₃) / 2, c.a₃ + 1, by omega, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, c.a₄ + c.a₅ + 2 = 2 * q + 2 * N ∧ (c.a₄ = c.a₅ + 2 * q ∨ c.a₅ = c.a₄ + 2 * q) := by
    rcases abs_cases ((c.a₄ : ℤ) - c.a₅) with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨c.a₅ + 1, by omega, by omega⟩
    · exact ⟨c.a₄ + 1, by omega, by omega⟩
  have hP : Par c (c.S / 2) q N p N' := ⟨by omega, hN.1, hN.2, hp.1, hp.2⟩
  have hpar : (N + N') % 2 = 1 := by omega
  have hb := hP.b
  have ha := hP.a
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hΓ := le_abs_self Γ
  have hΓ0 := abs_nonneg Γ
  have hκ2 : 1 ≤ kap c ^ 2 := one_le_pow₀ (by linarith)
  have hb0 : 0 ≤ (q : ℝ) + N := by positivity
  have ha0 : 0 ≤ (p : ℝ) + N' := by positivity
  have hab := abs_le.1 hW.ab
  rw [ha, hb] at hab
  have hup := hW.up; have hlo := hW.lo
  rw [hb] at hup hlo
  have u1 : (q : ℝ) + N ≤ |Γ| * kap c ^ 2 := hup.trans (by gcongr)
  have l1 : kap c ^ 2 ≤ |Γ| * ((q : ℝ) + N) := hlo.trans (by gcongr)
  have hSz : Size D G (kap c) N q := by
    refine ⟨u1.trans (by gcongr; linarith), l1.trans (by gcongr; linarith), ?_⟩
    have := hW.n_le; rw [hP.n] at this; exact_mod_cast this
  have hSz' : Size D G (kap c) N' p := by
    refine ⟨?_, ?_, ?_⟩
    · calc (p : ℝ) + N' ≤ |Γ| * kap c ^ 2 + D * kap c ^ 2 := by nlinarith
        _ = (|Γ| + D) * kap c ^ 2 := by ring
        _ ≤ _ := by gcongr; linarith
    · have h1 : kap c ^ 2 ≤ |Γ| * ((p : ℝ) + N') + |Γ| * D := by nlinarith
      have h2 : 2 * (|Γ| * D) ≤ kap c ^ 2 := by
        have : G * G ≤ kap c ^ 2 := by nlinarith
        have : 2 * (|Γ| * D) ≤ G * G := by rw [hGd]; nlinarith [mul_nonneg hΓ0 hD0]
        linarith
      calc kap c ^ 2 ≤ 2 * |Γ| * ((p : ℝ) + N') := by linarith
        _ ≤ _ := by gcongr; linarith
    · have := hW.m_le; rw [hP.m] at this; exact_mod_cast this
  have key := hC c (c.S / 2) q N p N' (kap c) w (tst (δ * kap c) (c.S / 2) j) hW.fit hP hpar hκd hκG hακ hSz hSz' hw
    (tst_test hδ hδ1 hj hκd (by linarith))
  have hT : 0 < δ * kap c := by positivity
  have e : ∑ s ∈ nds c, w s.1 s.2 * tst (δ * kap c) (c.S / 2) j (s.1 + s.2 - 1) (c.S / 2 + s.1 - s.2) =
      ∑ s ∈ nds c, bump (((s.1 : ℝ) + s.2 - 1) / (δ * kap c)) * (((s.1 : ℝ) - s.2) / (δ * kap c)) ^ j * w s.1 s.2 := by
    refine sum_congr rfl fun s hs => ?_
    obtain ⟨g1, g2, g3, -⟩ := (mem_nds hW.fit).1 hs
    rw [tst_eq hT g1 g2 (by omega) j, mul_comm]
  rw [e] at key
  unfold mom
  rw [abs_div, abs_of_pos (by positivity : 0 < (δ * kap c) ^ 2), div_le_iff₀ (by positivity)]
  refine key.trans (le_of_eq ?_)
  field_simp

end SquareRootGrowth.Diam

/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the size of the links of the pairs `(0, 4)` and `(2, 3)` in the middle rows of the grid
(`link_near`, `xm_diag`, `same_low`, `mid_up`, `opp_up`).
-/
import PairingMeasurements.StateReal

namespace PairingMeasurements.StateSite

open Finset VolumeGap ConservedQuantity

/-- The four outer spins are close to `M`. -/
structure Fam (a : Fin 5 → ℕ) (S : ℕ) (E M : ℝ) : Prop where
  zero : a 0 = S
  near : ∀ i, i ≠ 0 → |(a i : ℝ) - M| ≤ E
  big : 8 * (E + 1) ≤ M
  pos : 0 ≤ E

lemma sqrt_near {Z B : ℝ} (hB : 0 < B) (hZ : 0 ≤ Z) : |√Z - B| ≤ |Z - B ^ 2| / B := by
  have h := Real.sqrt_nonneg Z
  have h1 := Real.sq_sqrt hZ
  rw [le_div_iff₀ hB, show Z - B ^ 2 = (√Z - B) * (√Z + B) by linear_combination -h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √Z + B)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- The factors of `pairLinkSq`. -/
lemma pl_facts {a b : ℕ} {E M L : ℝ} (hE : 0 ≤ E) (hM : 8 * (E + 1) ≤ M) (ha : |(a : ℝ) - M| ≤ E) (hb : |(b : ℝ) - M| ≤ E) (hL : 2 * (E + 1) ≤ L) (hLM : L ≤ M / 4) :
    ∃ u v : ℝ, pairLinkSq a b L = u * v ∧ |u - M ^ 2| ≤ 3 * (E + 1) * M + L ^ 2 ∧ |v - 1 / 4| ≤ (E + 1) ^ 2 / L ∧ 3 * M ^ 2 / 8 ≤ u ∧ u ≤ 2 * M ^ 2 ∧ 1 / 8 ≤ v ∧ v ≤ 1 := by
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((a : ℝ) + b) / 2 + 1 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ((a : ℝ) - b) / 2 := ⟨_, rfl⟩
  have hA1 : M - E ≤ A := by linarith
  have hA2 : A ≤ M + E + 1 := by linarith
  have hδ1 : δ ^ 2 ≤ E ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hL2 : (2 : ℝ) ≤ L := by linarith
  have hMp : 0 < M := by linarith
  have hL4 : 2 * L ≤ L ^ 2 := by nlinarith
  have hd : 0 < 4 * L ^ 2 - 1 := by linarith
  have hE2 : 4 * E ^ 2 ≤ L ^ 2 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ 2 * E) (by linarith : 2 * E ≤ L) 2
    linarith [this, (by ring : (2 * E) ^ 2 = 4 * E ^ 2)]
  have hLM2 : L ^ 2 ≤ M ^ 2 / 16 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ L) hLM 2
    linarith [this, (by ring : (M / 4) ^ 2 = M ^ 2 / 16)]
  have hA3 : (7 * M / 8) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hA4 : A ^ 2 ≤ (9 * M / 8) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have eq : pairLinkSq a b L = (A ^ 2 - L ^ 2) * ((L ^ 2 - δ ^ 2) / (4 * L ^ 2 - 1)) := by rw [hA, hδ]; unfold pairLinkSq; rw [mul_div_assoc]
  refine ⟨_, _, eq, ?_, ?_, by nlinarith [sq_nonneg M], by nlinarith [sq_nonneg M, sq_nonneg L], ?_, ?_⟩
  · have h1 : A ^ 2 - M ^ 2 ≤ 3 * (E + 1) * M := by
      have : A ^ 2 ≤ (M + E + 1) ^ 2 := pow_le_pow_left₀ (by linarith) hA2 2
      nlinarith [mul_nonneg hE hMp.le, mul_nonneg hE hE]
    have h2 : -(3 * (E + 1) * M) ≤ A ^ 2 - M ^ 2 := by
      have : (M - E) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by linarith) hA1 2
      nlinarith [mul_nonneg hE hMp.le, mul_nonneg hE hE]
    rw [abs_le]; constructor <;> linarith [sq_nonneg L]
  · have hd' := hd.ne'
    rw [show (L ^ 2 - δ ^ 2) / (4 * L ^ 2 - 1) - 1 / 4 = (1 - 4 * δ ^ 2) / (4 * (4 * L ^ 2 - 1)) by rw [div_sub_div _ _ hd' (by norm_num), div_eq_div_iff (by positivity) (by positivity)]; ring, abs_div, abs_of_pos (by linarith : 0 < 4 * (4 * L ^ 2 - 1)),
      div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : |1 - 4 * δ ^ 2| ≤ 4 * (E + 1) ^ 2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg δ]
    calc |1 - 4 * δ ^ 2| * L ≤ 4 * (E + 1) ^ 2 * (4 * L ^ 2 - 1) := mul_le_mul h1 (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  · rw [le_div_iff₀ hd]; linarith
  · rw [div_le_one hd]; linarith [sq_nonneg δ]

set_option maxHeartbeats 800000 in
/-- The links of the pair `(0, 4)` are the links of a spin, times `M / 4`. -/
theorem link_near (S : ℕ) (E : ℝ) (hE : 0 ≤ E) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℕ) (M : ℝ), 8 * (E + 1) ≤ M → |(a : ℝ) - M| ≤ E → |(b : ℝ) - M| ≤ E → ∀ r : ℤ × ℤ, |r.1 - r.2| ≤ S →
    2 * (E + S + 3) ≤ (r.2 : ℝ) / 2 → (r.2 : ℝ) / 2 ≤ M / 4 →
      |gridD S a b r / r.2 - M / 4 * √(((S : ℝ) - (r.1 - r.2)) * (S + (r.1 - r.2) + 2))| ≤ C * (M / r.2 + r.2) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (S : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ S.cast_nonneg
  rw [← hs]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 3 * (E + 1) * (s + 3) + (s + 3) + (E + 1) ^ 2 * (s + 3) + (s + 2) ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨4 * (s + 2) * K, by positivity, fun a b M hM ha hb r hD hL hLM => ?_⟩
  obtain ⟨L, hLd⟩ : ∃ L : ℝ, L = (r.2 : ℝ) / 2 := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D : ℝ, D = (r.1 : ℝ) - r.2 := ⟨_, rfl⟩
  rw [← hLd] at hL hLM
  have hD1 : |D| ≤ s := by rw [hDd, hs]; exact_mod_cast hD
  obtain ⟨d1, d2⟩ := abs_le.1 hD1
  have hr2 : (r.2 : ℝ) = 2 * L := by rw [hLd]; ring
  have hr1 : (r.1 : ℝ) = 2 * L + D := by rw [hDd, hr2]; ring
  have hLp : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hMp : 0 < M := by linarith
  obtain ⟨u, v, h1, h2, h3, h4, h5, h6, h7⟩ := pl_facts hE hM ha hb (L := L) (by linarith) hLM
  have hu0 : 0 ≤ u := le_trans (by positivity) h4
  have hv0 : 0 ≤ v := by linarith
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (2 * L + (D / 2 + s / 2 + 1)) * (2 * L + (D / 2 - s / 2)) / (4 * L ^ 2) := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = (s - D) * (s + D + 2) := ⟨_, rfl⟩
  have hF0 : 0 ≤ F := by rw [hF]; exact mul_nonneg (by linarith) (by linarith)
  have hF1 : √F ≤ 2 * (s + 2) := by
    rw [Real.sqrt_le_left (by positivity), hF]
    calc (s - D) * (s + D + 2) ≤ (2 * (s + 2)) * (2 * (s + 2)) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      _ = _ := by ring
  -- the link as a product
  have e1 : gridD S a b r / r.2 = √(u * v * g) * (√F / 2) := by
    unfold gridD
    have e2 : gridF ((S : ℝ) / 2) (((r.1 : ℝ) - r.2) / 2 + 1 / 2) * gridG ((S : ℝ) / 2) (((r.1 : ℝ) + r.2) / 2) = L ^ 2 * (g * F) := by
      unfold gridF gridG
      rw [hr1, hr2, hg, hF, ← hs]; field_simp; ring
    rw [e2, ← hLd, h1, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hLp.le, hr2, Real.sqrt_mul hg0, Real.sqrt_mul (mul_nonneg hu0 hv0)]
    field_simp
  have hg1 : |g - 1| ≤ (s + 2) ^ 2 / L := by
    have e3 : g - 1 = ((D + 1) * (2 * L) + (D / 2 + s / 2 + 1) * (D / 2 - s / 2)) / (4 * L ^ 2) := by rw [hg]; field_simp; ring
    rw [e3, abs_div, abs_of_pos (by positivity : 0 < 4 * L ^ 2), div_le_div_iff₀ (by positivity) hLp]
    have k1 : |(D + 1) * (2 * L)| ≤ 2 * (s + 2) ^ 2 * L := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * L)]
      have : |D + 1| ≤ (s + 2) ^ 2 := by
        have : s + 1 ≤ (s + 2) ^ 2 := by nlinarith
        rw [abs_le]; constructor <;> linarith
      calc |D + 1| * (2 * L) ≤ (s + 2) ^ 2 * (2 * L) := mul_le_mul_of_nonneg_right this (by linarith)
        _ = _ := by ring
    have k2 : |(D / 2 + s / 2 + 1) * (D / 2 - s / 2)| ≤ 2 * (s + 2) ^ 2 * L := by
      rw [abs_mul]
      have q1 : |D / 2 + s / 2 + 1| ≤ s + 2 := by rw [abs_le]; constructor <;> linarith
      have q2 : |D / 2 - s / 2| ≤ s + 2 := by rw [abs_le]; constructor <;> linarith
      calc _ ≤ (s + 2) * (s + 2) := mul_le_mul q1 q2 (abs_nonneg _) (by linarith)
        _ ≤ 2 * (s + 2) ^ 2 * L := by nlinarith [mul_nonneg (sq_nonneg (s + 2)) (sub_nonneg.2 hL1), sq_nonneg (s + 2)]
    calc _ ≤ (4 * (s + 2) ^ 2 * L) * L := mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hLp.le
      _ = _ := by ring
  have hg2 : g ≤ s + 3 := by
    have : (s + 2) ^ 2 / L ≤ s + 2 := by rw [div_le_iff₀ hLp]; nlinarith
    linarith [(abs_le.1 hg1).2]
  have key : |u * v * g - (M / 2) ^ 2| ≤ M * (K * (M / L + L)) := by
    have t1 : |(u - M ^ 2) * v * g| ≤ (3 * (E + 1) * M + L ^ 2) * (s + 3) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hv0, abs_of_nonneg hg0]
      calc _ ≤ (3 * (E + 1) * M + L ^ 2) * 1 * (s + 3) := by gcongr
        _ = _ := by ring
    have t2 : |M ^ 2 * (v - 1 / 4) * g| ≤ M ^ 2 * ((E + 1) ^ 2 / L) * (s + 3) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hg0, abs_of_nonneg (sq_nonneg M)]
      gcongr
    have t3 : |M ^ 2 / 4 * (g - 1)| ≤ M ^ 2 * ((s + 2) ^ 2 / L) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ M ^ 2 / 4)]
      calc _ ≤ M ^ 2 / 4 * ((s + 2) ^ 2 / L) := by gcongr
        _ ≤ _ := by gcongr; linarith [sq_nonneg M]
    have t4 : u * v * g - (M / 2) ^ 2 = (u - M ^ 2) * v * g + M ^ 2 * (v - 1 / 4) * g + M ^ 2 / 4 * (g - 1) := by ring
    have t5 : L ^ 2 ≤ M * L := by nlinarith
    rw [t4]
    refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add t1 t2) t3).trans ?_)
    rw [hK]
    have w1 : 0 ≤ M * (M / L) := by positivity
    have e4 : M * ((3 * (E + 1) * (s + 3) + (s + 3) + (E + 1) ^ 2 * (s + 3) + (s + 2) ^ 2) * (M / L + L)) - ((3 * (E + 1) * M + L ^ 2) * (s + 3) + M ^ 2 * ((E + 1) ^ 2 / L) * (s + 3) + M ^ 2 * ((s + 2) ^ 2 / L)) =
        3 * (E + 1) * (s + 3) * (M * (M / L)) + 3 * (E + 1) * (s + 3) * M * (L - 1) + (s + 3) * (M * (M / L)) + (s + 3) * (M * L - L ^ 2) + ((E + 1) ^ 2 * (s + 3) + (s + 2) ^ 2) * (M * L) := by
      field_simp; ring
    have : 0 ≤ 3 * (E + 1) * (s + 3) * (M * (M / L)) + 3 * (E + 1) * (s + 3) * M * (L - 1) + (s + 3) * (M * (M / L)) + (s + 3) * (M * L - L ^ 2) + ((E + 1) ^ 2 * (s + 3) + (s + 2) ^ 2) * (M * L) := by
      have := sub_nonneg.2 t5
      have := sub_nonneg.2 hL1
      positivity
    linarith
  have h8 := sqrt_near (B := M / 2) (by positivity) (mul_nonneg (mul_nonneg hu0 hv0) hg0)
  rw [e1, show (r.1 : ℝ) - r.2 = D from hDd.symm, ← hF, show √(u * v * g) * (√F / 2) - M / 4 * √F = (√(u * v * g) - M / 2) * (√F / 2) by ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √F / 2), hr2]
  calc _ ≤ (M * (K * (M / L + L)) / (M / 2)) * (2 * (s + 2) / 2) := by
        refine mul_le_mul (h8.trans ?_) (by linarith) (by positivity) (by positivity)
        gcongr
    _ = 2 * (s + 2) * K * (M / L + L) := by field_simp
    _ ≤ 4 * (s + 2) * K * (M / (2 * L) + 2 * L) := by
        have : 4 * (s + 2) * K * (M / (2 * L) + 2 * L) - 2 * (s + 2) * K * (M / L + L) = 6 * (s + 2) * K * L := by field_simp; ring
        have : 0 ≤ 6 * (s + 2) * K * L := by positivity
        linarith

end PairingMeasurements.StateSite

/-
"A Uniform Volume Gap at Equal Weights", Section 8.3: the bounds (out-links) of the first link profile and the cost before the
simultaneous addition, equation (out-cost), with the last factor in the form `x + min(x², j²/x)`, `j = min(h, A)`.
-/
import UniformGap.OuterWeight

namespace UniformGap
namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R T S L f g bi Wt ℓ : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
include H

/-- `X ≤ 36 δ` for `x ≥ A/2`. -/
lemma X_le_del (hx : A / 2 ≤ x) : X ≤ 36 * del := by
  have h1 := H.hp; have hz := H.z32; have hp1 := H.p1; have h2 := H.hc₁; have h3 := H.hP; have h4 := H.hz
  have hp : p ≤ 7 / 3 := by
    by_contra h; push Not at h
    nlinarith
  have hz1 : 5 / 4 ≤ z ^ 2 - 1 := by nlinarith
  have e : (p ^ 2 - 1) * z = del * (1 + p) := by rw [H.pz]; ring
  have h5 : c₁ / z ≤ 4 / 5 * (p ^ 2 * (del * (1 + p))) := by
    rw [div_le_iff₀ (by linarith), ← e]
    have h6 : 0 ≤ p ^ 2 * (p ^ 2 - 1) * z ^ 2 := by
      have : 0 ≤ p ^ 2 - 1 := by nlinarith
      positivity
    have h7 := H.c₁0
    have : c₁ * (5 / 4) ≤ c₁ * (z ^ 2 - 1) := by gcongr
    linarith
  have hd := H.del0
  have hp2 : p ^ 2 ≤ (7 / 3) ^ 2 := pow_le_pow_left₀ (by linarith) hp 2
  have h8 : (1 + p) * (1 + p ^ 2 + 4 / 5 * p ^ 2) ≤ (1 + 7 / 3) * (1 + (7 / 3) ^ 2 + 4 / 5 * (7 / 3) ^ 2) := by
    gcongr
  have h9 := mul_le_mul_of_nonneg_left h8 hd
  rw [H.hX, H.hfz]
  linarith

/-- The size of `X` and `X₂` for `x < A/2`. -/
lemma X_small (hx : x < A / 2) :
    A ^ 4 ≤ 2 * x ^ 3 * X ∧ x ^ 3 * X ≤ 5 * A ^ 4 ∧ X ≤ 4 * X₂ := by
  have h1 := H.hp; have hz := H.z32; have hp1 := H.p1; have h2 := H.hc₁; have h3 := H.hP; have h4 := H.hz
  have hx2 := H.x2; have h7 := H.c₁0
  have hz1 : 5 / 4 ≤ z ^ 2 - 1 := by nlinarith
  have e : z * X = (p ^ 4 - 1) * z ^ 2 + c₁ := by
    have : z ≠ 0 := by linarith
    rw [H.hX, H.hfz, H.pz]; field_simp; ring
  have hP2 : 2 * z ≤ P := by linarith
  have hPA : 7 * A ≤ 8 * P := by linarith
  have e4 : p ^ 4 * z ^ 4 = P ^ 4 := by rw [← h1]; ring
  have hPz4 : 16 * z ^ 4 ≤ P ^ 4 := by
    have := pow_le_pow_left₀ (by linarith) hP2 4
    linarith
  have hA4 : (7 / 8) ^ 4 * A ^ 4 ≤ P ^ 4 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ 7 / 8 * A) (by linarith : 7 / 8 * A ≤ P) 4
    linarith
  have hlow : 15 / 16 * P ^ 4 ≤ z ^ 3 * X := by
    have : z ^ 3 * X = p ^ 4 * z ^ 4 - z ^ 4 + c₁ * z ^ 2 := by linear_combination z ^ 2 * e
    rw [this, e4]; have := mul_nonneg h7 (sq_nonneg z); linarith
  have hX0 := H.X0
  have hz3 : z ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hz3 hX0
    have : 0 ≤ A ^ 4 := by positivity
    nlinarith
  · -- `z (z² - 1) X ≤ P⁴`
    have h5 : z * (z ^ 2 - 1) * X ≤ P ^ 4 := by
      have : z * (z ^ 2 - 1) * X = P ^ 4 - (P ^ 2 + z ^ 2 * (z ^ 2 - 1)) := by
        rw [← h1]; linear_combination (z ^ 2 - 1) * e + h2
      rw [this]
      have : 0 ≤ P ^ 2 + z ^ 2 * (z ^ 2 - 1) := by
        have : 0 ≤ z ^ 2 - 1 := by linarith
        positivity
      linarith
    have h6 : x ^ 3 ≤ 5 * (z * (z ^ 2 - 1)) := by
      obtain ⟨y, hy⟩ : ∃ y, x = 2 + y := ⟨x - 2, by ring⟩
      have hy0 : 0 ≤ y := by linarith
      rw [h4, hy]
      have : 0 ≤ y ^ 3 := by positivity
      nlinarith [sq_nonneg y]
    have h8 : P ^ 4 ≤ A ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    have := mul_le_mul_of_nonneg_right h6 hX0
    linarith
  · have hd : del ≤ P := by linarith [H.del_eq]
    have h5 : 15 / 2 * P ≤ X := by
      by_contra h; push Not at h
      have h6 : z ^ 3 ≤ (P / 2) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have : z ^ 3 * X ≤ (P / 2) ^ 3 * X := mul_le_mul_of_nonneg_right h6 hX0
      have : (P / 2) ^ 3 * X < (P / 2) ^ 3 * (15 / 2 * P) := by
        have : 0 < P := by linarith
        gcongr
      linarith
    linarith [H.X_eq]

/-- `R(w)` in terms of `η`, `Q` for `σ = 1`. -/
lemma R_low (hs : σ = 1) : 6 * et ^ 2 ≤ R * w ∧ (Q * et) ^ 2 ≤ R * w ^ 3 := by
  have hq := H.q_pos hs; have hw := H.w2
  rcases H.hR with ⟨-, h⟩ | ⟨h, -⟩
  · have e : R * w = et ^ 2 * (q ^ 2 + 2 * q + 3) := by rw [h]; field_simp
    constructor
    · rw [e]; linarith [mul_nonneg (sq_nonneg et) (by nlinarith : 0 ≤ q ^ 2 + 2 * q + 3 - 6)]
    · have : R * w ^ 3 = et ^ 2 * (q ^ 2 + 2 * q + 3) * w ^ 2 := by rw [← e]; ring
      rw [this, ← H.hq]
      have : 0 ≤ et ^ 2 * w ^ 2 * (2 * q + 3) := by positivity
      nlinarith
  · rw [hs] at h; norm_num at h

lemma sig_pos (h' : h ≤ A) : σ = 1 := by
  rcases H.hσ with hs | hs
  · exact hs
  · have h1 := H.hc; have h2 := H.cA; have := H.Q1; rw [hs] at h1; linarith

lemma Q_gt (hs : σ = 1) : h + A < Q := by
  have h1 := H.hc; have h2 := H.cA; rw [hs] at h1; linarith

/-- The first regime of the cost, `t` well below `L` or `s ≤ 4 (L - t)`. The number `d` is `d₀`. -/
lemma cost_one {d j : ℝ} (hd : 0 ≤ d) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hℓx : ℓ * x ≤ h) (hb0 : 0 ≤ bi)
    (hb3 : bi ≤ 3 * x) (hW : 0 ≤ Wt) (hw1 : X₂ ≤ 64 * Wt)
    (hb1 : bi ^ 2 ≤ 100 * d * x ^ 2) (hb2 : bi ^ 2 ≤ 100 * d * (x * et))
    (hpos : σ = 1 → d * (h * R) ≤ 8 * Wt) (hneg : σ = -1 → d * b ^ 2 ≤ 40 * Wt)
    (hj : j = min h A) :
    bi ^ 2 * (ℓ * (X + Y)) ≤ 200000 * (x + if x < A / 2 ∧ x < h then min (x ^ 2) (j ^ 2 / x) else 0) * Wt := by
  have hx2 := H.x2; have het := H.et1; have hR := H.R0; have hh := H.h1; have hw2 := H.w2
  have hbe := H.et_le_b
  have hwx : w ≤ h + x := by
    have h1 := H.hw; have h2 := H.t1; have h3 := H.v1; have h4 := H.hx
    rcases H.hσ with hs | hs <;> rw [hs] at h1 <;> linarith
  -- `d ℓ η² ≤ 40 W`
  have g1 : d * (ℓ * et ^ 2) ≤ 40 * Wt := by
    rcases H.hσ with hs | hs
    · have h1 := (H.R_low hs).1
      have h2 : ℓ * w ≤ 2 * h := by nlinarith
      have h3 : ℓ * (6 * et ^ 2) ≤ 2 * h * R := by
        calc ℓ * (6 * et ^ 2) ≤ ℓ * (R * w) := by gcongr
          _ = ℓ * w * R := by ring
          _ ≤ _ := by gcongr
      have := mul_le_mul_of_nonneg_left h3 hd
      linarith [hpos hs]
    · have h2 : ℓ * et ^ 2 ≤ 1 * b ^ 2 := by gcongr
      have := mul_le_mul_of_nonneg_left h2 hd
      linarith [hneg hs]
  -- `d ℓ x R ≤ 8 W`
  have g2 : d * (ℓ * x * R) ≤ 8 * Wt := by
    rcases H.hσ with hs | hs
    · refine le_trans ?_ (hpos hs)
      gcongr
    · have : R = 0 := by
        rcases H.hR with ⟨h, -⟩ | ⟨-, h⟩
        · rw [hs] at h; norm_num at h
        · exact h
      rw [this]; linarith
  have cη : bi ^ 2 * (ℓ * et) ≤ 4000 * x * Wt := by
    calc bi ^ 2 * (ℓ * et) ≤ 100 * d * (x * et) * (ℓ * et) := by gcongr
      _ = 100 * x * (d * (ℓ * et ^ 2)) := by ring
      _ ≤ 100 * x * (40 * Wt) := by gcongr
      _ = _ := by ring
  have cR : bi ^ 2 * (ℓ * R) ≤ 800 * x * Wt := by
    calc bi ^ 2 * (ℓ * R) ≤ 100 * d * x ^ 2 * (ℓ * R) := by gcongr
      _ = 100 * x * (d * (ℓ * x * R)) := by ring
      _ ≤ 100 * x * (8 * Wt) := by gcongr
      _ = _ := by ring
  have cY : bi ^ 2 * (ℓ * Y) ≤ 25600 * x * Wt := by
    have : bi ^ 2 * (ℓ * Y) ≤ bi ^ 2 * (ℓ * (6 * et + 2 * R)) := by gcongr; exact H.Y_le
    linarith
  have hxW : 0 ≤ x * Wt := by positivity
  suffices hX : bi ^ 2 * (ℓ * X) ≤ (150000 * x + 150000 * if x < A / 2 ∧ x < h then min (x ^ 2) (j ^ 2 / x) else 0) * Wt by
    have hif : 0 ≤ (if x < A / 2 ∧ x < h then min (x ^ 2) (j ^ 2 / x) else 0) := by
      split_ifs
      · exact le_min (by positivity) (by positivity)
      · exact le_rfl
    have := mul_nonneg hif hW
    linarith
  rcases le_or_gt (A / 2) x with hxA | hxA
  · rw [ite_eq_right (by intro h'; linarith [h'.1])]
    have h1 : X ≤ 36 * et := by linarith [H.X_le_del hxA, H.et_gt, H.v1]
    have : bi ^ 2 * (ℓ * X) ≤ bi ^ 2 * (ℓ * (36 * et)) := by gcongr
    linarith
  · obtain ⟨x1, x2, x3⟩ := H.X_small hxA
    have hX0 := H.X0
    have hetA : A / 2 ≤ et := by linarith [H.et_gt, H.v1, H.hdel]
    have hA : 0 < A := by linarith
    have hx0 : 0 < x := by linarith
    rcases le_or_gt h x with hxh | hxh
    · -- small `h`
      have hs := H.sig_pos (by linarith)
      rw [ite_eq_right (by intro h'; linarith [h'.2])]
      have h1 := (H.R_low hs).2; have h2 := H.Q_gt hs; have hAQ : A ≤ Q := by linarith
      have hQ0 : 0 ≤ Q := by linarith
      have h3 : (A * (A / 2)) ^ 2 ≤ (Q * et) ^ 2 := by gcongr
      have h4 : R * w ^ 3 ≤ R * (2 * x) ^ 3 := by gcongr; linarith
      have h5 : X ≤ 160 * R := by
        have : x ^ 3 * X ≤ x ^ 3 * (160 * R) := by linarith
        exact le_of_mul_le_mul_left this (by positivity)
      have : bi ^ 2 * (ℓ * X) ≤ bi ^ 2 * (ℓ * (160 * R)) := by gcongr
      linarith
    · rw [ite_eq_left ⟨hxA, hxh⟩]
      have hℓX : bi ^ 2 * (ℓ * X) ≤ bi ^ 2 * X := by
        have : ℓ * X ≤ 1 * X := by gcongr
        gcongr; linarith
      have k1 : bi ^ 2 * (ℓ * X) ≤ 2304 * x ^ 2 * Wt := by
        refine hℓX.trans ?_
        calc bi ^ 2 * X ≤ (3 * x) ^ 2 * (256 * Wt) := by gcongr; linarith
          _ = _ := by ring
      have k2 : d * A ^ 4 ≤ 256 * j ^ 2 * Wt := by
        rcases le_or_gt A h with hAh | hAh
        · -- here `ℓ` may be replaced by one
          rw [hj, min_eq_right hAh]
          have : d * (1 * et ^ 2) ≤ 40 * Wt := by
            rcases H.hσ with hs | hs
            · have h1 := (H.R_low hs).1
              have h3 : 6 * et ^ 2 ≤ 2 * h * R := by
                have : R * w ≤ R * (2 * h) := by gcongr; linarith
                linarith
              have := mul_le_mul_of_nonneg_left h3 hd
              linarith [hpos hs]
            · have h2 : 1 * et ^ 2 ≤ 1 * b ^ 2 := by gcongr
              have := mul_le_mul_of_nonneg_left h2 hd
              linarith [hneg hs]
          have h6 : (A / 2) ^ 2 ≤ et ^ 2 := by gcongr
          have h7 := mul_le_mul_of_nonneg_left h6 hd
          have h8 : d * A ^ 2 ≤ 160 * Wt := by linarith
          calc d * A ^ 4 = d * A ^ 2 * A ^ 2 := by ring
            _ ≤ 160 * Wt * A ^ 2 := by gcongr
            _ ≤ _ := by have : 0 ≤ Wt * A ^ 2 := by positivity
                        linarith
        · rw [hj, min_eq_left hAh.le]
          have hs := H.sig_pos hAh.le
          have h1 := (H.R_low hs).2; have h2 := H.Q_gt hs; have hAQ : A ≤ Q := by linarith
          have hQ0 : 0 ≤ Q := by linarith
          have h3 : (A * (A / 2)) ^ 2 ≤ (Q * et) ^ 2 := by gcongr
          have h4 : R * w ^ 3 ≤ R * (2 * h) ^ 3 := by gcongr; linarith
          have h5 : A ^ 4 ≤ 32 * h ^ 2 * (h * R) := by linarith
          calc d * A ^ 4 ≤ d * (32 * h ^ 2 * (h * R)) := by gcongr
            _ = 32 * h ^ 2 * (d * (h * R)) := by ring
            _ ≤ 32 * h ^ 2 * (8 * Wt) := mul_le_mul_of_nonneg_left (hpos hs) (by positivity)
            _ = _ := by ring
      have k3 : bi ^ 2 * (ℓ * X) ≤ 128000 * (j ^ 2 / x) * Wt := by
        refine hℓX.trans ?_
        have : bi ^ 2 * X * x ≤ 128000 * j ^ 2 * Wt := by
          calc bi ^ 2 * X * x ≤ 100 * d * x ^ 2 * X * x := by gcongr
            _ = 100 * d * (x ^ 3 * X) := by ring
            _ ≤ 100 * d * (5 * A ^ 4) := by gcongr
            _ = 500 * (d * A ^ 4) := by ring
            _ ≤ 500 * (256 * j ^ 2 * Wt) := by gcongr
            _ = _ := by ring
        have e : 128000 * (j ^ 2 / x) * Wt = 128000 * j ^ 2 * Wt / x := by ring
        rw [e, le_div_iff₀ hx0]; exact this
      rcases min_cases (x ^ 2) (j ^ 2 / x) with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
      · have : 0 ≤ x ^ 2 * Wt := by positivity
        linarith
      · have : 0 ≤ j ^ 2 / x * Wt := by positivity
        linarith
end OutSite

end UniformGap

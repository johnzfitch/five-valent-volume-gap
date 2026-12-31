/-
"A Uniform Volume Gap at Equal Weights", Sections 8.3 to 8.5: the ratio in (out-ratio) from the neighbour bound and the cost, with
the simultaneous addition of `B/Q` for equal pair sums, equation (extra). Real variables only.
-/
import UniformGap.OuterCostAll
import UniformGap.OuterInf

namespace UniformGap

/-- `min(a², b²/a) ≤ s` as soon as `b⁴ ≤ s³`, the weighted geometric mean of the paper. -/
lemma min_geom {a j s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (h : j ^ 4 ≤ s ^ 3) : min (a ^ 2) (j ^ 2 / a) ≤ s := by
  have h1 := min_le_left (a ^ 2) (j ^ 2 / a); have h2 := min_le_right (a ^ 2) (j ^ 2 / a)
  have h0 : 0 ≤ min (a ^ 2) (j ^ 2 / a) := le_min (by positivity) (by positivity)
  have : (min (a ^ 2) (j ^ 2 / a)) ^ 3 ≤ s ^ 3 := by
    calc (min (a ^ 2) (j ^ 2 / a)) ^ 3 = min (a ^ 2) (j ^ 2 / a) * min (a ^ 2) (j ^ 2 / a) ^ 2 := by ring
      _ ≤ a ^ 2 * (j ^ 2 / a) ^ 2 := by gcongr
      _ = j ^ 4 := by field_simp
      _ ≤ _ := h
  exact le_of_pow_le_pow_left₀ (by norm_num) hs this

/-- The factor `J₀` of (out-cost). -/
lemma cost_factor {A h x m y Kc : ℝ} (hx : 2 ≤ x) (hh : 1 ≤ h) (hxA : x ≤ A) (hK : A + h ≤ Kc) (hm : 1 ≤ m)
    (hmx : m ≤ x) (hy1 : 1 ≤ y) (hy : y ^ 3 = A) (hAm : m ≤ A) :
    1 ≤ (if h < A / 2 then √h else 1 + min y (A / m)) ∧
    x + (if x < A / 2 ∧ x < h then min (x ^ 2) ((min h A) ^ 2 / x) else 0) ≤
      2 * Kc * (if h < A / 2 then √h else 1 + min y (A / m)) := by
  have hA0 : 0 < A := by linarith
  have hx0 : 0 < x := by linarith
  have hK0 : 0 < Kc := by linarith
  have hmin1 : 1 ≤ min y (A / m) := le_min hy1 (by rw [one_le_div (by linarith)]; exact hAm)
  have hJ : 1 ≤ (if h < A / 2 then √h else 1 + min y (A / m)) := by
    split_ifs
    · exact Real.one_le_sqrt.2 hh
    · linarith
  refine ⟨hJ, ?_⟩
  suffices hZ : (if x < A / 2 ∧ x < h then min (x ^ 2) ((min h A) ^ 2 / x) else 0) ≤
      Kc * (if h < A / 2 then √h else 1 + min y (A / m)) by
    have : Kc * 1 ≤ Kc * (if h < A / 2 then √h else 1 + min y (A / m)) := by gcongr
    linarith
  by_cases h1 : x < A / 2 ∧ x < h
  swap
  · rw [ite_eq_right h1]; positivity
  rw [ite_eq_left h1]
  by_cases h2 : h < A / 2
  · rw [ite_eq_left h2, min_eq_left (by linarith : h ≤ A)]
    have hk0 : 0 ≤ √h := Real.sqrt_nonneg _
    have hk2 : √h ^ 2 = h := Real.sq_sqrt (by linarith)
    rw [ite_eq_left h2] at hJ
    refine (min_geom hx0 (by positivity : 0 ≤ h * √h) ?_).trans (by gcongr; linarith)
    calc h ^ 4 = h ^ 4 * 1 := by ring
      _ ≤ h ^ 4 * √h := by gcongr
      _ = h ^ 3 * (√h ^ 2 * √h) := by rw [hk2]; ring
      _ = _ := by ring
  · rw [ite_eq_right h2]
    have hj : min h A ≤ A := min_le_right _ _
    have hj0 : 0 ≤ min h A := le_min (by linarith) hA0.le
    have a1 : min (x ^ 2) ((min h A) ^ 2 / x) ≤ A * min y (A / m) := by
      rcases min_cases y (A / m) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3]
      · refine min_geom hx0 (by positivity) ?_
        calc (min h A) ^ 4 ≤ A ^ 4 := by gcongr
          _ = (A * y) ^ 3 := by rw [mul_pow, hy]; ring
      · refine (min_le_right _ _).trans ?_
        calc (min h A) ^ 2 / x ≤ A ^ 2 / m := by gcongr
          _ = _ := by ring
    refine a1.trans ?_
    gcongr <;> linarith

namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R T S L f g bi Wt B m Kc N N₀ y sh : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
variable (K : OutStop h Q σ P t T S L f g)
variable (W : OutW σ h M t v x T L f g b X Y D X₂ R bi Wt)
variable (C : OutScales A h Q M P x B m Kc)
include H K W C

/-- The extra cost of the simultaneous addition for `h < x/4`, `t < L`, equation (extra). -/
lemma shift_below (hs : σ = 1) (hT : T ≤ P / 100) (hhS : B ≤ h * S) (hhQ : h * Q ≤ B / 128)
    (hhx : h ≤ x / 4) (htL : t ≤ L - 1 / 2) :
    bi ^ 2 * (B / Q * (61 * (X + 1))) ≤ 10 ^ 9 * (Kc ^ 2 * Wt) := by
  have hh := H.h1; have hx2 := H.x2; have hxt := H.hx; have hP := H.hP; have hQ := H.Q_gt hs
  have hvh := H.v_lt_h hs; have hB4 := C.B4; have hX0 := H.X0; have hP1 := H.P1; have ht := H.t1
  have hW0 : 0 < Wt := by linarith [H.W_B W C]
  have htT : t ≤ 101 / 100 * T := by linarith [(K.small hT).2]
  have hS := H.S_big K hT
  have hS0 : 0 < S := by linarith
  have hg := H.g_ge_S K hs hT htT
  have h1 := H.thin K W hs hT
  have hxA : x < A / 2 := by linarith
  obtain ⟨x1, x2, -⟩ := H.X_small hxA
  have hA0 : 0 < A := by linarith
  have hQ0 : 0 < Q := by linarith
  have hX1 : 1 ≤ X := by
    have : A ^ 3 * A ≤ A ^ 3 * (X / 4) := by
      have : 2 * x ^ 3 * X ≤ 2 * (A / 2) ^ 3 * X := by gcongr
      linarith
    have := le_of_mul_le_mul_left this (by positivity)
    linarith
  -- `B Q ≤ 24000 x W`
  have h2 : h * S ^ 2 ≤ 3 * 10 ^ 6 * (x * Wt) := by
    have a1 : h * S * (98 / 100 * S) ≤ h * S * g := by gcongr
    have a2 : 2000000 * (h + t) * Wt ≤ 2000000 * (5 / 4 * x) * Wt := by gcongr; linarith [H.v1]
    have : 0 ≤ x * Wt := by positivity
    linarith
  have h3 : B * B ≤ 3 * 10 ^ 6 * (x * Wt) * h := by
    calc B * B ≤ (h * S) * (h * S) := by gcongr
      _ = h * S ^ 2 * h := by ring
      _ ≤ _ := by gcongr
  have h4 : B * Q ≤ 24000 * (x * Wt) := by
    have : B * (B * Q) ≤ B * (24000 * (x * Wt)) := by
      calc B * (B * Q) = B * B * Q := by ring
        _ ≤ 3 * 10 ^ 6 * (x * Wt) * h * Q := by gcongr
        _ = 3 * 10 ^ 6 * (x * Wt) * (h * Q) := by ring
        _ ≤ 3 * 10 ^ 6 * (x * Wt) * (B / 128) := by gcongr
        _ ≤ _ := by have : 0 ≤ B * (x * Wt) := by positivity
                    linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hb0 := W.b0; have hb3 := W.b3
  have hKc : Q ≤ Kc := by rw [C.hK]; linarith
  have h5 : bi ^ 2 * (B / Q * (61 * (X + 1))) * (x * Q) ≤ 10 ^ 9 * (Kc ^ 2 * Wt) * (x * Q) := by
    calc bi ^ 2 * (B / Q * (61 * (X + 1))) * (x * Q) = bi ^ 2 * B * (61 * (X + 1)) * x := by field_simp
      _ ≤ (3 * x) ^ 2 * B * (61 * (X + X)) * x := by gcongr
      _ = 1098 * B * (x ^ 3 * X) := by ring
      _ ≤ 1098 * B * (5 * A ^ 4) := by gcongr
      _ ≤ 1098 * B * (5 * Q ^ 4) := by gcongr; linarith
      _ = 5490 * Q ^ 3 * (B * Q) := by ring
      _ ≤ 5490 * Q ^ 3 * (24000 * (x * Wt)) := by gcongr
      _ = 131760000 * (Q ^ 2 * Wt) * (x * Q) := by ring
      _ ≤ 131760000 * (Kc ^ 2 * Wt) * (x * Q) := by gcongr
      _ ≤ _ := by gcongr; norm_num
  exact le_of_mul_le_mul_right h5 (by positivity)

/-- The ratio in (out-ratio). -/
theorem ratio (hy1 : 1 ≤ y) (hy : y ^ 3 = A) (hN₀ : N₀ ≤ 1400 * Kc * (min 1 (h / x) * (X + Y)))
    (hN : N ≤ N₀ + sh * (61 * (X + 1)))
    (hsh : sh = 0 ∨ sh = B / Q ∧ σ = 1 ∧ T ≤ P / 100 ∧ B ≤ h * S ∧ h * Q ≤ B / 128) :
    bi ^ 2 * N / (Kc ^ 2 * Wt) ≤ 10 ^ 10 * (if h < A / 2 then √h else 1 + min y (A / m)) := by
  have hh := H.h1; have hx2 := H.x2; have hxA := H.xA; have hB4 := C.B4; have hQ1 := H.Q1
  have hW0 : 0 < Wt := by linarith [H.W_B W C]
  have hK := C.hK
  have hKc : 0 < Kc := by linarith
  obtain ⟨hJ, hZ⟩ := cost_factor (Kc := Kc) hx2 hh hxA (by linarith) C.m1 C.mx hy1 hy (C.mx.trans hxA)
  obtain ⟨J, hJd⟩ : ∃ J, J = (if h < A / 2 then √h else 1 + min y (A / m)) := ⟨_, rfl⟩
  rw [← hJd] at hJ hZ ⊢
  have hℓ0 : 0 ≤ min 1 (h / x) := le_min zero_le_one (by positivity)
  have hcost := H.cost K W hℓ0 (min_le_left _ _)
    (by have := min_le_right 1 (h / x); rwa [le_div_iff₀ (by linarith)] at this)
  have hX := H.X0; have hY := H.Y1
  -- the cost with the factor `K J₀`
  have hcost' : bi ^ 2 * (min 1 (h / x) * (X + Y)) ≤ 400000 * (Kc * J * Wt) := by
    refine hcost.trans ?_
    have := mul_le_mul_of_nonneg_right hZ hW0.le
    linarith
  have hE : 0 ≤ Kc ^ 2 * J * Wt := by positivity
  have p1 : bi ^ 2 * N₀ ≤ 6 * 10 ^ 8 * (Kc ^ 2 * J * Wt) := by
    calc bi ^ 2 * N₀ ≤ bi ^ 2 * (1400 * Kc * (min 1 (h / x) * (X + Y))) := by gcongr
      _ = 1400 * Kc * (bi ^ 2 * (min 1 (h / x) * (X + Y))) := by ring
      _ ≤ 1400 * Kc * (400000 * (Kc * J * Wt)) := by gcongr
      _ ≤ _ := by linarith
  have p2 : bi ^ 2 * (sh * (61 * (X + 1))) ≤ 10 ^ 9 * (Kc ^ 2 * J * Wt) := by
    rcases hsh with h0 | ⟨h0, hs, hT, hhS, hhQ⟩
    · rw [h0]; linarith
    have hQ := H.Q_gt hs
    have hsK : B / Q ≤ 2 * Kc := by
      rw [div_le_iff₀ (by linarith)]
      calc B ≤ 2 * A ^ 2 := C.BA
        _ = 2 * A * A := by ring
        _ ≤ 2 * Kc * Q := by gcongr <;> linarith
    have hJ' : 10 ^ 9 * (Kc ^ 2 * Wt) ≤ 10 ^ 9 * (Kc ^ 2 * J * Wt) := by
      have : 0 ≤ (J - 1) * (Kc ^ 2 * Wt) := mul_nonneg (by linarith) (by positivity)
      linarith
    rcases le_or_gt (x / 4) h with hhx | hhx
    · have hℓ : 1 / 4 ≤ min 1 (h / x) := le_min (by norm_num) (by rw [le_div_iff₀ (by linarith)]; linarith)
      have : X + 1 ≤ 4 * (min 1 (h / x) * (X + Y)) := by
        have : 1 / 4 * (X + Y) ≤ min 1 (h / x) * (X + Y) := by gcongr
        linarith
      calc bi ^ 2 * (sh * (61 * (X + 1))) ≤ bi ^ 2 * (2 * Kc * (61 * (4 * (min 1 (h / x) * (X + Y))))) := by
            rw [h0]; gcongr
        _ = 488 * Kc * (bi ^ 2 * (min 1 (h / x) * (X + Y))) := by ring
        _ ≤ 488 * Kc * (400000 * (Kc * J * Wt)) := by gcongr
        _ ≤ _ := by linarith
    · refine le_trans ?_ hJ'
      rcases W.alt with ⟨-, -, a1, a2, -⟩ | ⟨u, a1, -⟩
      · have hv := H.v1; have hb0 := W.b0
        have hvK : v ≤ Kc := by linarith [H.hx, H.t1]
        calc bi ^ 2 * (sh * (61 * (X + 1))) ≤ (4 * v) ^ 2 * (2 * Kc * (61 * (X + Y))) := by
              rw [h0]; gcongr
          _ = 5856 * Kc * v * (v * (X + Y) / 3) := by ring
          _ ≤ 5856 * Kc * Kc * Wt := by gcongr
          _ ≤ _ := by have : 0 ≤ Kc ^ 2 * Wt := by positivity
                      linarith
      · rw [h0]; exact H.shift_below K W C hs hT hhS hhQ hhx.le a1
  rw [div_le_iff₀ (by positivity)]
  have : bi ^ 2 * N ≤ bi ^ 2 * (N₀ + sh * (61 * (X + 1))) := by gcongr
  linarith
end OutSite

end UniformGap

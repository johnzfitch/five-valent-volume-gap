/-
"A Uniform Volume Gap at Equal Weights", Section 8.6: the lower infimum. `ρ W ≥ 10⁻¹⁰ B K` at every lower site, and with the
factor `1 + χ` for `Q > 12(A + h)`, `h ≥ A/2`.
-/
import UniformGap.OuterThin

namespace UniformGap

/-- The scales of the pairing which the estimates use; `Kc` is the paper's `K`. -/
structure OutScales (A h Q M P x B m Kc : ℝ) : Prop where
  B4 : 4 ≤ B
  MB : 2 * B ≤ M
  m1 : 1 ≤ m
  mx : m ≤ x
  Am : A ^ 2 ≤ 2 * (B + m) * m
  mA : 3 * (B + m) * m / 4 ≤ A ^ 2
  hK : Kc = A + h + Q
  gap : A + h < Q → h * m ≤ B / 400 → B / 8 ≤ Q ^ 2 - P ^ 2

lemma OutScales.BA {A h Q M P x B m Kc : ℝ} (C : OutScales A h Q M P x B m Kc) : B ≤ 2 * A ^ 2 := by
  have h1 := C.mA; have h2 := C.m1; have h3 := C.B4
  nlinarith [mul_nonneg (by linarith : 0 ≤ B) (sub_nonneg.2 h2), sq_nonneg m]

namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R T S L f g bi Wt B m Kc rh : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
variable (K : OutStop h Q σ P t T S L f g)
variable (W : OutW σ h M t v x T L f g b X Y D X₂ R bi Wt)
variable (C : OutScales A h Q M P x B m Kc)
include H K W C

omit K in
lemma W_B : B ≤ 4096 * Wt := by linarith [W.w1, H.X₂0, C.MB]

/-- The case `Q > 12(A + h)`. -/
lemma inf_big (hs : σ = 1) (hQ : 12 * (A + h) < Q) (hρ : 1 / 2 * (x + h) ≤ rh) :
    B * Kc ≤ 10 ^ 10 * (rh * Wt) := by
  have h1 := H.big_Q K W hs hQ; have hh := H.h1; have hx := H.x2; have hxA := H.xA
  have hW0 : 0 ≤ Wt := by linarith [H.W_B W C, C.B4]
  have h2 : 1 / 2 * (x + h) * Wt ≤ rh * Wt := by gcongr
  have hQ0 : 0 < Q := by linarith
  have h3 : Q ^ 4 ≤ 400000 * Q * (rh * Wt) := by
    calc Q ^ 4 ≤ 2200000 * (h + x) ^ 2 * Wt := h1
      _ = 4400000 * (h + x) * (1 / 2 * (x + h) * Wt) := by ring
      _ ≤ 4400000 * (1 / 12 * Q) * (rh * Wt) := by gcongr; linarith
      _ ≤ _ := by have : 0 ≤ Q * (rh * Wt) := mul_nonneg hQ0.le (le_trans (by positivity) h2)
                  linarith
  have h4 : Q ^ 3 ≤ 400000 * (rh * Wt) := by
    have : Q ^ 3 * Q ≤ 400000 * (rh * Wt) * Q := by linarith
    exact le_of_mul_le_mul_right this hQ0
  have h5 : B * Kc ≤ 2 * (Q / 12) ^ 2 * (2 * Q) := by
    have hB := C.BA; have hB4 := C.B4; rw [C.hK]
    have : A ^ 2 ≤ (Q / 12) ^ 2 := by gcongr <;> linarith
    gcongr <;> linarith
  have : 0 ≤ Q ^ 3 := by positivity
  linarith

/-- The case `h < A/2`, `x < A/500`. -/
lemma inf_small (hhA : h < A / 2) (hx : x < A / 500) (hρ : 1 / 2 * (x + h) ≤ rh) :
    A * B ≤ 4 * 10 ^ 8 * (rh * Wt) := by
  have hs := H.sig_pos (by linarith [H.x2, H.xA]); have hQ := H.Q_gt hs
  have h1 := H.small_x K W hs hx; have hh := H.h1; have hx2 := H.x2; have hP := H.hP
  have hW0 : 0 ≤ Wt := by linarith [H.W_B W C, C.B4]
  have h2 : 1 / 2 * (x + h) * Wt ≤ rh * Wt := by gcongr
  have hA0 : 0 < A := by linarith
  have hhx : 0 < h + x := by linarith
  have hB := C.BA; have hB4 := C.B4; have hm1 := C.m1; have hmx := C.mx
  have h3 : h * A ^ 4 ≤ 20000000 * (h + x) ^ 2 * (rh * Wt) := by
    calc h * A ^ 4 ≤ 10000000 * (h + x) ^ 3 * Wt := h1
      _ = 20000000 * (h + x) ^ 2 * (1 / 2 * (x + h) * Wt) := by ring
      _ ≤ _ := by gcongr
  have hZ : 0 ≤ rh * Wt := le_trans (by positivity) h2
  rcases le_or_gt (x / 2) h with c1 | c1
  · -- `h ≥ x/2`
    have h4 : h * A ^ 4 ≤ h * (90000000 * A * (rh * Wt)) := by
      have : (h + x) ^ 2 ≤ (3 * h) ^ 2 := by gcongr; linarith
      calc h * A ^ 4 ≤ 20000000 * (h + x) ^ 2 * (rh * Wt) := h3
        _ ≤ 20000000 * (3 * h) ^ 2 * (rh * Wt) := by gcongr
        _ = h * (180000000 * h * (rh * Wt)) := by ring
        _ ≤ h * (180000000 * (A / 2) * (rh * Wt)) := by gcongr
        _ = _ := by ring
    have h5 : A * A ^ 3 ≤ A * (90000000 * (rh * Wt)) := by
      have := le_of_mul_le_mul_left h4 (by linarith); linarith
    have h6 := le_of_mul_le_mul_left h5 hA0
    have : A * B ≤ A * (2 * A ^ 2) := by gcongr
    linarith
  have hx32 : h + x ≤ 3 / 1000 * A := by linarith
  rcases le_or_gt (h * m) (B / 400) with c2 | c2
  · -- `h m ≤ B/400`
    have hg := C.gap (by linarith) c2
    have hTS := K.TS; have hQ2 := K.hQ; have hTP := K.TP; have hPS := K.PS; have hT0 := K.T0
    rw [hs, one_mul, one_mul] at hQ2
    have e1 : B / 24 ≤ h * S := by
      have a1 : h * h ≤ h * S := by gcongr; linarith
      have a2 : h * T ≤ h * S := by gcongr; linarith
      linarith
    have ht := H.t1; have hv := H.v1; have hxt := H.hx; have hvh := H.v_lt_h hs
    have hy : 0 < h + t := by linarith
    have hyx : h + t ≤ x + h := by linarith
    have hy3 : h + t ≤ 3 / 1000 * A := by linarith
    have hAP : A ≤ 11 / 10 * P := by linarith
    have hg1 : 99 / 100 * P ^ 2 ≤ g * (h + t) := by
      have a1 := H.g_eq K
      rw [hs, one_mul, one_mul] at a1
      have a2 : (h + t) ^ 2 ≤ (P / 10) ^ 2 := by gcongr; linarith
      have a3 : P ^ 2 ≤ Q ^ 2 := by gcongr <;> linarith
      linarith
    have hP0 : 0 < P := by linarith
    have hg0 := H.g0 K
    rcases H.thin_alt K W hs (Or.inr hx) with ⟨d1, d2⟩ | ⟨d1, -, -⟩
    · have htT : t ≤ 101 / 100 * T := by
        rcases le_or_gt T (P / 100) with h' | h'
        · linarith [(K.small h').2]
        · linarith [(K.big h').2]
      have hR := H.R_ge_g K hs
      -- `h g² ≤ 2000 (h + t) W`, `g (h + t) ≥ 0.99 T S`, `h + t ≤ 2.02 T`
      have a1 : h * g ^ 2 ≤ 2000 * (h + t) * Wt := by
        calc h * g ^ 2 ≤ h * (R * (h + t)) := by gcongr
          _ = (h + t) * (h * R) := by ring
          _ ≤ (h + t) * (2000 * Wt) := by gcongr
          _ = _ := by ring
      have a2 : S / 3 ≤ g := by
        have : S / 3 * (h + t) ≤ g * (h + t) := by
          have hS0 : 0 ≤ S := by linarith
          have : S / 3 * (h + t) ≤ S / 3 * (202 / 100 * T) := by gcongr; linarith
          linarith [(by positivity : 0 ≤ P ^ 2)]
        exact le_of_mul_le_mul_right this hy
      have a3 : B / 72 * g ≤ 4000 * (rh * Wt) := by
        calc B / 72 * g ≤ h * S / 3 * g := mul_le_mul_of_nonneg_right (by linarith) hg0.le
          _ = h * (S / 3) * g := by ring
          _ ≤ h * g * g := by gcongr
          _ = h * g ^ 2 := by ring
          _ ≤ 2000 * (h + t) * Wt := a1
          _ ≤ 2000 * (x + h) * Wt := by gcongr
          _ = 4000 * (1 / 2 * (x + h) * Wt) := by ring
          _ ≤ _ := by gcongr
      have a4 : 100 * A ≤ g := by
        have : 100 * A * (h + t) ≤ g * (h + t) := by
          have b1 : 100 * A * (h + t) ≤ 100 * A * (3 / 1000 * A) := by gcongr
          have b2 : A ^ 2 ≤ (11 / 10 * P) ^ 2 := by gcongr
          have : 0 ≤ P ^ 2 := by positivity
          linarith
        exact le_of_mul_le_mul_right this hy
      have a5 : B / 72 * (100 * A) ≤ B / 72 * g := by gcongr
      linarith
    · have a1 := H.thin K W hs d1
      have a4 : 100 * A ≤ g := by
        have : 100 * A * (h + t) ≤ g * (h + t) := by
          have b1 : 100 * A * (h + t) ≤ 100 * A * (3 / 1000 * A) := by gcongr
          have b2 : A ^ 2 ≤ (11 / 10 * P) ^ 2 := by gcongr
          have : 0 ≤ P ^ 2 := by positivity
          linarith
        exact le_of_mul_le_mul_right this hy
      have a3 : B / 24 * (100 * A) ≤ 4000000 * (rh * Wt) := by
        calc B / 24 * (100 * A) ≤ h * S * g := mul_le_mul e1 a4 (by positivity) (by linarith)
          _ ≤ 2000000 * (h + t) * Wt := a1
          _ ≤ 2000000 * (x + h) * Wt := by gcongr
          _ = 4000000 * (1 / 2 * (x + h) * Wt) := by ring
          _ ≤ _ := by gcongr
      linarith
  · -- `h m > B/400`
    have e1 : A ≤ B := by
      by_contra h'; push Not at h'
      have := C.Am
      have : 2 * (B + m) * m ≤ 2 * (A + A) * (A / 500) := by gcongr <;> linarith
      nlinarith
    have e2 : h * A ^ 4 ≤ 180 * A ^ 2 * (rh * Wt) := by
      have : (h + x) ^ 2 ≤ (3 / 1000 * A) ^ 2 := by gcongr
      calc h * A ^ 4 ≤ 20000000 * (h + x) ^ 2 * (rh * Wt) := h3
        _ ≤ 20000000 * (3 / 1000 * A) ^ 2 * (rh * Wt) := by gcongr
        _ = _ := by ring
    have e3 : A ^ 2 * (h * A ^ 2) ≤ A ^ 2 * (180 * (rh * Wt)) := by linarith
    have e4 := le_of_mul_le_mul_left e3 (by positivity)
    have e5 : 3 / 4 * (B * (B / 400)) ≤ h * A ^ 2 := by
      have a1 : h * (3 * (B + m) * m / 4) ≤ h * A ^ 2 := by gcongr; exact C.mA
      have a2 : B * (B / 400) ≤ B * (h * m) := by gcongr
      have a3 : 0 ≤ h * m * m := by positivity
      linarith
    have e6 : A * B ≤ B * B := by gcongr
    linarith

/-- **The lower infimum**: `ρ W ≥ 10⁻¹⁰ B K`. -/
theorem inf_all (hρ : 1 / 2 * (x + h) ≤ rh) : B * Kc ≤ 10 ^ 10 * (rh * Wt) := by
  have hW := H.W_B W C; have hB4 := C.B4; have hh := H.h1; have hx2 := H.x2; have hxA := H.xA
  have hW0 : 0 ≤ Wt := by linarith
  have h2 : 1 / 2 * (x + h) * Wt ≤ rh * Wt := by gcongr
  have hZ : 0 ≤ rh * Wt := le_trans (by positivity) h2
  have hKc := C.hK
  rcases lt_or_ge (12 * (A + h)) Q with hQ | hQ
  · have hs : σ = 1 := by
      rcases H.hσ with hs | hs
      · exact hs
      · have h1 := H.hc; have h2 := H.cA; rw [hs] at h1; linarith
    exact H.inf_big K W C hs hQ hρ
  rcases le_or_gt (A / 2) h with hA | hA
  · have h3 : Kc ≤ 39 * h := by linarith
    calc B * Kc ≤ 4096 * Wt * (39 * h) := by
          have : 0 ≤ Kc := by linarith [H.Q1]
          gcongr
      _ = 319488 * (1 / 2 * h * Wt) := by ring
      _ ≤ 319488 * (1 / 2 * (x + h) * Wt) := by gcongr; linarith
      _ ≤ _ := by linarith
  · have h3 : B * Kc ≤ B * (20 * A) := by gcongr; linarith
    rcases le_or_gt (A / 500) x with hx | hx
    · have : B * (20 * A) ≤ 10 ^ 9 * (1 / 2 * (x + h) * Wt) := by
        calc B * (20 * A) ≤ 4096 * Wt * (20 * (500 * (x + h))) := by gcongr <;> linarith
          _ = 81920000 * (1 / 2 * (x + h) * Wt) := by ring
          _ ≤ _ := by gcongr; norm_num
      linarith
    · linarith [H.inf_small K W C hA hx hρ]

/-- For `Q > 12(A + h)`, `h ≥ A/2` the bound has the factor `1 + χ`; here `y = A^{1/3}`. -/
theorem inf_chi {y : ℝ} (hs : σ = 1) (hQ : 12 * (A + h) < Q) (hA : A / 2 ≤ h) (hy1 : 1 ≤ y) (hy : y ^ 3 = A)
    (hρ : ∀ τ, τ ≤ x → τ ≤ w → τ ≤ h → 1 / 2 * (x + h) * √τ ≤ rh) :
    B * Kc * (2 * y) ≤ 10 ^ 10 * (rh * Wt) := by
  have hW := H.W_B W C; have hB4 := C.B4; have hh := H.h1; have hx2 := H.x2; have hxA := H.xA
  have hw2 := H.w2; have hB := C.BA; have hKc := C.hK; have hxw := H.hxw
  have hW0 : 0 ≤ Wt := by linarith
  have hQ0 : 0 < Q := by linarith
  have hA0 : 0 < A := by linarith
  have hrh : 0 ≤ rh := le_trans (by positivity) (hρ 1 (by linarith) (by linarith) hh)
  have target : B * Kc * (2 * y) ≤ 4.4 * (y ^ 7 * Q) := by
    calc B * Kc * (2 * y) ≤ 2 * A ^ 2 * (11 / 10 * Q) * (2 * y) := by
          have : 0 ≤ Kc := by linarith
          gcongr; linarith
      _ = 4.4 * (y ^ 7 * Q) := by rw [← hy]; ring
  refine target.trans ?_
  have hyQ : y ^ 3 ≤ Q := by linarith
  rcases lt_or_ge w (h / 2) with hwh | hwh
  · -- small `w`
    have hwt : w = h + t - v := by rw [H.hw, hs]; ring
    have hv : h / 2 ≤ v := by linarith [H.t1]
    have h1 : h * R ≤ 64 * Wt := by
      have : h / 2 * R ≤ v * R := by have := H.R0; gcongr
      linarith [W.wR]
    have h2 := (H.R_low hs).2
    have het : Q / 2 ≤ et := by rw [H.het, hs]; linarith
    have h3 : h * Q ^ 4 ≤ 256 * w ^ 3 * Wt := by
      have a1 : (Q * (Q / 2)) ^ 2 ≤ (Q * et) ^ 2 := by gcongr
      calc h * Q ^ 4 = 4 * (h * (Q * (Q / 2)) ^ 2) := by ring
        _ ≤ 4 * (h * (R * w ^ 3)) := by gcongr; linarith
        _ = 4 * w ^ 3 * (h * R) := by ring
        _ ≤ 4 * w ^ 3 * (64 * Wt) := by gcongr
        _ = _ := by ring
    obtain ⟨r, hr⟩ : ∃ r, r = √w := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = √h := ⟨_, rfl⟩
    have hr0 : 0 < r := hr ▸ Real.sqrt_pos.2 (by linarith)
    have hk0 : 0 < k := hk ▸ Real.sqrt_pos.2 (by linarith)
    have hr2 : r ^ 2 = w := by rw [hr, Real.sq_sqrt (by linarith)]
    have hk2 : k ^ 2 = h := by rw [hk, Real.sq_sqrt (by linarith)]
    have hrk : r ≤ k := by rw [hr, hk]; exact Real.sqrt_le_sqrt (by linarith)
    have h4 : 1 / 2 * h * r ≤ rh := by
      refine le_trans ?_ (hρ w (by linarith [H.hx, H.t1]) le_rfl (by linarith))
      rw [← hr]; gcongr; linarith
    -- `k⁴ Q⁴ r ≤ 512 r⁶ ρ W`
    have h5 : k ^ 4 * Q ^ 4 * r ≤ 512 * (rh * Wt) * r ^ 6 := by
      calc k ^ 4 * Q ^ 4 * r = h * r * (h * Q ^ 4) := by rw [← hk2]; ring
        _ ≤ h * r * (256 * w ^ 3 * Wt) := by gcongr
        _ = 512 * w ^ 3 * (1 / 2 * h * r * Wt) := by ring
        _ ≤ 512 * w ^ 3 * (rh * Wt) := by gcongr
        _ = _ := by rw [← hr2]; ring
    have h6 : k ^ 4 * Q ^ 4 ≤ k ^ 4 * (512 * (rh * Wt) * k) := by
      have : k ^ 4 * Q ^ 4 * r ≤ 512 * (rh * Wt) * r ^ 5 * r := by linarith
      have h7 := le_of_mul_le_mul_right this hr0
      calc k ^ 4 * Q ^ 4 ≤ 512 * (rh * Wt) * r ^ 5 := h7
        _ ≤ 512 * (rh * Wt) * k ^ 5 := by gcongr
        _ = _ := by ring
    have h7 := le_of_mul_le_mul_left h6 (by positivity)
    have h8 : y * k ≤ Q := by
      have a1 : y ^ 2 ≤ y ^ 3 := pow_le_pow_right₀ hy1 (by norm_num)
      have a2 : (y * k) ^ 2 ≤ Q ^ 2 := by
        calc (y * k) ^ 2 = y ^ 2 * k ^ 2 := by ring
          _ ≤ Q * Q := by gcongr <;> linarith
          _ = Q ^ 2 := by ring
      exact (abs_le_of_sq_le_sq' a2 hQ0.le).2
    have h9 : y ^ 7 * Q * k ≤ 512 * (rh * Wt) * k := by
      calc y ^ 7 * Q * k = y ^ 3 * y ^ 3 * (y * k) * Q := by ring
        _ ≤ Q * Q * Q * Q := by gcongr
        _ = Q ^ 4 := by ring
        _ ≤ _ := h7
    have h10 := le_of_mul_le_mul_right h9 hk0
    have : 0 ≤ rh * Wt := by positivity
    linarith
  · -- `w ≥ h/2`
    have b1 : Q ^ 4 ≤ 10 ^ 8 * h ^ 2 * Wt := by
      have := H.big_Q K W hs hQ
      have h1 : (h + x) ^ 2 ≤ (3 * h) ^ 2 := by gcongr; linarith
      have h2 : 2200000 * (h + x) ^ 2 * Wt ≤ 2200000 * (3 * h) ^ 2 * Wt := by gcongr
      have : 0 ≤ h ^ 2 * Wt := by positivity
      linarith
    have b2 : A ^ 4 ≤ 10 ^ 7 * (x ^ 3 * Wt) := by
      rcases lt_or_ge x (A / 2) with hx | hx
      · obtain ⟨x1, -, x3⟩ := H.X_small hx
        have h1 : X ≤ 256 * Wt := by linarith [W.w1, H.M8]
        have : 2 * x ^ 3 * X ≤ 2 * x ^ 3 * (256 * Wt) := by gcongr
        have : 0 ≤ x ^ 3 * Wt := by positivity
        linarith
      · have h1 : A * h ^ 2 ≤ 1000000 * Wt * h ^ 2 := by
          have a1 : (12 * (A + h)) ^ 4 ≤ Q ^ 4 := by gcongr
          have a2 : A ^ 2 * h ^ 2 ≤ (A + h) ^ 4 := by
            calc A ^ 2 * h ^ 2 ≤ (A + h) ^ 2 * (A + h) ^ 2 := by gcongr <;> linarith
              _ = _ := by ring
          have a3 : A * h ^ 2 ≤ A ^ 2 * h ^ 2 := by
            have : A * 1 ≤ A * A := by gcongr; linarith
            gcongr; linarith
          have a4 : 0 ≤ h ^ 2 * Wt := by positivity
          linarith
        have h2 := le_of_mul_le_mul_right h1 (by positivity)
        have h3 : A ^ 3 ≤ (2 * x) ^ 3 := by gcongr; linarith
        calc A ^ 4 = A ^ 3 * A := by ring
          _ ≤ (2 * x) ^ 3 * (1000000 * Wt) := by gcongr
          _ ≤ _ := by have : 0 ≤ x ^ 3 * Wt := by positivity
                      linarith
    have b3 : h ^ 2 * x ≤ 16 * rh ^ 2 := by
      have h1 := hρ (x / 4) (by linarith) (by linarith) (by linarith)
      have h2 : 1 / 2 * h * √(x / 4) ≤ rh := le_trans (by gcongr; linarith) h1
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      have h4 : (1 / 2 * h * √(x / 4)) ^ 2 = 1 / 4 * h ^ 2 * (x / 4) := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      linarith
    -- the sixth power
    have b4 : h ^ 4 * (A ^ 4 * (Q ^ 4) ^ 5) ≤ h ^ 4 * (4096 * 10 ^ 47 * (h ^ 4 * (rh * Wt) ^ 6)) := by
      calc h ^ 4 * (A ^ 4 * (Q ^ 4) ^ 5) ≤ h ^ 4 * (10 ^ 7 * (x ^ 3 * Wt) * (10 ^ 8 * h ^ 2 * Wt) ^ 5) := by gcongr
        _ = 10 ^ 47 * h ^ 8 * (h ^ 2 * x) ^ 3 * Wt ^ 6 := by ring
        _ ≤ 10 ^ 47 * h ^ 8 * (16 * rh ^ 2) ^ 3 * Wt ^ 6 := by gcongr
        _ = _ := by ring
    have b5 := le_of_mul_le_mul_left b4 (by positivity)
    have b6 : A ^ 14 * Q ^ 6 * h ^ 4 ≤ A ^ 4 * (Q ^ 4) ^ 5 := by
      calc A ^ 14 * Q ^ 6 * h ^ 4 = A ^ 4 * (A ^ 10 * Q ^ 6 * h ^ 4) := by ring
        _ ≤ A ^ 4 * (Q ^ 10 * Q ^ 6 * Q ^ 4) := by gcongr <;> linarith
        _ = _ := by ring
    have b7 : A ^ 14 * Q ^ 6 * h ^ 4 ≤ 4096 * 10 ^ 47 * (rh * Wt) ^ 6 * h ^ 4 := by linarith
    have b8 := le_of_mul_le_mul_right b7 (by positivity)
    have b9 : (4.4 * (y ^ 7 * Q)) ^ 6 ≤ (10 ^ 10 * (rh * Wt)) ^ 6 := by
      have e1 : (4.4 * (y ^ 7 * Q)) ^ 6 = 4.4 ^ 6 * (A ^ 14 * Q ^ 6) := by rw [← hy]; ring
      have e2 : 0 ≤ (rh * Wt) ^ 6 := by positivity
      rw [e1, mul_pow]
      linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) b9
end OutSite

end UniformGap

/-
"Which Wave at Zero?" (`masses.tex`), Section 2, the left end at energies `σ > 0`: the standing wave has the data at the corners.
-/
import ZeroWaves.WaveSol
import ZeroWaves.WaveLeftA

namespace ZeroWaves.LeftB

open Complex Set Filter Topology ZeroWaves.LeftA ZeroWaves.Sl ZeroWaves.Phase ZeroWaves.Ser PhaseRule PhaseRule.Connection HalfStrip
open scoped ComplexConjugate

theorem Pt.smul {V : ℝ × ℝ → ℝ} {σ : ℝ} {closed : Prop} {F G Fs Gs : ℝ × ℝ → ℝ} (P : Pt V σ closed F G Fs Gs) (l : ℝ) :
    Pt V σ closed (fun p => l * F p) (fun p => l * G p) (fun p => l * Fs p) (fun p => l * Gs p) where
  dF p hp := (P.dF p hp).const_mul l
  dG p hp := (P.dG p hp).const_mul l
  dFt p hp := ((P.dFt p hp).const_mul l).congr_deriv (by ring)
  dGt p hp := ((P.dGt p hp).const_mul l).congr_deriv (by ring)
  cF := P.cF.const_mul l
  cG := P.cG.const_mul l
  cFs := P.cFs.const_mul l
  cGs := P.cGs.const_mul l
  left t ht := by rw [P.left t ht, mul_zero]
  low s hs := by rw [P.low s hs, mul_zero]
  high hc s hs := by rw [P.high hc s hs, mul_zero]
  free hc s hs := by rw [P.free hc s hs, mul_zero]
  corner := by
    obtain ⟨C, r, hC, hr, hr1, h⟩ := P.corner
    refine ⟨|l| * C, r, by positivity, hr, hr1, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := h p hp
    refine ⟨fun hd => ?_, fun hd => ?_⟩
    · rw [abs_mul, abs_mul, mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left (h1 hd).1 (abs_nonneg l), mul_le_mul_of_nonneg_left (h1 hd).2 (abs_nonneg l)⟩
    · rw [abs_mul, abs_mul, mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_left (h2 hd).1 (abs_nonneg l), mul_le_mul_of_nonneg_left (h2 hd).2 (abs_nonneg l)⟩

theorem amp_Tz (m dn : ℕ) (z : ℂ) : (End.left m dn).amp z = Tz m (dn / 2) z := by
  simp only [End.amp, Tz, two_cpow]
  rw [mul_div_assoc]
  push_cast
  congr 2; ring

theorem isSol_div {m n lam ρ : ℝ} {E c : ℂ} {f : ℂ → ℂ} (h : IsSol m n lam ρ E f) : IsSol m n lam ρ E fun w => f w / c := by
  have h1 : (fun w => f w / c) = fun w => c⁻¹ * f w := funext fun w => by ring
  rw [h1]
  exact Sol.smul (isSol_iff.1 h) c⁻¹

theorem sing_div {m : ℕ} {f : ℂ → ℂ} {b : ℂ} (h : SingularAt m f b) (hb : b ≠ 0) : SingularAt m (fun w => f w / b) 1 := by
  have := h.div_const b
  rw [div_self hb] at this
  refine this.congr fun x => ?_
  ring

variable {m dn R : ℕ} {θ : ℝ → ℝ}

theorem left_pt (P : Good.Ph (.left m dn) R θ) (hF : (End.left m dn).Freq R) {σ : ℝ} (hσ : 0 < σ) :
    ∃ F G Fs' Gs' : ℝ × ℝ → ℝ, Pt (potential m (dn / 2) 0 0) σ (Even dn) F G Fs' Gs' ∧
      ∀ y > 0, ∀ t, Fun.Fs (pa (.left m dn)) R θ Fam.l0 σ (y, t) = F (y, t) ∧ Fun.Gs (pa (.left m dn)) R θ Fam.l0 σ (y, t) = G (y, t) := by
  have hR0 : (R : ℝ) ≠ 0 := by exact_mod_cast hF.1.ne'
  set κ := kap R σ with hκ
  have hk : κ.im ≠ 0 := im_kap hF.1 hσ.ne'
  have hk' : (-κ).im ≠ 0 := by rw [neg_im]; exact neg_ne_zero.2 hk
  have a1 := (amp_an (.left m dn) hk).2
  have a2 := (amp_an (.left m dn) hk').2
  obtain ⟨l, hl⟩ := KK_im P hσ.ne'
  have hpar : R % 2 = dn % 2 := by have := hF.2; simp only [End.Integral, Nat.even_iff] at this; omega
  have hκ2 : κ = R / 2 + (σ / R : ℝ) * I := by rw [hκ, kap]; push_cast; ring
  have hc : cL m ≠ 0 := cL_ne_zero m
  have s1 := fl_sing m (dn / 2) dn hk'
  have s2 := fl_sing m (dn / 2) dn hk
  rw [← amp_Tz] at s1 s2
  have q : ∀ z : ℂ, z.im ≠ 0 → IsSol m (dn / 2) ((dn : ℤ) : ℝ) (0 ^ 2) (z ^ 2 / 4) (fl m (dn / 2) dn z) := fun z hz => by
    rw [isSol_iff]
    have := (fl_spec m (dn / 2) dn hz).1
    unfold qL at this
    push_cast
    rw [zero_pow two_ne_zero]
    exact this
  obtain ⟨F, G, eF, eG, hP⟩ := left_data (m := m) (dn := dn) (lam := dn) (by simp) 0 hpar (p := σ / R) (div_pos hσ (by exact_mod_cast hF.1)) (E := κ ^ 2 / 4)
    (f := fun w => fl m (dn / 2) dn (-κ) w / (cL m * (End.left m dn).amp (-κ))) (g := fun w => fl m (dn / 2) dn κ w / (cL m * (End.left m dn).amp κ))
    (isSol_div (by have := q (-κ) hk'; rwa [neg_sq] at this)) (isSol_div (q κ hk))
    (fun w hw => by
      have := fl_mult m (dn / 2) dn hk' w hw
      dsimp only
      rw [this, neg_neg, mu, hκ2, mul_div_assoc])
    (fun w hw => by
      have := fl_mult m (dn / 2) dn hk w hw
      dsimp only
      rw [this, mu, hκ2, mul_div_assoc, mul_neg])
    (sing_div s1 (mul_ne_zero hc a2)) (sing_div s2 (mul_ne_zero hc a1))
  have hE : 4 * (κ ^ 2 / 4).im = σ := by
    rw [show κ ^ 2 / 4 = ((R ^ 2 / 16 - (σ / R) ^ 2 / 4 : ℝ) : ℂ) + ((σ / 4 : ℝ) : ℂ) * I by
      have : (R : ℂ) ≠ 0 := by exact_mod_cast hF.1.ne'
      rw [hκ2]; push_cast; field_simp; linear_combination (σ : ℂ) ^ 2 * 64 * I_sq]
    rw [add_im, ofReal_im, im_ofReal_mul, I_im]; ring
  have hV : potential (m : ℝ) (dn / 2) ((dn : ℤ) : ℝ) 0 = potential m (dn / 2) 0 0 := by funext p; simp [potential]
  rw [hE, hV] at hP
  have key : ∀ y > 0, ∀ t, Fam.KK (pa (.left m dn)) R θ Fam.l0 y t σ = l * normSq (cL m) * LinearTest.kk F G (Prod.pt y t) := fun y hy t => by
    have hw : Prod.pt y t ∈ LinearTest.Rp := by simpa [LinearTest.Rp, Prod.pt] using hy
    have hc' : conj (cL m) ≠ 0 := (map_ne_zero _).2 hc
    have a1' : conj ((End.left m dn).amp κ) ≠ 0 := (map_ne_zero _).2 a1
    have e : fl m (dn / 2) dn (-κ) (Prod.pt y t) / (End.left m dn).amp (-κ) * conj (fl m (dn / 2) dn κ (Prod.pt y t) / (End.left m dn).amp κ) =
        ((normSq (cL m) : ℝ) : ℂ) * (fl m (dn / 2) dn (-κ) (Prod.pt y t) / (cL m * (End.left m dn).amp (-κ)) *
          conj (fl m (dn / 2) dn κ (Prod.pt y t) / (cL m * (End.left m dn).amp κ))) := by
      rw [← mul_conj, map_div₀, map_div₀, map_mul]
      field_simp
    rw [hl y hy t, LinearTest.kk, eF hw, eG hw, mul_assoc, ← im_ofReal_mul (normSq _), ← e]
    rfl
  refine ⟨_, _, _, _, Pt.smul hP (Fun.cst * (l * normSq (cL m))), fun y hy t => ?_⟩
  have u1 : LinearTest.up (y, t) = Prod.pt y t := rfl
  have u2 : LinearTest.dn (y, t) = Prod.pt y (-t) := by simp [LinearTest.dn, Prod.pt]; ring
  constructor
  · simp only [Fun.Fs, key y hy, LinearTest.od, u1, u2]; ring
  · simp only [Fun.Gs, key y hy, LinearTest.ev, u1, u2]; ring

end ZeroWaves.LeftB

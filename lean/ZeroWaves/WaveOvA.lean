/-
"Which Wave at Zero?" (`masses.tex`), Section 3: bounds of the waves, of the free waves and of their differences at large `y`, uniform and Lipschitz in the energy.
-/
import ZeroWaves.WaveSame
import ZeroWaves.WaveExists

namespace ZeroWaves.OvA

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.Ser ZeroWaves.Pair ZeroWaves.H

variable {E : End} {R L : ℕ} {θ θ' : ℝ → ℝ}

/-- `A` is a component of the waves, `B` the same component of the free waves. -/
structure Nb (S : ℝ) (A B : ℝ → ℝ × ℝ → ℝ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  a : ∀ σ ∈ Icc (-S) S, ∀ p : ℝ × ℝ, 1 ≤ p.1 → |A σ p| ≤ C * Real.exp (p.1 / 4)
  b : ∀ σ ∈ Icc (-S) S, ∀ p : ℝ × ℝ, 1 ≤ p.1 → |B σ p| ≤ C * Real.exp (p.1 / 4)
  d : ∀ σ ∈ Icc (-S) S, ∀ p : ℝ × ℝ, 1 ≤ p.1 → |A σ p - B σ p| ≤ C * Real.exp (-(3 / 4 * p.1))
  la : ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S, ∀ p : ℝ × ℝ, 1 ≤ p.1 → |A τ p - A σ p| ≤ C * Real.exp (p.1 / 4) * |σ - τ|
  ld : ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S, ∀ p : ℝ × ℝ, 1 ≤ p.1 → |(A τ p - B τ p) - (A σ p - B σ p)| ≤ C * Real.exp (-(3 / 4 * p.1)) * |σ - τ|

theorem Nb.neg_congr {S C : ℝ} {A B A' B' : ℝ → ℝ × ℝ → ℝ} (h : Nb S A B C) (h1 : ∀ σ p, 1 ≤ p.1 → A' σ p = -A σ p) (h2 : ∀ σ p, 1 ≤ p.1 → B' σ p = -B σ p) : Nb S A' B' C where
  nonneg := h.nonneg
  a σ hσ p hp := by rw [h1 σ p hp, abs_neg]; exact h.a σ hσ p hp
  b σ hσ p hp := by rw [h2 σ p hp, abs_neg]; exact h.b σ hσ p hp
  d σ hσ p hp := by rw [h1 σ p hp, h2 σ p hp, ← abs_neg]; exact le_trans (le_of_eq (by congr 1; ring)) (h.d σ hσ p hp)
  la σ hσ τ hτ p hp := by rw [h1 σ p hp, h1 τ p hp, ← abs_neg]; exact le_trans (le_of_eq (by congr 1; ring)) (h.la σ hσ τ hτ p hp)
  ld σ hσ τ hτ p hp := by rw [h1 σ p hp, h1 τ p hp, h2 σ p hp, h2 τ p hp, ← abs_neg]; exact le_trans (le_of_eq (by congr 1; ring)) (h.ld σ hσ τ hτ p hp)

theorem Nb.mono {S C C' : ℝ} {A B : ℝ → ℝ × ℝ → ℝ} (h : Nb S A B C) (hC : C ≤ C') : Nb S A B C' where
  nonneg := h.nonneg.trans hC
  a σ hσ p hp := (h.a σ hσ p hp).trans (by gcongr)
  b σ hσ p hp := (h.b σ hσ p hp).trans (by gcongr)
  d σ hσ p hp := (h.d σ hσ p hp).trans (by gcongr)
  la σ hσ τ hτ p hp := (h.la σ hσ τ hτ p hp).trans (by gcongr)
  ld σ hσ τ hτ p hp := (h.ld σ hσ τ hτ p hp).trans (by gcongr)

theorem lip {f : ℝ → ℝ} {S C : ℝ} (hf : ∀ s, DifferentiableAt ℝ f s) (h : ∀ s ∈ Icc (-S) S, |deriv f s| ≤ C) {σ τ : ℝ} (hσ : σ ∈ Icc (-S) S) (hτ : τ ∈ Icc (-S) S) :
    |f τ - f σ| ≤ C * |σ - τ| := by
  have := (convex_Icc (-S) S).norm_image_sub_le_of_norm_deriv_le (f := f) (fun s _ => hf s) (fun s hs => h s hs) hσ hτ
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm τ σ] at this

theorem nb (H : Good E R θ) {l} (hl : Rch l) (S : ℝ) :
    ∃ C, Nb S (Fs (pa E) R θ l) (Fs 0 R θ l) C ∧ Nb S (Gs (pa E) R θ l) (Gs 0 R θ l) C := by
  have h1 : (1 : ℝ) ∈ E.rad := rad_pos one_pos
  obtain ⟨C₀, p0, b0⟩ := Fam.bounds H.pos H.hol H.gate hl (ok_rad h1) 0 S
  obtain ⟨C₁, p1, b1⟩ := Fam.bounds H.pos H.hol H.gate hl (ok_rad h1) 1 S
  obtain ⟨C₂, p2, b2⟩ := Fam.bounds H.pos H.hol gate_zero hl (ok_zero 1) 0 S
  set C := C₀ + C₁ + C₂ with hC
  have l0 : C₀ ≤ C := by linarith
  have l1 : C₁ ≤ C := by linarith
  have l2 : C₂ ≤ C := by linarith
  have hC0 : 0 ≤ C := by linarith
  have ey : ∀ y : ℝ, 1 ≤ y → Real.exp (|y| / 4) = Real.exp (y / 4) := fun y hy => by rw [abs_of_nonneg (by linarith)]
  have ed : ∀ y : ℝ, 1 ≤ y → Real.exp (|y| / 4) * Real.exp (-y) = Real.exp (-(3 / 4 * y)) := fun y hy => by rw [ey y hy, ← Real.exp_add]; congr 1; ring
  have an : ∀ y : ℝ, 1 ≤ y → ∀ t s, DifferentiableAt ℝ (KK (pa E) R θ l y t) s := fun y hy t s => (KK_an H.pos H.hol H.gate hl (ok_rad (rad_up h1 hy)) t s).differentiableAt
  have an0 : ∀ y t s, DifferentiableAt ℝ (KK 0 R θ l y t) s := fun y t s => (KK_an H.pos H.hol gate_zero hl (ok_zero y) t s).differentiableAt
  have ka : ∀ y : ℝ, 1 ≤ y → ∀ t, ∀ σ ∈ Icc (-S) S, |KK (pa E) R θ l y t σ| ≤ C * Real.exp (y / 4) := fun y hy t σ hσ => by
    have := (b0 y hy t σ hσ).1; rw [iteratedDeriv_zero, ey y hy] at this; exact this.trans (by gcongr)
  have kb : ∀ y : ℝ, 1 ≤ y → ∀ t, ∀ σ ∈ Icc (-S) S, |KK 0 R θ l y t σ| ≤ C * Real.exp (y / 4) := fun y hy t σ hσ => by
    have := (b2 y hy t σ hσ).1; rw [iteratedDeriv_zero, ey y hy] at this; exact this.trans (by gcongr)
  have kd : ∀ y : ℝ, 1 ≤ y → ∀ t, ∀ σ ∈ Icc (-S) S, |KK (pa E) R θ l y t σ - KK 0 R θ l y t σ| ≤ C * Real.exp (-(3 / 4 * y)) := fun y hy t σ hσ => by
    have := (b0 y hy t σ hσ).2; rw [iteratedDeriv_zero, ed y hy] at this; exact this.trans (by gcongr)
  have kla : ∀ y : ℝ, 1 ≤ y → ∀ t, ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S, |KK (pa E) R θ l y t τ - KK (pa E) R θ l y t σ| ≤ C * Real.exp (y / 4) * |σ - τ| := fun y hy t σ hσ τ hτ =>
    lip (an y hy t) (fun s hs => by have := (b1 y hy t s hs).1; rw [iteratedDeriv_one, ey y hy] at this; exact this.trans (by gcongr)) hσ hτ
  have kld : ∀ y : ℝ, 1 ≤ y → ∀ t, ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S,
      |(KK (pa E) R θ l y t τ - KK 0 R θ l y t τ) - (KK (pa E) R θ l y t σ - KK 0 R θ l y t σ)| ≤ C * Real.exp (-(3 / 4 * y)) * |σ - τ| := fun y hy t σ hσ τ hτ =>
    lip (f := fun s => KK (pa E) R θ l y t s - KK 0 R θ l y t s) (fun s => (an y hy t s).sub (an0 y t s))
      (fun s hs => by have := (b1 y hy t s hs).2; rw [iteratedDeriv_one, ed y hy] at this; exact this.trans (by gcongr)) hσ hτ
  have hc : 0 ≤ cst := Real.sqrt_nonneg _
  have two : ∀ {u v B : ℝ}, |u| ≤ B → |v| ≤ B → |cst * ((u - v) / 2)| ≤ cst * B ∧ |cst * ((v + u) / 2)| ≤ cst * B := fun {u v B} h1 h2 => by
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    obtain ⟨h5, h6⟩ := abs_le.1 h2
    rw [abs_mul, abs_mul, abs_of_nonneg hc]
    exact ⟨mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hc, mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hc⟩
  refine ⟨cst * C, ⟨by positivity, fun σ hσ p hp => ?_, fun σ hσ p hp => ?_, fun σ hσ p hp => ?_, fun σ hσ τ hτ p hp => ?_, fun σ hσ τ hτ p hp => ?_⟩,
    ⟨by positivity, fun σ hσ p hp => ?_, fun σ hσ p hp => ?_, fun σ hσ p hp => ?_, fun σ hσ τ hτ p hp => ?_, fun σ hσ τ hτ p hp => ?_⟩⟩
  · exact (two (ka p.1 hp (-p.2) σ hσ) (ka p.1 hp p.2 σ hσ)).1.trans (le_of_eq (by ring))
  · exact (two (kb p.1 hp (-p.2) σ hσ) (kb p.1 hp p.2 σ hσ)).1.trans (le_of_eq (by ring))
  · exact (le_of_eq (by simp only [Fs]; congr 1; ring)).trans ((two (kd p.1 hp (-p.2) σ hσ) (kd p.1 hp p.2 σ hσ)).1.trans (le_of_eq (by ring)))
  · exact (le_of_eq (by simp only [Fs]; congr 1; ring)).trans ((two (kla p.1 hp (-p.2) σ hσ τ hτ) (kla p.1 hp p.2 σ hσ τ hτ)).1.trans (le_of_eq (by ring)))
  · exact (le_of_eq (by simp only [Fs]; congr 1; ring)).trans ((two (kld p.1 hp (-p.2) σ hσ τ hτ) (kld p.1 hp p.2 σ hσ τ hτ)).1.trans (le_of_eq (by ring)))
  · exact (two (ka p.1 hp (-p.2) σ hσ) (ka p.1 hp p.2 σ hσ)).2.trans (le_of_eq (by ring))
  · exact (two (kb p.1 hp (-p.2) σ hσ) (kb p.1 hp p.2 σ hσ)).2.trans (le_of_eq (by ring))
  · exact (le_of_eq (by simp only [Gs]; congr 1; ring)).trans ((two (kd p.1 hp (-p.2) σ hσ) (kd p.1 hp p.2 σ hσ)).2.trans (le_of_eq (by ring)))
  · exact (le_of_eq (by simp only [Gs]; congr 1; ring)).trans ((two (kla p.1 hp (-p.2) σ hσ τ hτ) (kla p.1 hp p.2 σ hσ τ hτ)).2.trans (le_of_eq (by ring)))
  · exact (le_of_eq (by simp only [Gs]; congr 1; ring)).trans ((two (kld p.1 hp (-p.2) σ hσ τ hτ) (kld p.1 hp p.2 σ hσ τ hτ)).2.trans (le_of_eq (by ring)))

theorem dt_free (H : Good E R θ) (σ : ℝ) (p : ℝ × ℝ) : dt (Fs 0 R θ l0 σ) p = -Gs 0 R θ (ZeroWaves.H.Dt l0) σ p ∧ dt (Gs 0 R θ l0 σ) p = -Fs 0 R θ (ZeroWaves.H.Dt l0) σ p := by
  have h1 : ∀ t, HasDerivAt (fun t => KK 0 R θ l0 p.1 t σ) (KK 0 R θ (ZeroWaves.H.Dt l0) p.1 t σ) t := fun t => by
    simpa using KK_t H.pos H.hol gate_zero .base (ok_zero p.1) t σ 0
  have h2 := (h1 (-p.2)).comp p.2 (hasDerivAt_neg p.2)
  constructor
  · exact ((((h2.sub (h1 p.2)).div_const 2).const_mul cst).deriv).trans (by simp only [Gs]; ring)
  · exact (((((h1 p.2).add h2).div_const 2).const_mul cst).deriv).trans (by simp only [Fs]; ring)

/-- The four components at once. -/
theorem four (Q : Good E R θ) (S : ℝ) : ∃ C, Nb S (Fs (pa E) R θ l0) (Fs 0 R θ l0) C ∧ Nb S (Gs (pa E) R θ l0) (Gs 0 R θ l0) C ∧
    Nb S (fun σ => dt (Fs (pa E) R θ l0 σ)) (fun σ => dt (Fs 0 R θ l0 σ)) C ∧ Nb S (fun σ => dt (Gs (pa E) R θ l0 σ)) (fun σ => dt (Gs 0 R θ l0 σ)) C := by
  have h1 : (1 : ℝ) ∈ E.rad := rad_pos one_pos
  obtain ⟨C, a1, a2⟩ := nb Q .base S
  obtain ⟨C', a3, a4⟩ := nb Q (.t .base) S
  have k1 := a1.nonneg
  have k2 := a3.nonneg
  exact ⟨C + C', a1.mono (by linarith), a2.mono (by linarith),
    (a4.mono (by linarith)).neg_congr (fun σ p hp => CutW.dt_F Q .base (rad_up h1 hp) σ) (fun σ p _ => (dt_free Q σ p).1),
    (a3.mono (by linarith)).neg_congr (fun σ p hp => CutW.dt_G Q .base (rad_up h1 hp) σ) (fun σ p _ => (dt_free Q σ p).2)⟩

theorem exp_half (y : ℝ) : Real.exp (-(3 / 4 * y)) * Real.exp (y / 4) = Real.exp (-(y / 2)) := by rw [← Real.exp_add]; congr 1; ring

/-- One product. -/
theorem Nb.mul {S C C' : ℝ} {A B A' B' : ℝ → ℝ × ℝ → ℝ} (h : Nb S A B C) (h' : Nb S A' B' C') {σ τ : ℝ} (hσ : σ ∈ Icc (-S) S) (hτ : τ ∈ Icc (-S) S) {p : ℝ × ℝ} (hp : 1 ≤ p.1) :
    |(A σ p * A' τ p - B σ p * B' τ p) - (A σ p * A' σ p - B σ p * B' σ p)| ≤ 2 * C * C' * Real.exp (-(p.1 / 2)) * |σ - τ| ∧
    |A σ p * A' τ p - B σ p * B' τ p| ≤ 2 * C * C' * Real.exp (-(p.1 / 2)) := by
  have n1 := h.nonneg
  have n2 := h'.nonneg
  have key : ∀ {x x' z z' X X' Z Z' : ℝ}, |x| ≤ X → |x'| ≤ X' → |z| ≤ Z → |z'| ≤ Z' → 0 ≤ X → 0 ≤ Z → |x * x' + z * z'| ≤ X * X' + Z * Z' := fun a1 a2 a3 a4 a5 a6 => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul a1 a2 (abs_nonneg _) a5
    · exact mul_le_mul a3 a4 (abs_nonneg _) a6
  rw [← exp_half]
  constructor
  · refine (le_of_eq ?_).trans ((key (h.d σ hσ p hp) (h'.la σ hσ τ hτ p hp) (h.b σ hσ p hp) (h'.ld σ hσ τ hτ p hp) (by positivity) (by positivity)).trans (le_of_eq (by ring)))
    congr 1; ring
  · refine (le_of_eq ?_).trans ((key (h.d σ hσ p hp) (h'.a τ hτ p hp) (h.b σ hσ p hp) (h'.d τ hτ p hp) (by positivity) (by positivity)).trans (le_of_eq (by ring)))
    congr 1; ring

/-- The density of the pairing and the boundary density, against the free ones. -/
theorem dens (Q : Good E R θ) (Q' : Good E L θ') (S : ℝ) : ∃ C, 0 ≤ C ∧ ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S, ∀ p : ℝ × ℝ, 1 ≤ p.1 →
    |(Fs (pa E) R θ l0 σ p * Fs (pa E) L θ' l0 τ p + Gs (pa E) R θ l0 σ p * Gs (pa E) L θ' l0 τ p) - (Fs 0 R θ l0 σ p * Fs 0 L θ' l0 τ p + Gs 0 R θ l0 σ p * Gs 0 L θ' l0 τ p)|
      ≤ C * Real.exp (-(p.1 / 2)) ∧
    |(bdry (Fs (pa E) R θ l0 σ) (Gs (pa E) R θ l0 σ) (Fs (pa E) L θ' l0 τ) (Gs (pa E) L θ' l0 τ) p - bdry (Fs 0 R θ l0 σ) (Gs 0 R θ l0 σ) (Fs 0 L θ' l0 τ) (Gs 0 L θ' l0 τ) p) -
      (bdry (Fs (pa E) R θ l0 σ) (Gs (pa E) R θ l0 σ) (Fs (pa E) L θ' l0 σ) (Gs (pa E) L θ' l0 σ) p - bdry (Fs 0 R θ l0 σ) (Gs 0 R θ l0 σ) (Fs 0 L θ' l0 σ) (Gs 0 L θ' l0 σ) p)|
      ≤ C * Real.exp (-(p.1 / 2)) * |σ - τ| := by
  obtain ⟨C, a1, a2, a3, a4⟩ := four Q S
  obtain ⟨C', b1, b2, b3, b4⟩ := four Q' S
  have n1 := a1.nonneg
  have n2 := b1.nonneg
  refine ⟨8 * C * C', by positivity, fun σ hσ τ hτ p hp => ⟨?_, ?_⟩⟩
  · have h1 := (a1.mul b1 hσ hτ hp).2
    have h2 := (a2.mul b2 hσ hτ hp).2
    have h3 : 0 ≤ C * C' * Real.exp (-(p.1 / 2)) := by positivity
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have h1 := (a1.mul b4 hσ hτ hp).1
    have h2 := (a4.mul b1 hσ hτ hp).1
    have h3 := (a3.mul b2 hσ hτ hp).1
    have h4 := (a2.mul b3 hσ hτ hp).1
    simp only [bdry]
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end ZeroWaves.OvA

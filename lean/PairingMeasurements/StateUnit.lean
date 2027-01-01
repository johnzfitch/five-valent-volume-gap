/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the operator `e^{is log (1 + l_A)} e^{is (log (1 + l_B) - L)}` on an exact wave. It is the number
`Γ(q + i s / 2) / Γ(q - i s / 2)` up to a bounded error (`wave_W`). The modulus of the number comes from the unitarity, and only its phase is computed.
-/
import PairingMeasurements.StateResid
import PairingMeasurements.StateShift

namespace PairingMeasurements.State

open Matrix Finset VolumeGap ConservedQuantity Radial Wave SectorRow
open Box (sg sg_lt)

variable {a : Fin 5 → ℕ} {y : ℕ} {I K K' L' : Fin 5} {D D' : Dat} {e : ℕ → SpinIndex a → ℂ} {P P' : ℕ → ℕ → ℝ}

/-- A function of modulus one acts as an isometry. -/
lemma opc_unit {f : ℝ → ℂ} (hf : ∀ l, ‖f l‖ = 1) (v : EuclideanSpace ℂ (SpinIndex a)) : ‖opc a I K f v‖ = ‖v‖ := by
  have h1 : opc a I K (fun _ => 1) v = v := by unfold opc; rw [pairFun_const, one_smul]; exact Form.act_one _
  have h2 := ThreePairings.Word.norm_pairFun_le a I K (f := f) (g := fun _ => 1) (fun i => by rw [hf, norm_one]) v
  have h3 := ThreePairings.Word.norm_pairFun_le a I K (f := fun _ => 1) (g := f) (fun i => by rw [hf, norm_one]) v
  change ‖opc a I K f v‖ ≤ ‖opc a I K (fun _ => 1) v‖ at h2
  change ‖opc a I K (fun _ => 1) v‖ ≤ ‖opc a I K f v‖ at h3
  rw [h1] at h2 h3
  exact le_antisymm h2 h3

/-- The factor of the transform is bounded from both sides. -/
theorem chi_two (al be Δ Y : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) : ∃ (C : ℝ) (n₀ : ℕ), 0 < C ∧ ∀ D D' P P', Par al be Δ D → Two D D' P P' → n₀ ≤ D.n → ∀ t, |t| ≤ Y → ∀ χ : ℂ,
    (∀ κ < D.n, tv D P (ew D t) κ = χ * star (ew D' t κ)) → ‖χ‖ ≤ C ∧ 1 ≤ C * ‖χ‖ := by
  obtain ⟨c, C, n₀, hc, hC, h⟩ := norm_bounds al be Δ Y hbe
  obtain ⟨c', C', n₀', hc', hC', h'⟩ := norm_bounds ((al - be + Δ) / 2) ((be - al + Δ) / 2) (al + be) Y (by rw [abs_le]; have := (abs_le.1 hbe).2; constructor <;> linarith)
  refine ⟨√(C / c') + √(C' / c), max 2 (max n₀ n₀'), by positivity, fun D D' P P' hD t hn x hx χ hχ => ?_⟩
  have hn2 : (2 : ℝ) ≤ D.n := by exact_mod_cast (le_max_left _ _).trans hn
  have hL : 0 < Real.log D.n := Real.log_pos (by linarith)
  obtain ⟨a1, a2⟩ := h D hD ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) x hx
  obtain ⟨b1, b2⟩ := h' D' (hD.dual t) (by rw [t.hn]; exact (le_max_right _ _).trans ((le_max_right _ _).trans hn)) x hx
  rw [t.hn] at b1 b2
  have h3 := om_isometry t.sys (ew D x)
  simp only [norm_ew] at h3
  have h4 : ∑ κ ∈ range D.n, ‖∑ i ∈ range D.n, (om D P i κ : ℂ) * ew D x i‖ ^ 2 = ‖χ‖ ^ 2 * ∑ κ ∈ range D.n, md D' x κ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun κ hκ => ?_
    have := hχ κ (mem_range.1 hκ)
    unfold tv at this
    rw [this, norm_mul, norm_star, mul_pow, norm_ew]
  rw [h4] at h3
  have g1 : ‖χ‖ ^ 2 * c' ≤ C := by
    refine le_of_mul_le_mul_right ?_ hL
    have := mul_le_mul_of_nonneg_left b1 (sq_nonneg ‖χ‖)
    linarith
  have g2 : c ≤ ‖χ‖ ^ 2 * C' := by
    refine le_of_mul_le_mul_right ?_ hL
    have := mul_le_mul_of_nonneg_left b2 (sq_nonneg ‖χ‖)
    linarith
  constructor
  · exact (Real.le_sqrt_of_sq_le ((le_div_iff₀ hc').2 g1)).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · have h5 : 1 ≤ √(C' / c) * ‖χ‖ := by
      have h6 : 1 ≤ C' / c * ‖χ‖ ^ 2 := by rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
      have h7 := Real.one_le_sqrt.2 h6
      rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)] at h7
    have := mul_nonneg (Real.sqrt_nonneg (C / c')) (norm_nonneg χ)
    linarith

lemma phase_zero {q T K : ℝ} {c : ℝ → ℝ} (h : IsPhase q T K c) (hT : 0 ≤ T) : c 0 = 0 := by
  have h1 := h.1 0 (by simpa using hT) 0
  simpa [arcs] using h1

/-- The phase of the number, up to `O(|t| + 1 / n)`. -/
lemma phase_number {Y s₀ C₀ Kq Kb Kb' : ℝ} (hY : 0 ≤ Y) (hs₀ : 0 ≤ s₀) (hKb : 0 ≤ Kb) (hKb' : 0 ≤ Kb') {cq cb cb' : ℝ → ℝ} (h : Two D D' P P')
    (hq : IsPhase (ga D) (Y + s₀) Kq cq) (hb : IsPhase (gb D) (Y + s₀) Kb cb) (hb' : IsPhase (gb D') (Y + s₀) Kb' cb') {L : ℝ} (hL : |L - Real.log D.n| ≤ C₀ / D.n)
    {t s : ℝ} (ht : |t| ≤ Y) (hs : |s| ≤ s₀) :
    |(-(s * L) - Th D D' t + Th D D' (t + s / 2) + ((cq t + cb t) - (cq (t + s / 2) + cb (t + s / 2))) - ((cq (t + s / 2) + cb' (t + s / 2)) - (cq t + cb' t))) - (-(2 * cq (s / 2)))| ≤
      4 * Kq * |t| + (s₀ * (C₀ + 1) + (2 * Kb + 2 * Kb' + 4) * (Y + s₀)) / D.n := by
  set T := Y + s₀ with hT
  have hT0 : 0 ≤ T := by positivity
  set t₂ := t + s / 2 with ht₂
  have hn : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  have hn0 : (0 : ℝ) < D.n := by linarith
  have a1 : |t| ≤ T := by linarith
  have a3 : |s / 2| ≤ T := by rw [abs_div, abs_two]; linarith [abs_nonneg s]
  have a2 : |t₂| ≤ T := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]; linarith [abs_nonneg s]
  have q1 : |cq t| ≤ Kq * |t| := by
    have := hq.2 t 0 a1 (by simpa using hT0)
    rwa [phase_zero hq hT0, sub_zero, sub_zero] at this
  have q2 : |cq t₂ - cq (s / 2)| ≤ Kq * |t| := by
    have := hq.2 t₂ (s / 2) a2 a3
    rwa [show t₂ - s / 2 = t by rw [ht₂]; ring] at this
  have bd : ∀ {g K x : ℝ} {c : ℝ → ℝ}, 0 ≤ K → IsPhase g T K c → |x| ≤ T → |arcs g x D.n - x * Real.log (1 + D.n) - c x| ≤ K * T / D.n := fun {g K x c} hK hc hx => by
    refine (hc.1 x hx D.n).trans ?_
    gcongr
    linarith
  have b1 := abs_le.1 (bd hKb hb a1); have b2 := abs_le.1 (bd hKb hb a2)
  have b3 := abs_le.1 (bd hKb' hb' a1); have b4 := abs_le.1 (bd hKb' hb' a2)
  obtain ⟨g1, g2, g3⟩ := sg_lt D
  have h0 := D.al_nonneg
  have hC := D.hC
  have at1 : ∀ {x X : ℝ}, |x| ≤ T → (D.n : ℝ) ≤ X → |Real.arctan (x / X)| ≤ T / D.n := fun {x X} hx hX => by
    have hX0 : 0 < X := by linarith
    have h3 : |Real.arctan (x / X)| ≤ |x / X| := Real.abs_arctan_le_abs
    refine h3.trans ?_
    rw [abs_div, abs_of_pos hX0]
    exact div_le_div₀ hT0 hx hn0 hX
  have hA : (D.n : ℝ) ≤ D.A + sg D := by unfold Dat.A; linarith
  have hC' : (D.n : ℝ) ≤ D.C + 1 - sg D := by linarith
  have c1 := abs_le.1 (at1 a1 hA); have c2 := abs_le.1 (at1 a2 hA)
  have c3 := abs_le.1 (at1 a1 hC'); have c4 := abs_le.1 (at1 a2 hC')
  have l1 : |s * Real.log (1 + D.n) - s * L| ≤ s₀ * (C₀ + 1) / D.n := by
    rw [← mul_sub, abs_mul]
    have h3 : |Real.log (1 + D.n) - L| ≤ (C₀ + 1) / D.n := by
      have h4 := log_step hn0
      have h5 := Real.log_le_log hn0 (by linarith : (D.n : ℝ) ≤ D.n + 1)
      have h6 := abs_le.1 hL
      rw [add_div, add_comm (1 : ℝ), abs_le]
      constructor <;> linarith [h6.1, h6.2, (by positivity : (0 : ℝ) ≤ 1 / D.n)]
    rw [mul_div_assoc]
    exact mul_le_mul hs h3 (abs_nonneg _) hs₀
  have l2 := abs_le.1 l1; have q3 := abs_le.1 q1; have q4 := abs_le.1 q2
  have th1 : ∀ x, Th D D' x = arcs (gb D) x D.n + arcs (gb D') x D.n - Real.arctan (x / (D.A + sg D)) - Real.arctan (x / (D.C + 1 - sg D)) := fun x => by
    unfold Th th arcs; rw [h.hn]
  rw [th1, th1]
  have e : (s₀ * (C₀ + 1) + (2 * Kb + 2 * Kb' + 4) * T) / D.n = s₀ * (C₀ + 1) / D.n + 2 * (Kb * T / D.n) + 2 * (Kb' * T / D.n) + 4 * (T / D.n) := by ring
  have e2 : t₂ * Real.log (1 + D.n) = t * Real.log (1 + D.n) + s * Real.log (1 + D.n) / 2 := by rw [ht₂]; ring
  rw [e, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2, l2.1, l2.2, q3.1, q3.2, q4.1, q4.2]

/-- A multiple with the right modulus and nearly the right phase. -/
lemma unit_core {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {v w : V} {R φ c E δ : ℝ} (hR : 0 < R) (h : ‖v - ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) • w‖ ≤ E) (hv : ‖v‖ = ‖w‖) (hp : |φ - c| ≤ δ) :
    ‖v - Complex.exp (Complex.I * (c : ℂ)) • w‖ ≤ 2 * E + δ * ‖w‖ := by
  have unit : ∀ x : ℝ, ‖Complex.exp (Complex.I * x)‖ = 1 := fun x => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have mod : |R - 1| * ‖w‖ ≤ E := by
    have h7 := (abs_norm_sub_norm_le v (((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) • w)).trans h
    rw [hv, norm_smul, norm_mul, unit, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at h7
    rwa [show ‖w‖ - R * ‖w‖ = -((R - 1) * ‖w‖) by ring, abs_neg, abs_mul, abs_of_nonneg (norm_nonneg w)] at h7
  have split : v - Complex.exp (Complex.I * (c : ℂ)) • w = (v - ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) • w) +
      (((R - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) • w + (Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (c : ℂ))) • w := by push_cast; module
  rw [split]
  refine (norm_add₃_le).trans ?_
  have g1 : ‖(((R - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) • w‖ ≤ E := by
    rw [norm_smul, norm_mul, unit, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact mod
  have g2 : ‖(Complex.exp (Complex.I * (φ : ℂ)) - Complex.exp (Complex.I * (c : ℂ))) • w‖ ≤ δ * ‖w‖ := by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right ((exp_I_sub _ _).trans hp) (norm_nonneg w)
  linarith

/-- The factors of the chain. -/
lemma unit_num {Ks u u₂ ρ₁ ρ₂ x θ θ₂ A₁ A₂ : ℝ} (hK : (Ks : ℂ) ≠ 0) (hu₂ : (u₂ : ℂ) ≠ 0) :
    Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) * (((Ks * u : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ))) * ((ρ₁ : ℂ) * Complex.exp (Complex.I * ((-A₁ : ℝ) : ℂ))) * (((Ks * u₂ : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ₂)))⁻¹ *
      ((ρ₂ : ℂ) * Complex.exp (Complex.I * (A₂ : ℂ))) = ((u / u₂ * ρ₁ * ρ₂ : ℝ) : ℂ) * Complex.exp (Complex.I * ((-x - θ + θ₂ + A₂ - A₁ : ℝ) : ℂ)) := by
  have h7 : (((Ks * u₂ : ℝ) : ℂ) * Complex.exp (-(Complex.I * θ₂)))⁻¹ = ((Ks : ℂ) * u₂)⁻¹ * Complex.exp (Complex.I * θ₂) := by
    rw [mul_inv, ← Complex.exp_neg, neg_neg]; push_cast; rfl
  have h8 : Complex.exp (Complex.I * ((-x - θ + θ₂ + A₂ - A₁ : ℝ) : ℂ)) = Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) * Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * θ₂) *
      Complex.exp (Complex.I * (A₂ : ℂ)) * Complex.exp (Complex.I * ((-A₁ : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [h7, h8]; push_cast; field_simp

lemma unit_tail {Kq F C₅ t n l E W : ℝ} (hK : 0 ≤ Kq) (hF : 0 ≤ F) (hE : 0 ≤ E) (hn : 2 ≤ n) (hl : l = Real.log n) (hW : W ≤ √C₅ * √l) :
    2 * E + (4 * Kq * |t| + F / n) * W ≤ (2 * E + (4 * Kq + F) * √C₅) * (1 + |t| * √l) := by
  have ln : √l / n ≤ 1 := by
    rw [div_le_one (by linarith)]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    nlinarith
  have g1 : (4 * Kq * |t| + F / n) * W ≤ √C₅ * (4 * Kq * (|t| * √l) + F * (√l / n)) :=
    (mul_le_mul_of_nonneg_left hW (by positivity)).trans (le_of_eq (by ring))
  have g2 : 0 ≤ |t| * √l := by positivity
  have g3 : 4 * Kq * (|t| * √l) + F * (√l / n) ≤ (4 * Kq + F) * (1 + |t| * √l) := by
    nlinarith [mul_le_mul_of_nonneg_left ln hF, mul_nonneg hF g2]
  have g4 := mul_le_mul_of_nonneg_left g3 (Real.sqrt_nonneg C₅)
  nlinarith [mul_nonneg hE g2]

set_option maxHeartbeats 400000 in
/-- **The unitary test on an exact wave.** -/
theorem wave_W (al be Δ Y C₀ s₀ : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) (hY : 0 ≤ Y) (hs₀ : 0 ≤ s₀) (hC₀ : 0 ≤ C₀) : ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧
    ∀ (a : Fin 5 → ℕ) (y : ℕ) (I K K' L' : Fin 5) (D D' : Dat) (P P' : ℕ → ℕ → ℝ) (e : ℕ → SpinIndex a → ℂ), Pair a y I K K' L' D D' P P' e → Par al be Δ D → n₀ ≤ D.n →
      ∀ L, |L - Real.log D.n| ≤ C₀ / D.n → ∀ t, |t| ≤ Y → ∀ s, |s| ≤ s₀ →
        ‖opc a I K (fun l => Complex.exp (Complex.I * s * Real.log (1 + l))) (opc a K' L' (fun l => Complex.exp (Complex.I * s * ((Real.log (1 + l) - L : ℝ) : ℂ))) (SectorRow.vec D e (ew D t))) -
          (Complex.Gamma (((al - be + 1) / 2 : ℝ) + Complex.I * (s / 2 : ℝ)) / Complex.Gamma (((al - be + 1) / 2 : ℝ) - Complex.I * (s / 2 : ℝ))) • SectorRow.vec D e (ew D t)‖ ≤
            C * (1 + |t| * √(Real.log D.n)) := by
  have hbe' := abs_le.1 hbe
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  set q : ℝ := (al - be + 1) / 2 with hq
  set T : ℝ := Y + s₀ with hT
  have hT0 : 0 ≤ T := by positivity
  obtain ⟨cq, hcq, hG⟩ := exists_phase (q := q) (by rw [hq]; linarith)
  obtain ⟨cb, hcb, -⟩ := exists_phase (q := al + 1 + (al + be + 1) / 2) (by linarith)
  obtain ⟨cb', hcb', -⟩ := exists_phase (q := (al - be + Δ) / 2 + 1 + ((al - be + Δ) / 2 + (be - al + Δ) / 2 + 1) / 2) (by linarith)
  obtain ⟨Kq, hKq, hq1⟩ := hcq T hT0
  obtain ⟨Kb, hKb, hb1⟩ := hcb T hT0
  obtain ⟨Kb', hKb', hb1'⟩ := hcb' T hT0
  obtain ⟨C₁, hC₁, h1⟩ := shift al be Δ T hbe hT0 Kq Kb hKq hKb
  obtain ⟨C₂, hC₂, h2⟩ := shift ((al - be + Δ) / 2) ((be - al + Δ) / 2) (al + be) T (by rw [abs_le]; constructor <;> linarith) hT0 Kq Kb' hKq hKb'
  obtain ⟨C₃, n₁, hC₃, h3⟩ := chi_two al be Δ T hbe hΔ
  obtain ⟨_, C₅, n₂, _, hC₅, h5⟩ := norm_bounds al be Δ Y hbe
  set E : ℝ := C₃ * √(C₂ * 3) + C₃ * C₃ * C₂ * √(C₁ * 3) with hE
  have hE0 : 0 ≤ E := by positivity
  set F : ℝ := s₀ * (C₀ + 1) + (2 * Kb + 2 * Kb' + 4) * T with hF
  have hF0 : 0 ≤ F := by positivity
  refine ⟨2 * E + (4 * Kq + F) * √C₅, max 2 (max n₁ n₂), by positivity, fun a y I K K' L' D D' P P' e h hD hn L hL t ht s hs => ?_⟩
  have hn2 : (2 : ℝ) ≤ D.n := by exact_mod_cast (le_max_left _ _).trans hn
  have hn1' := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn2' := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  set t₂ := t + s / 2 with ht₂
  have a1 : |t| ≤ T := by linarith
  have a2 : |t₂| ≤ T := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_two]; linarith [abs_nonneg s]
  have hD' := hD.dual h.two
  have ga1 : ga D = q := by rw [ga_eq, hD.al, hD.be]
  have ga2 : ga D' = q := by rw [ga_eq, hD'.al, hD'.be, hq]; ring
  have gb1 : gb D = al + 1 + (al + be + 1) / 2 := by unfold gb Box.sg; rw [hD.al, hD.be]
  have gb2 : gb D' = (al - be + Δ) / 2 + 1 + ((al - be + Δ) / 2 + (be - al + Δ) / 2 + 1) / 2 := by unfold gb Box.sg; rw [hD'.al, hD'.be]
  have p1 : IsPhase (ga D) T Kq cq := by rw [ga1]; exact hq1
  have p2 : IsPhase (gb D) T Kb cb := by rw [gb1]; exact hb1
  have p3 : IsPhase (ga D') T Kq cq := by rw [ga2]; exact hq1
  have p4 : IsPhase (gb D') T Kb' cb' := by rw [gb2]; exact hb1'
  obtain ⟨ρ₂, hρ₂, -, r2⟩ := h1 D hD cq cb p1 p2 t t₂ a1 a2
  obtain ⟨ρ₁, hρ₁, hρ₁C, r1⟩ := h2 D' hD' cq cb' p3 p4 t₂ t a2 a1
  rw [h.two.hn] at r1
  obtain ⟨Ks, hKs⟩ := transform_signed h.two
  obtain ⟨u, hu, hX⟩ := hKs t
  obtain ⟨u₂, hu₂, hX₂⟩ := hKs t₂
  set X : ℂ := ((Ks * u : ℝ) : ℂ) * Complex.exp (-(Complex.I * Th D D' t)) with hXd
  set X₂ : ℂ := ((Ks * u₂ : ℝ) : ℂ) * Complex.exp (-(Complex.I * Th D D' t₂)) with hXd₂
  obtain ⟨x1, -⟩ := h3 D D' P P' hD h.two hn1' t a1 X hX
  obtain ⟨-, x2⟩ := h3 D D' P P' hD h.two hn1' t₂ a2 X₂ hX₂
  have hX20 : X₂ ≠ 0 := fun h0 => by rw [h0, norm_zero, mul_zero] at x2; linarith
  have x3 : ‖X₂⁻¹‖ ≤ C₃ := by
    rw [norm_inv]; exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hX20)).2 x2
  set A₁ : ℝ := (cq t₂ + cb' t₂) - (cq t + cb' t) with hA₁
  set A₂ : ℝ := (cq t + cb t) - (cq t₂ + cb t₂) with hA₂
  set w := SectorRow.vec D e (ew D t) with hw
  set opA := opc a I K (fun l => Complex.exp (Complex.I * s * Real.log (1 + l))) with hopA
  set back : (ℕ → ℂ) → EuclideanSpace ℂ (SpinIndex a) := fun v => SectorRow.vec D e fun i => ∑ κ ∈ range D.n, (om D P i κ : ℂ) * v κ with hback
  have back_congr : ∀ {v v' : ℕ → ℂ}, (∀ κ < D.n, v κ = v' κ) → back v = back v' := fun {v v'} hv => by
    rw [hback]; exact vec_congr fun i _ => sum_congr rfl fun κ hκ => by rw [hv κ (mem_range.1 hκ)]
  have back_add : ∀ v v' : ℕ → ℂ, back (fun κ => v κ + v' κ) = back v + back v' := fun v v' => by
    rw [hback]; dsimp only; rw [← vec_add]; exact vec_congr fun i _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun κ _ => mul_add _ _ _
  have back_smul : ∀ (c : ℂ) (v : ℕ → ℂ), back (fun κ => c * v κ) = c • back v := fun c v => by
    rw [hback]; dsimp only; rw [← vec_smul]; exact vec_congr fun i _ => by rw [mul_sum]; exact sum_congr rfl fun κ _ => by ring
  have opA_add : ∀ v v', opA (v + v') = opA v + opA v' := fun v v' => map_add _ _ _
  have opA_smul : ∀ (c : ℂ) v, opA (c • v) = c • opA v := fun c v => map_smul _ _ _
  have unit : ∀ x : ℝ, ‖Complex.exp (Complex.I * x)‖ = 1 := fun x => by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  -- the first error
  set err₁ : ℕ → ℂ := fun κ => Complex.exp (Complex.I * s * Real.log (1 + D.kay κ)) * star (ew D' t κ) - ((ρ₁ : ℂ) * Complex.exp (Complex.I * ((-A₁ : ℝ) : ℂ))) * star (ew D' t₂ κ) with herr₁
  have n1 : ‖back err₁‖ ≤ √(C₂ * 3) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [hback]; dsimp only
    rw [norm_back h]
    refine le_trans (sum_le_sum fun κ hκ => ?_) ((mul_sum _ _ C₂).symm.le.trans (mul_le_mul_of_nonneg_left (sum_cube D.n) hC₂))
    have h6 := r1 κ (mem_range.1 hκ)
    rw [← norm_star, h.two.ell_eq] at h6
    rw [mul_one_div]
    refine le_of_eq_of_le ?_ h6
    congr 2
    rw [herr₁]; dsimp only
    simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I]
    congr 2
    · congr 1; rw [ht₂]; push_cast; ring
    · congr 2; push_cast; ring
  -- the second error
  set err₂ : ℕ → ℂ := fun i => Complex.exp (Complex.I * s * Real.log (1 + D.ell i)) * ew D t₂ i - ((ρ₂ : ℂ) * Complex.exp (Complex.I * (A₂ : ℂ))) * ew D t i with herr₂
  have n2 : ‖SectorRow.vec D e err₂‖ ≤ √(C₁ * 3) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_vec h.frame]
    refine le_trans (sum_le_sum fun κ hκ => ?_) ((mul_sum _ _ C₁).symm.le.trans (mul_le_mul_of_nonneg_left (sum_cube D.n) hC₁))
    have h6 := r2 κ (mem_range.1 hκ)
    rw [mul_one_div]
    refine le_of_eq_of_le ?_ h6
    congr 2
    rw [herr₂]; dsimp only
    congr 2
    congr 1; rw [ht₂]; push_cast; ring
  -- the chain
  have s1 : opc a K' L' (fun l => Complex.exp (Complex.I * s * ((Real.log (1 + l) - L : ℝ) : ℂ))) w = (Complex.exp (Complex.I * ((-(s * L) : ℝ) : ℂ)) * X) •
      (back err₁ + ((ρ₁ : ℂ) * Complex.exp (Complex.I * ((-A₁ : ℝ) : ℂ))) • back fun κ => star (ew D' t₂ κ)) := by
    rw [hw, opB_vec h.frame h.pres h.two.sys (fun κ _ => h.kay_nonneg κ), ← back_smul, ← back_add, ← back_smul]
    refine back_congr fun κ hκ => ?_
    have h7 : tv D P (ew D t) κ = X * star (ew D' t κ) := hX κ hκ
    rw [h7, herr₁]; dsimp only
    rw [show Complex.I * s * ((Real.log (1 + D.kay κ) - L : ℝ) : ℂ) = Complex.I * ((-(s * L) : ℝ) : ℂ) + Complex.I * s * Real.log (1 + D.kay κ) by push_cast; ring, Complex.exp_add]
    ring
  have s2 : (back fun κ => star (ew D' t₂ κ)) = X₂⁻¹ • SectorRow.vec D e (ew D t₂) := by
    rw [← back_tv h (ew D t₂)]
    change _ = X₂⁻¹ • back _
    rw [← back_smul]
    refine back_congr fun κ hκ => ?_
    have h7 : tv D P (ew D t₂) κ = X₂ * star (ew D' t₂ κ) := hX₂ κ hκ
    rw [h7, inv_mul_cancel_left₀ hX20]
  have s3 : opA (SectorRow.vec D e (ew D t₂)) = SectorRow.vec D e err₂ + ((ρ₂ : ℂ) * Complex.exp (Complex.I * (A₂ : ℂ))) • w := by
    rw [hopA, opA_vec h.frame, hw, ← vec_smul, ← vec_add]
    exact vec_congr fun i _ => by rw [herr₂]; ring
  set R : ℝ := u / u₂ * ρ₁ * ρ₂ with hR
  have hR0 : 0 < R := by positivity
  set φ : ℝ := -(s * L) - Th D D' t + Th D D' t₂ + A₂ - A₁ with hφ
  have hKs0 : (Ks : ℂ) ≠ 0 := fun h0 => hX20 (by rw [hXd₂]; push_cast; rw [h0]; ring)
  have num : Complex.exp (Complex.I * ((-(s * L) : ℝ) : ℂ)) * X * ((ρ₁ : ℂ) * Complex.exp (Complex.I * ((-A₁ : ℝ) : ℂ))) * X₂⁻¹ * ((ρ₂ : ℂ) * Complex.exp (Complex.I * (A₂ : ℂ))) = (R : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) :=
    unit_num hKs0 (by exact_mod_cast hu₂.ne')
  set v := opA (opc a K' L' (fun l => Complex.exp (Complex.I * s * ((Real.log (1 + l) - L : ℝ) : ℂ))) w) with hv
  have dif : ‖v - ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) • w‖ ≤ E := by
    have h7 : v - ((R : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) • w = (Complex.exp (Complex.I * ((-(s * L) : ℝ) : ℂ)) * X) • opA (back err₁) +
        (Complex.exp (Complex.I * ((-(s * L) : ℝ) : ℂ)) * X * ((ρ₁ : ℂ) * Complex.exp (Complex.I * ((-A₁ : ℝ) : ℂ))) * X₂⁻¹) • SectorRow.vec D e err₂ := by
      rw [hv, s1, s2, opA_smul, opA_add, opA_smul, opA_smul, s3, ← num]
      module
    have h8 : ‖opA (back err₁)‖ = ‖back err₁‖ := opc_unit (fun l => by
      rw [show Complex.I * s * (Real.log (1 + l) : ℂ) = Complex.I * ((s * Real.log (1 + l) : ℝ) : ℂ) by push_cast; ring]; exact unit _) _
    rw [h7]
    refine (norm_add_le _ _).trans ?_
    have hρn : ‖(ρ₁ : ℂ)‖ ≤ C₂ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ₁]; exact hρ₁C
    have k1 : ‖Complex.exp (Complex.I * ((-(s * L) : ℝ) : ℂ)) * X‖ = ‖X‖ := by rw [norm_mul (Complex.exp _) X, unit, one_mul]
    have k2 : ‖(ρ₁ : ℂ) * Complex.exp (Complex.I * ((-A₁ : ℝ) : ℂ))‖ = ‖(ρ₁ : ℂ)‖ := by rw [norm_mul (ρ₁ : ℂ), unit, mul_one]
    rw [norm_smul, norm_smul, h8, norm_mul _ X₂⁻¹, norm_mul _ ((ρ₁ : ℂ) * _), k1, k2, hE]
    refine add_le_add (mul_le_mul x1 n1 (norm_nonneg _) hC₃.le) ?_
    refine (mul_le_mul (mul_le_mul (mul_le_mul x1 hρn (norm_nonneg _) hC₃.le) x3 (norm_nonneg _) (by positivity)) n2 (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hvn : ‖v‖ = ‖w‖ := by
    rw [hv, hopA, opc_unit (fun l => by rw [show Complex.I * s * (Real.log (1 + l) : ℂ) = Complex.I * ((s * Real.log (1 + l) : ℝ) : ℂ) by push_cast; ring]; exact unit _),
      opc_unit (fun l => by rw [show Complex.I * s * ((Real.log (1 + l) - L : ℝ) : ℂ) = Complex.I * ((s * (Real.log (1 + l) - L) : ℝ) : ℂ) by push_cast; ring]; exact unit _)]
  have pha := phase_number hY hs₀ hKb hKb' h.two p1 p2 p4 hL ht hs
  have hnum : Complex.Gamma ((q : ℝ) + Complex.I * (s / 2 : ℝ)) / Complex.Gamma ((q : ℝ) - Complex.I * (s / 2 : ℝ)) = Complex.exp (Complex.I * ((-(2 * cq (s / 2)) : ℝ) : ℂ)) := by
    rw [hG (s / 2)]; congr 1; push_cast; ring
  have wn : ‖w‖ ≤ √C₅ * √(Real.log D.n) := by
    rw [← Real.sqrt_mul hC₅.le]
    exact Real.le_sqrt_of_sq_le (by rw [hw, norm_wave h]; exact (h5 D hD hn2' t ht).2)
  rw [hnum]
  exact (unit_core hR0 dif hvn pha).trans (unit_tail hKq hF0 hE0 hn2 rfl wn)

end PairingMeasurements.State

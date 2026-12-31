/-
"The Sharp Five-Valent Gap at Common Spin One Half", Proposition A.1, the levels below `50000`:
what the runs of `CrossCode.lean` say about the gap.
-/
import SharpHalfGap.CrossSound
import SharpHalfGap.Phase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace SharpHalfGap

open Finset VolumeGap

/-- `n/((n + 1) log n)` decreases. -/
lemma ratio_anti {a M : ℕ} (ha : 2 ≤ a) (h : a ≤ M) :
    (M : ℝ) / (2 * (M + 1) * Real.log M) ≤ a / (2 * (a + 1) * Real.log a) := by
  have h1 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) ≤ M := by exact_mod_cast h
  have p1 : (0 : ℝ) < a := by linarith
  have p2 : (0 : ℝ) < M := by linarith
  have ha0 : 0 < Real.log a := Real.log_pos (by linarith)
  have hM0 : 0 < Real.log M := Real.log_pos (by linarith)
  have hd : 1 - (a : ℝ) / M ≤ Real.log M - Real.log a := by
    have := Real.one_sub_inv_le_log_of_pos (x := (M : ℝ) / a) (by positivity)
    rwa [Real.log_div (by positivity) (by positivity), inv_div] at this
  have hl : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : ((M : ℝ) - a) / M * (a * (M + 1)) ≤ (Real.log M - Real.log a) * (a * (M + 1)) :=
    mul_le_mul_of_nonneg_right (by rw [sub_div, div_self (by positivity)]; exact hd) (by positivity)
  have e2 : ((M : ℝ) - a) * a ≤ ((M : ℝ) - a) / M * (a * (M + 1)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ a)]
  have e3 : ((M : ℝ) - a) * Real.log a ≤ ((M : ℝ) - a) * a :=
    mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 h2)
  nlinarith

/-- One term of the logarithmic series. -/
lemma log_step {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) : 2 * (y - x) / (x + y) ≤ Real.log y - Real.log x := by
  have h := Real.sum_range_le_log_div (x := (y - x) / (x + y)) (div_nonneg (by linarith) (by linarith))
    (by rw [div_lt_one (by linarith)]; linarith) 1
  have e : (1 + (y - x) / (x + y)) / (1 - (y - x) / (x + y)) = y / x := by
    have : 0 < x + y := by linarith
    rw [one_add_div this.ne', one_sub_div this.ne', div_div_div_cancel_right₀ this.ne',
      show x + y + (y - x) = 2 * y by ring, show x + y - (y - x) = 2 * x by ring,
      mul_div_mul_left _ _ two_ne_zero]
  rw [e, Real.log_div (by linarith) hx.ne'] at h
  simp only [sum_range_one, mul_zero, zero_add, pow_one, Nat.cast_zero, div_one] at h
  rw [mul_div_assoc]; linarith

/-- The levels above `π`. -/
def IsUp (M : ℕ) : Prop := Real.pi < qmin (phaseMatrix 1 M) * Real.log M / M
/-- The levels below `π`. -/
def IsDn (M : ℕ) : Prop := qmin (phaseMatrix 1 M) * Real.log M / M < Real.pi

lemma isUp_of {M : ℕ} (hM : 2 ≤ M) {w : ℝ} (hw : Real.pi * (M / (2 * (M + 1) * Real.log M)) ≤ w)
    (h : ∀ v, 0 < v → v ≤ w → 0 < sZ (phRho 1 M) (phMu 1 M) v M) : IsUp M := by
  obtain ⟨E, -, h2, -, -, -, h6⟩ := exists_levels (d := 1) (M := M) (Or.inl rfl) (by omega)
    gridMatrix_isHermitian
  have h1 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hl : 0 < Real.log M := Real.log_pos (by linarith)
  obtain ⟨g0, gz⟩ := (h2 _).1 (mem_coe.1 h6.1)
  have p2 : (0 : ℝ) < M := by linarith
  rw [IsUp]
  by_contra hle
  rw [not_lt] at hle
  refine (h _ g0 (le_trans ?_ hw)).ne' gz
  change qmin (phaseMatrix 1 M) / _ ≤ _
  rw [div_le_iff₀ (by positivity)] at hle ⊢
  push_cast
  rw [show Real.pi * (M / (2 * (M + 1) * Real.log M)) * (2 * 1 * (M + 1)) =
    Real.pi * M / Real.log M by field_simp, le_div_iff₀ hl]
  exact hle

lemma isDn_of {M : ℕ} (hM : 2 ≤ M) {w : ℝ} (h0 : 0 < w)
    (hw : w < Real.pi * (M / (2 * (M + 1) * Real.log M)))
    (h : ∃ n, n ≤ M ∧ sZ (phRho 1 M) (phMu 1 M) w n ≤ 0) : IsDn M := by
  obtain ⟨E, -, h2, -, -, -, h6⟩ := exists_levels (d := 1) (M := M) (Or.inl rfl) (by omega)
    gridMatrix_isHermitian
  have h1 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hl : 0 < Real.log M := Real.log_pos (by linarith)
  obtain ⟨g0, gz⟩ := (h2 _).1 (mem_coe.1 h6.1)
  have hg := (le_of_sZ_nonpos (fun i hi => phRho_pos hi) (fun i _ => phMu_pos _ _ _) g0.le
    (fun v hv hz => h6.2 (mem_coe.2 ((h2 v).2 ⟨hv, hz⟩))) h0 h).trans_lt hw
  change qmin (phaseMatrix 1 M) / _ < _ at hg
  have p2 : (0 : ℝ) < M := by linarith
  rw [IsDn]
  rw [div_lt_iff₀ (by positivity)] at hg ⊢
  push_cast at hg
  rw [show Real.pi * (M / (2 * (M + 1) * Real.log M)) * (2 * 1 * (M + 1)) =
    Real.pi * M / Real.log M by field_simp, lt_div_iff₀ hl] at hg
  exact hg

lemma upW_eq (p a q l z : ℕ) : Nat.succ (Nat.div (Nat.mul (Nat.mul p a) q)
    (Nat.mul (Nat.mul 2 (Nat.mul (a + 1) l)) z)) = p * a * q / (2 * ((a + 1) * l) * z) + 1 := rfl

lemma dnW_eq (p a q l z : ℕ) : Nat.div (Nat.mul (Nat.mul p a) q)
    (Nat.mul (Nat.mul 2 (Nat.mul (a + 1) l)) z) = p * a * q / (2 * ((a + 1) * l) * z) := rfl

lemma tailR_eq (W d a : ℕ) : Nat.succ (Nat.div (Nat.mul (Nat.mul W d) (a + 1)) a) =
    W * d * (a + 1) / a + 1 := rfl

lemma tailM_eq (W d a : ℕ) : Nat.succ (Nat.div (Nat.mul (Nat.mul W d) (Nat.add a (d + 1)))
    (Nat.mul (a + 1) (Nat.add a (Nat.add a (d + 2))))) =
      W * d * (a + (d + 1)) / ((a + 1) * (a + (a + (d + 2)))) + 1 := rfl

lemma stepL_eq (s a a1 d : ℕ) : Nat.div (Nat.mul (Nat.mul 2 s) (d + 1)) (Nat.add a a1) =
    2 * s * (d + 1) / (a + a1) := rfl

lemma tail_coef {a b M j : ℕ} (ha : 1 ≤ a) (hMb : M ≤ b) (hj : a + j < M) :
    phRho 1 M (a + j) ≤ ((a : ℝ) + 1) / a ∧
      phMu 1 M (a + j) ≤ ((b : ℝ) + 1) / ((a + 1) * (a + b + 2)) := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (M : ℝ) ≤ b := by exact_mod_cast hMb
  have h3 : (a : ℝ) + j + 1 ≤ M := by exact_mod_cast hj
  have h4 : (0 : ℝ) ≤ j := j.cast_nonneg
  constructor
  · rw [phRho_split hj, add_div, div_self (by positivity), add_comm]; push_cast
    refine add_le_add ?_ (one_div_le_one_div_of_le (by positivity) (by linarith))
    rw [div_le_one (by linarith)]; linarith
  · rw [phMu, ite_eq_left rfl]; push_cast
    refine (div_le_div_of_nonneg_left (c := ((a : ℝ) + 1) * (M + 2 + a)) (by positivity) (by positivity)
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((M : ℝ) + 1) * (a + b + 2) ≤ (b + 1) * (M + 2 + a) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h2) (by positivity : (0 : ℝ) ≤ a + 1)]
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ a + 1)
    linarith

theorem upBlock_sound {a d c l : ℕ} (ha : 2 ≤ a) (hl0 : 0 < l) (hl : (l : ℝ) ≤ cS * Real.log a)
    (h : upBlock a d c l = true) {M : ℕ} (haM : a ≤ M) (hMb : M ≤ a + d) : IsUp M := by
  have h1 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hS := cS_pos
  rw [upBlock] at h
  simp only [cF_eq, upW_eq, tailR_eq, tailM_eq] at h
  have hW : Real.pi * (a / (2 * (a + 1) * Real.log a)) * cS ≤ (31415926535897932385 * a * cQ /
      (2 * ((a + 1) * l) * 10000000000000000000) + 1 : ℕ) := by
    have hf := le_fl (x := 31415926535897932385 * a * cQ) (y := 2 * ((a + 1) * l) * 10000000000000000000)
      (by positivity)
    rw [Nat.cast_add_one]
    refine le_trans ?_ hf
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; rw [cQ_eq]
    have hp : Real.pi ≤ 31415926535897932385 / 10000000000000000000 := by
      have := Real.pi_lt_d20; norm_num at this ⊢; linarith
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl0
    calc Real.pi * (a / (2 * (a + 1) * Real.log a)) * cS
        ≤ 31415926535897932385 / 10000000000000000000 * (a / (2 * (a + 1) * Real.log a)) * cS := by
          gcongr
      _ = 31415926535897932385 / 10000000000000000000 * a * (cS * cS) /
          (2 * (a + 1) * (cS * Real.log a)) := by field_simp
      _ ≤ 31415926535897932385 / 10000000000000000000 * a * (cS * cS) / (2 * (a + 1) * l) := by gcongr
      _ = _ := by field_simp
  generalize 31415926535897932385 * a * cQ /
      (2 * ((a + 1) * l) * 10000000000000000000) + 1 = W at h hW
  split at h
  · cases h
  rename_i T hT
  have hx := blt_iff.1 h
  refine isUp_of (ha.trans haM) (w := W / cS) ?_ fun v hv hvw => ?_
  · rw [le_div_iff₀ hS]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ratio_anti ha haM)
      Real.pi_pos.le) hS.le) hW
  rw [le_div_iff₀ hS] at hvw
  obtain ⟨y0, z0, q0⟩ := upLoop_sound haM hMb hv hvw (a + 1) 0 0 (Nat.zero_le _) (by simp) (by simp)
    (by simp) T (by rw [Nat.add_sub_cancel_left]; exact hT)
  rcases Nat.eq_or_lt_of_le haM with rfl | haM'
  · exact z0
  have hdM : ((M - a : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : M - a ≤ d)
  have R1 : (W : ℝ) * (d * ((a + 1) / a)) ≤
      (W * d * (a + 1) / a + 1 : ℕ) := by
    refine le_trans (le_of_eq ?_) ((le_fl (x := W * d * (a + 1)) (y := a) (by omega)).trans
      (le_of_eq (Nat.cast_succ _).symm))
    push_cast; ring
  have M1 : (W : ℝ) * (d * ((((a + d : ℕ) : ℝ) + 1) / ((a + 1) * (a + ((a + d : ℕ) : ℝ) + 2)))) ≤
      (W * d * (a + (d + 1)) / ((a + 1) * (a + (a + (d + 2)))) + 1 : ℕ) := by
    refine le_trans (le_of_eq ?_) ((le_fl (x := W * d * (a + (d + 1)))
      (y := (a + 1) * (a + (a + (d + 2)))) (by positivity)).trans (le_of_eq (Nat.cast_succ _).symm))
    push_cast; ring
  generalize W * d * (a + 1) / a + 1 = rr at hx R1
  generalize W * d * (a + (d + 1)) / ((a + 1) * (a + (a + (d + 2)))) + 1 = mm at hx M1
  rw [Nat.add_eq, Nat.mul_eq] at hx
  have key := up_sites (ρ := phRho 1 M) (μ := phMu 1 M) (v := v) (i := a) (L := M - a)
    (t := (T + 1 : ℕ) / cS) (R := rr / cS) (m := mm / cS)
    (fun j hj => (mul_pos hv (phRho_pos (by omega))).le) (fun j _ => (mul_pos hv (phMu_pos _ _ _)).le)
    (by
      have h0 := sum_le_sum fun j (hj : j ∈ range (M - a)) =>
        (tail_coef (a := a) (b := a + d) (j := j) (by omega) hMb (by have := mem_range.1 hj; omega)).1
      rw [sum_const, card_range, nsmul_eq_mul] at h0
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_right hdM (by positivity)))
        hv.le).trans ((scale_le (by positivity) hvw).trans (div_le_div_of_nonneg_right R1 hS.le)))
    (by
      have h0 := sum_le_sum fun j (hj : j ∈ range (M - a)) =>
        (tail_coef (a := a) (b := a + d) (j := j) (by omega) hMb (by have := mem_range.1 hj; omega)).2
      rw [sum_const, card_range, nsmul_eq_mul] at h0
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (h0.trans (mul_le_mul_of_nonneg_right hdM (by positivity)))
        hv.le).trans ((scale_le (by positivity) hvw).trans (div_le_div_of_nonneg_right M1 hS.le)))
    (by
      have : ((T + 1 : ℕ) + rr : ℝ) * mm < cS * cS := by rw [← cQ_eq]; exact_mod_cast hx
      rw [← add_div, div_mul_div_comm, div_lt_one (by positivity), mul_comm]; exact this)
    (by positivity) y0 z0 q0
  have := key.1
  rwa [Nat.add_sub_cancel' haM] at this

theorem dnBlock_sound {b d c u : ℕ} (ha : 2 ≤ b - d) (hu : cS * Real.log b ≤ u)
    (h : dnBlock b d c u = true) {M : ℕ} (haM : b - d ≤ M) (hMb : M ≤ b) : IsDn M := by
  have h1 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have hlog : 0 < Real.log b := Real.log_pos (by linarith)
  have hS := cS_pos
  rw [dnBlock] at h
  simp only [cF_eq, dnW_eq, Nat.sub_eq] at h
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 31415926535897932384 / 10000000000000000000 *
    (b / (2 * (b + 1) * Real.log b)) := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hW : ((31415926535897932384 * b * cQ /
      (2 * ((b + 1) * u) * 10000000000000000000) : ℕ) : ℝ) ≤ w * cS := by
    refine (fl_le (31415926535897932384 * b * cQ) (2 * ((b + 1) * u) * 10000000000000000000)).trans ?_
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; rw [cQ_eq, hw]
    have hu' : 0 < cS * Real.log b := by positivity
    calc _ = (31415926535897932384 : ℝ) / 10000000000000000000 * b * (cS * cS) / (2 * (b + 1) * u) := by
          have : (0 : ℝ) < u := hu'.trans_le hu
          field_simp
      _ ≤ 31415926535897932384 / 10000000000000000000 * b * (cS * cS) /
          (2 * (b + 1) * (cS * Real.log b)) := by gcongr
      _ = _ := by field_simp
  refine isDn_of (ha.trans haM) hw0 ?_ ?_
  · rw [hw]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ (by positivity))
      (mul_le_mul_of_nonneg_left (ratio_anti (ha.trans haM) hMb) Real.pi_pos.le)
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  · by_contra hc
    push Not at hc
    have := dnLoop_sound haM hMb hw0 (c := c) hW (fun j hj => hc j (hj.trans haM)) (b - d + 1) 0 0
      (Nat.zero_le _) (by simp)
    rw [this] at h; cases h

lemma chain_up (s : ℕ) {a d l : ℕ} (ha : 1 ≤ a) (hl : (l : ℝ) ≤ s * Real.log a) :
    ((l + 2 * s * (d + 1) / (a + (a + (d + 1))) : ℕ) : ℝ) ≤ s * Real.log ((a + (d + 1) : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hf := fl_le (2 * s * (d + 1)) (a + (a + (d + 1)))
  have hs := mul_le_mul_of_nonneg_left (log_step (x := (a : ℝ)) (y := ((a + (d + 1) : ℕ) : ℝ))
    (by linarith) (by exact_mod_cast Nat.le_add_right _ _)) (s.cast_nonneg (α := ℝ))
  have e : ((2 * s * (d + 1) : ℕ) : ℝ) / ((a + (a + (d + 1)) : ℕ) : ℝ) =
      s * (2 * (((a + (d + 1) : ℕ) : ℝ) - a) / (a + ((a + (d + 1) : ℕ) : ℝ))) := by push_cast; ring
  rw [e] at hf
  rw [Nat.cast_add l]
  linarith

lemma chain_dn (s : ℕ) {b d u : ℕ} (hb : d + 1 < b) (hu : s * Real.log b ≤ u) :
    s * Real.log ((b - (d + 1) : ℕ) : ℝ) ≤
      ((u - 2 * s * (d + 1) / (b + (b - (d + 1))) : ℕ) : ℝ) := by
  have h1 : (0 : ℝ) < ((b - (d + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - (d + 1))
  have hf := fl_le (2 * s * (d + 1)) (b + (b - (d + 1)))
  have hs := mul_le_mul_of_nonneg_left (log_step (x := ((b - (d + 1) : ℕ) : ℝ)) (y := b) h1
    (by exact_mod_cast Nat.sub_le _ _)) (s.cast_nonneg (α := ℝ))
  refine le_trans ?_ (sub_le_cast u (2 * s * (d + 1) / (b + (b - (d + 1)))))
  have e : ((2 * s * (d + 1) : ℕ) : ℝ) / ((b + (b - (d + 1)) : ℕ) : ℝ) =
      s * (2 * ((b : ℝ) - ((b - (d + 1) : ℕ) : ℝ)) / (((b - (d + 1) : ℕ) : ℝ) + b)) := by
    rw [Nat.cast_add b, Nat.cast_sub (by omega : d + 1 ≤ b)]; push_cast; ring
  rw [e] at hf
  linarith

/-- `upRun` with the scale and the test for a block as variables: the equations of `upRun` itself make Lean
compute with the number `2^50`. -/
def upGen (B : Nat → Nat → Nat → Nat → Bool) (s a' l' : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], a, l => and (Nat.beq a a') (Nat.ble l' l)
  | (d, c) :: t, a, l =>
    match B a d c l with
    | false => false
    | true =>
      cF (Nat.add a (d + 1)) fun a1 =>
      cF (Nat.add l (Nat.div (Nat.mul (Nat.mul 2 s) (d + 1)) (Nat.add a a1))) fun l1 => upGen B s a' l' t a1 l1

/-- `dnRun` in the same way. -/
def dnGen (B : Nat → Nat → Nat → Nat → Bool) (s b' u' : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], b, u => and (Nat.beq b b') (Nat.ble u u')
  | (d, c) :: t, b, u =>
    match B b d c u with
    | false => false
    | true =>
      cF (Nat.sub b (d + 1)) fun b1 =>
      cF (Nat.sub u (Nat.div (Nat.mul (Nat.mul 2 s) (d + 1)) (Nat.add b b1))) fun u1 => dnGen B s b' u' t b1 u1

theorem upRun_eq : upRun = upGen upBlock cS := by delta upRun upGen; rfl
theorem dnRun_eq : dnRun = dnGen dnBlock cS := by delta dnRun dnGen; rfl

theorem upGen_sound {B : ℕ → ℕ → ℕ → ℕ → Bool} {s : ℕ}
    (hB : ∀ a d c l : ℕ, 2 ≤ a → 0 < l → (l : ℝ) ≤ s * Real.log a → B a d c l = true →
      ∀ M, a ≤ M → M ≤ a + d → IsUp M) {a' l' : ℕ} :
    ∀ (t : List (ℕ × ℕ)) (a l : ℕ), 2 ≤ a → 0 < l →
    (l : ℝ) ≤ s * Real.log a → upGen B s a' l' t a l = true →
    (∀ M, a ≤ M → M < a' → IsUp M) ∧ (l' : ℝ) ≤ s * Real.log a' := by
  intro t
  induction t with
  | nil =>
    intro a l _ _ hl h
    rw [upGen, Bool.and_eq_true] at h
    obtain rfl := Nat.eq_of_beq_eq_true h.1
    exact ⟨fun M h1 h2 => by omega, le_trans (by exact_mod_cast Nat.le_of_ble_eq_true h.2) hl⟩
  | cons x t ih =>
    obtain ⟨d, c⟩ := x
    intro a l ha hl0 hl h
    rw [upGen] at h
    split at h
    · cases h
    rename_i hb
    rw [cF_eq, cF_eq, stepL_eq, Nat.add_eq, Nat.add_eq] at h
    obtain ⟨r1, r2⟩ := ih (a + (d + 1)) _ (by omega) (Nat.add_pos_left hl0 _)
      (chain_up s (by omega) hl) h
    refine ⟨fun M h1 h2 => ?_, r2⟩
    rcases Nat.lt_or_ge M (a + (d + 1)) with h3 | h3
    · exact hB a d c l ha hl0 hl hb M h1 (by omega)
    · exact r1 M h3 h2

theorem dnGen_sound {B : ℕ → ℕ → ℕ → ℕ → Bool} {s : ℕ}
    (hB : ∀ b d c u : ℕ, 2 ≤ b - d → s * Real.log b ≤ u → B b d c u = true →
      ∀ M, b - d ≤ M → M ≤ b → IsDn M) {b' u' : ℕ} (hb' : 1 ≤ b') :
    ∀ (t : List (ℕ × ℕ)) (b u : ℕ), s * Real.log b ≤ u → dnGen B s b' u' t b u = true →
    b' ≤ b ∧ (∀ M, b' < M → M ≤ b → IsDn M) ∧ s * Real.log b' ≤ u' := by
  intro t
  induction t with
  | nil =>
    intro b u hu h
    rw [dnGen, Bool.and_eq_true] at h
    obtain rfl := Nat.eq_of_beq_eq_true h.1
    exact ⟨le_rfl, fun M h1 h2 => by omega,
      hu.trans (by exact_mod_cast Nat.le_of_ble_eq_true h.2)⟩
  | cons x t ih =>
    obtain ⟨d, c⟩ := x
    intro b u hu h
    rw [dnGen] at h
    split at h
    · cases h
    rename_i hb
    rw [cF_eq, cF_eq, stepL_eq, Nat.sub_eq, Nat.sub_eq] at h
    rcases Nat.lt_or_ge b (d + 1 + 1) with h0 | h0
    · -- the run would leave the positive levels
      exfalso
      have e : b - (d + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
      rw [e] at h
      have := (ih 0 _ (by simp) h).1
      omega
    obtain ⟨r0, r1, r2⟩ := ih (b - (d + 1)) _ (chain_dn s (by omega) hu) h
    refine ⟨by omega, fun M h2 h3 => ?_, r2⟩
    rcases Nat.lt_or_ge M (b - d) with h4 | h4
    · exact r1 M h2 (by omega)
    · exact hB b d c u (by omega) hu hb M h4 h3

theorem upRun_sound {a' l' a l : ℕ} {t : List (ℕ × ℕ)} (h : upRun a' l' t a l = true) (ha : 2 ≤ a)
    (hl0 : 0 < l) (hl : (l : ℝ) ≤ cS * Real.log a) :
    (∀ M, a ≤ M → M < a' → IsUp M) ∧ (l' : ℝ) ≤ cS * Real.log a' := by
  rw [upRun_eq] at h
  exact upGen_sound (fun a d c l h1 h2 h3 h4 M => upBlock_sound h1 h2 h3 h4) t a l ha hl0 hl h

theorem dnRun_sound {b' u' b u : ℕ} {t : List (ℕ × ℕ)} (h : dnRun b' u' t b u = true) (hb' : 1 ≤ b')
    (hu : cS * Real.log b ≤ u) :
    (∀ M, b' < M → M ≤ b → IsDn M) ∧ cS * Real.log b' ≤ u' := by
  rw [dnRun_eq] at h
  exact (dnGen_sound (fun b d c u h1 h2 h3 M => dnBlock_sound h1 h2 h3) hb' t b u hu h).2

lemma log_base_up : ((10461149473071299 : ℕ) : ℝ) ≤ cS * Real.log (10844 : ℕ) := by
  have h := Real.sum_range_le_log_div (x := 663 / 4759) (by norm_num) (by norm_num) 9
  have e : Real.log (10844 : ℕ) = 13 * Real.log 2 + Real.log ((1 + 663 / 4759) / (1 - 663 / 4759)) := by
    rw [show (13 : ℝ) * Real.log 2 = Real.log (2 ^ 13) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 := Real.log_two_gt_d9
  rw [e]
  norm_num [sum_range_succ, cS] at h h2 ⊢
  linarith

lemma log_base_dn : cS * Real.log (10843 : ℕ) ≤ ((10461045648609544 : ℕ) : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := 2651 / 19035) (by norm_num) (by norm_num) 9
  have e : Real.log (10843 : ℕ) = 13 * Real.log 2 + Real.log ((1 + 2651 / 19035) / (1 - 2651 / 19035)) := by
    rw [show (13 : ℝ) * Real.log 2 = Real.log (2 ^ 13) by rw [Real.log_pow]; norm_num,
      ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 := Real.log_two_lt_d9
  rw [e]
  norm_num [sum_range_succ, cS] at h h2 ⊢
  linarith

end SharpHalfGap

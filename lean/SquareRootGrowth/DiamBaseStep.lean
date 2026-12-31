/-
"Square-root growth for four outer spins of bounded diameter", Section 5, proof of Lemma (base): one value of the array
against the force, the first corner and the earlier values.
-/
import SquareRootGrowth.DiamBaseCell

namespace SquareRootGrowth.Diam.Wave

open Finset UniformGap

/-- A common bound of the constants of the wave lemma for all bottom labels. -/
noncomputable def cD (D : ℕ) : ℝ := ∑ M ∈ range (2 * D + 1), cW M

lemma cW_le {D M : ℕ} (h : M ≤ 2 * D) : cW M ≤ cD D :=
  single_le_sum (f := fun M => cW M) (fun M _ => (cW_pos M).le) (mem_range.2 (by omega))

/-- The numbers in one target. -/
structure Tgt (D : ℕ) (Γ R : ℝ) (c : Spins) (M : ℕ) (σ : ℤ) (i l : ℕ) : Prop where
  far : Far D Γ R c i
  lab : Lab c M σ
  i_le : (i : ℝ) ≤ R * kap c
  l_le : l ≤ LL c.S

section
variable {D M i l : ℕ} {Γ R : ℝ} {c : Spins} {σ : ℤ}

lemma Tgt.M_le (h : Tgt D Γ R c M σ i l) : M ≤ 2 * D := by
  have h1 := h.lab.bot; have h2 := h.far.win.m_le
  have : (M : ℝ) ≤ 2 * D := by linarith
  exact_mod_cast this

lemma LL_le (c : Spins) : (LL c.S : ℝ) ≤ kap c := by
  have h : 2 * LL c.S ≤ c.S + 1 := by unfold LL; omega
  have : 2 * (LL c.S : ℝ) ≤ c.S + 1 := by exact_mod_cast h
  unfold kap; linarith

lemma Tgt.sum_le (h : Tgt D Γ R c M σ i l) : (i : ℝ) + l ≤ (R + 1) * kap c := by
  have h1 := h.i_le
  have h2 : (l : ℝ) ≤ LL c.S := by exact_mod_cast h.l_le
  have := LL_le c
  linarith

lemma cD_pos (D : ℕ) : 0 < cD D := (cW_pos 0).trans_le (cW_le (Nat.zero_le _))

/-- The constant of the force. -/
noncomputable def cF (D : ℕ) (R : ℝ) : ℝ := 12 * (cD D * (R + 1) ^ 2) ^ (1 / 8 : ℝ)
/-- The constant of one level. -/
noncomputable def cL (D : ℕ) (R : ℝ) : ℝ := (cD D * (R + 1)) ^ (1 / 8 : ℝ)

/-- The force. -/
lemma force_part (h : Tgt D Γ R c M σ i l) (w : ℕ → ℕ → ℝ) {E : ℝ} (hE : et c w ≤ E) :
    ∑ q ∈ range i ×ˢ range l, |gk M σ i l q.1 q.2| * (2 / c.b * (if (q.1, q.2) ∈ cls c then |czZ c w q.1 q.2| else 0)) ≤
      cF D R * E * ((i : ℝ) / kap c) ^ (1 / 8 : ℝ) := by
  have hκ := kap_pos c
  have hR := h.far.R0
  have hS := h.far.win.fit.pos
  have hW := cD_pos D
  have hWM := cW_le h.M_le
  have hWM0 := cW_pos M
  have hb0 : 0 < c.b := by have := h.far.cap; have : 0 ≤ (R + 3) * kap c := by positivity
                           have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
                           linarith [h.far.cap]
  have hE0 : 0 ≤ E := le_trans (by unfold et; positivity) hE
  have hSκ : kap c ≤ c.S := by
    have : (1 : ℝ) ≤ c.S := by exact_mod_cast hS
    unfold kap; linarith
  set f : ℕ × ℕ → ℝ := fun q => if (q.1, q.2) ∈ cls c then |czZ c w q.1 q.2| else 0 with hf
  have hf0 : ∀ q, 0 ≤ f q := fun q => by simp only [hf]; split_ifs; exacts [abs_nonneg _, le_rfl]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (range i ×ˢ range l) (fun q => |gk M σ i l q.1 q.2| / √(Do c.S q.1 q.2))
    (fun q => √(Do c.S q.1 q.2) * f q)
  have hDo : ∀ q : ℕ × ℕ, 0 < √(Do c.S q.1 q.2) := fun q => Real.sqrt_pos.2 (Do_pos _ _ _)
  have g1 : ∑ q ∈ range i ×ˢ range l, (|gk M σ i l q.1 q.2| / √(Do c.S q.1 q.2)) ^ 2 ≤
      (6 * (cD D * (R + 1) ^ 2) ^ (1 / 8 : ℝ) * ((i : ℝ) / kap c) ^ (1 / 8 : ℝ)) ^ 2 := by
    have e : ∀ q : ℕ × ℕ, (|gk M σ i l q.1 q.2| / √(Do c.S q.1 q.2)) ^ 2 = gk M σ i l q.1 q.2 ^ 2 / Do c.S q.1 q.2 := fun q => by
      rw [div_pow, sq_abs, Real.sq_sqrt (Do_pos _ _ _).le]
    simp only [e]
    refine (green_weight (M := M) σ hS h.l_le).trans ?_
    have hN := h.sum_le
    have hL := LL_le c
    have a1 : (cW M * ((i : ℝ) + l) ^ 2) ^ (1 / 4 : ℝ) ≤ (cD D * (R + 1) ^ 2) ^ (1 / 4 : ℝ) * (kap c ^ 2) ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      calc _ ≤ cD D * ((R + 1) * kap c) ^ 2 := by gcongr
        _ = _ := by ring
    have a2 : ((i : ℝ) * LL c.S) ^ (1 / 4 : ℝ) ≤ ((i : ℝ) / kap c) ^ (1 / 4 : ℝ) * (kap c ^ 2) ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      calc _ ≤ (i : ℝ) * kap c := by gcongr
        _ = _ := by field_simp
    have a3 : (kap c ^ 2) ^ (1 / 4 : ℝ) * (kap c ^ 2) ^ (1 / 4 : ℝ) = kap c := by
      rw [← Real.rpow_add (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; norm_num
    have a4 : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 8 : ℝ)) ^ 2 = x ^ (1 / 4 : ℝ) := fun x hx => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    rw [mul_pow, mul_pow, a4 _ (by positivity), a4 _ (by positivity)]
    calc _ ≤ 36 / kap c * ((cD D * (R + 1) ^ 2) ^ (1 / 4 : ℝ) * (kap c ^ 2) ^ (1 / 4 : ℝ) *
          (((i : ℝ) / kap c) ^ (1 / 4 : ℝ) * (kap c ^ 2) ^ (1 / 4 : ℝ))) := by gcongr
      _ = 36 / kap c * ((cD D * (R + 1) ^ 2) ^ (1 / 4 : ℝ) * ((i : ℝ) / kap c) ^ (1 / 4 : ℝ) *
          ((kap c ^ 2) ^ (1 / 4 : ℝ) * (kap c ^ 2) ^ (1 / 4 : ℝ))) := by ring
      _ = _ := by rw [a3]; field_simp; norm_num; ring
  have g2 : ∑ q ∈ range i ×ˢ range l, (√(Do c.S q.1 q.2) * f q) ^ 2 ≤ forceD c w := by
    have e : ∀ q : ℕ × ℕ, (√(Do c.S q.1 q.2) * f q) ^ 2 =
        if q ∈ cls c then Do c.S q.1 q.2 * czZ c w q.1 q.2 ^ 2 else 0 := fun q => by
      rw [mul_pow, Real.sq_sqrt (Do_pos _ _ _).le]
      simp only [hf]
      split_ifs
      · rw [sq_abs]
      · simp
    simp only [e]
    rw [← sum_filter]
    unfold forceD
    refine sum_le_sum_of_subset_of_nonneg (fun q hq => (mem_filter.1 hq).2) fun q _ _ => ?_
    exact mul_nonneg (Do_pos _ _ _).le (sq_nonneg _)
  have g3 : √(forceD c w) ≤ c.b * E := by unfold et at hE; rwa [div_le_iff₀ hb0, mul_comm] at hE
  calc _ = 2 / c.b * ∑ q ∈ range i ×ˢ range l, |gk M σ i l q.1 q.2| / √(Do c.S q.1 q.2) * (√(Do c.S q.1 q.2) * f q) := by
        rw [mul_sum]
        refine sum_congr rfl fun q _ => ?_
        have := (hDo q).ne'
        simp only [hf]; field_simp
    _ ≤ 2 / c.b * (6 * (cD D * (R + 1) ^ 2) ^ (1 / 8 : ℝ) * ((i : ℝ) / kap c) ^ (1 / 8 : ℝ) * (c.b * E)) := by
        refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (by positivity)
        refine mul_le_mul ?_ ((Real.sqrt_le_sqrt g2).trans g3) (Real.sqrt_nonneg _) (by positivity)
        exact Real.sqrt_le_iff.2 ⟨by positivity, g1⟩
    _ = _ := by unfold cF; field_simp; ring

/-- One level in powers of `K`. -/
lemma level_part (h : Tgt D Γ R c M σ i l) (p : ℕ) : ∑ q ∈ lev i l p, |gk M σ i l q.1 q.2| ≤
    cL D R * kap c ^ (1 / 4 : ℝ) * ((i : ℝ) / kap c) ^ (1 / 8 : ℝ) * ((p : ℝ) + 1) ^ (3 / 4 : ℝ) := by
  have hκ := kap_pos c
  have hR := h.far.R0
  have hW := cD_pos D
  have hWM := cW_le h.M_le
  have hWM0 := cW_pos M
  have hN := h.sum_le
  refine (lev1 (M := M) σ i l p).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have e : kap c ^ (1 / 4 : ℝ) = (kap c ^ 2) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hκ.le]; norm_num
  unfold cL
  rw [e, ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  calc _ ≤ cD D * ((R + 1) * kap c) * i := by gcongr
    _ = _ := by field_simp

end

end SquareRootGrowth.Diam.Wave

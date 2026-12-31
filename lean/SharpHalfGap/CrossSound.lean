/-
"The Sharp Five-Valent Gap at Common Spin One Half", Proposition A.1, the levels below `50000`:
the two loops of `CrossCode.lean` bound the quotient `Y/Z`.
-/
import SharpHalfGap.CrossCode
import SharpHalfGap.CrossStep

namespace SharpHalfGap

open Finset

lemma cF_eq {α : Type} (n : ℕ) (k : ℕ → α) : cF n k = k n := by cases n <;> rfl

lemma cL_spec {s r c : ℕ} (hr : 1 ≤ r) : 1 ≤ cL s r c ∧ cL s r c ≤ r := by
  have h1 : min s r / c ≤ r := (Nat.div_le_self _ _).trans (min_le_right _ _)
  have : cL s r c = (min s r / c - 1) + 1 := rfl
  omega

lemma fl_le (x y : ℕ) : ((x / y : ℕ) : ℝ) ≤ (x : ℝ) / y := Nat.cast_div_le

lemma le_fl {x y : ℕ} (hy : 0 < y) : (x : ℝ) / y ≤ ((x / y : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hy)]
  have h1 := Nat.div_add_mod x y
  have h2 := Nat.mod_lt x hy
  have : x ≤ (x / y + 1) * y := by nlinarith
  exact_mod_cast this

lemma sub_le_cast (x y : ℕ) : (x : ℝ) - y ≤ ((x - y : ℕ) : ℝ) := by
  rw [sub_le_iff_le_add]; exact_mod_cast (by omega : x ≤ x - y + y)

lemma cast_sub_le {x y : ℕ} {z : ℝ} (hz : (x : ℝ) - y ≤ z) (h0 : 0 ≤ z) : ((x - y : ℕ) : ℝ) ≤ z := by
  rcases le_total y x with h | h
  · rwa [Nat.cast_sub h]
  · rwa [Nat.sub_eq_zero_of_le h, Nat.cast_zero]

lemma blt_iff {x y : ℕ} : Nat.blt x y = true ↔ x < y := by rw [Nat.blt_eq]

lemma cS_pos : (0 : ℝ) < cS := by norm_num [cS]
lemma cQ_eq : (cQ : ℝ) = cS * cS := by norm_num [cS, cQ]

lemma cT_eq (T x : ℕ) : cT T x = T * cQ / (cQ - x) := by
  unfold cT
  generalize cQ = q
  rfl

/-- The scaled quotient. -/
lemma quot_eq {T x : ℕ} {m : ℝ} (hm : (x : ℝ) = m * T) (hx : x < cQ) :
    ((T : ℝ) / cS) / (1 - m / cS * (T / cS)) = (T * cQ : ℝ) / (cQ - x) / cS := by
  have h1 : (0 : ℝ) < cQ - x := sub_pos.2 (by exact_mod_cast hx)
  have hS := cS_pos
  have h2 : 1 - m / cS * (T / cS) = (cQ - x : ℝ) / cQ := by rw [hm, cQ_eq]; field_simp
  have h3 : (0 : ℝ) < cQ := by rw [cQ_eq]; positivity
  rw [h2]; field_simp

section
variable {a b M : ℕ} {v : ℝ}

lemma scale_le {W : ℕ} {x : ℝ} (hx : 0 ≤ x) (hW : v * cS ≤ W) : v * x ≤ W * x / cS := by
  rw [le_div_iff₀ cS_pos]; have := mul_le_mul_of_nonneg_right hW hx; linarith

lemma le_scale {W : ℕ} {x : ℝ} (hx : 0 ≤ x) (hW : (W : ℝ) ≤ v * cS) : W * x / cS ≤ v * x := by
  rw [div_le_iff₀ cS_pos]; have := mul_le_mul_of_nonneg_right hW hx; linarith

theorem upLoop_sound (haM : a ≤ M) (hMb : M ≤ b) (hv : 0 < v) {W c : ℕ} (hW : v * cS ≤ W) :
    ∀ f i T : ℕ, i ≤ a → 0 ≤ sY (phRho 1 M) (phMu 1 M) v i → 0 < sZ (phRho 1 M) (phMu 1 M) v i →
      sY (phRho 1 M) (phMu 1 M) v i ≤ T / cS * sZ (phRho 1 M) (phMu 1 M) v i →
      ∀ T', upLoop a (Nat.mul 2 (Nat.add a (b - a + 1))) W c f i T = T' + 1 →
        0 ≤ sY (phRho 1 M) (phMu 1 M) v a ∧ 0 < sZ (phRho 1 M) (phMu 1 M) v a ∧
        sY (phRho 1 M) (phMu 1 M) v a ≤ (T' + 1 : ℕ) / cS * sZ (phRho 1 M) (phMu 1 M) v a := by
  intro f
  induction f with
  | zero => intro i T _ _ _ _ T' h; simp [upLoop] at h
  | succ f ih =>
    intro i T hi hY hZ hT T' h
    rw [upLoop] at h
    simp only [cF_eq] at h
    split at h
    · rename_i hb
      have : i = a := by have := blt_iff.not.1 (by rw [hb]; decide); omega
      subst this; rw [← h]; exact ⟨hY, hZ, hT⟩
    rename_i hb
    have hia : i < a := blt_iff.1 hb
    split at h
    · simp at h
    rename_i hx
    replace hx := blt_iff.1 hx
    obtain ⟨hL1, hL2⟩ := cL_spec (s := i + 1) (r := Nat.sub a i) (c := c) (Nat.sub_pos_of_lt hia)
    generalize cL (i + 1) (Nat.sub a i) c = L at h hx hL1 hL2
    have hiL : i + L ≤ a := by have : L ≤ a - i := hL2; omega
    have r1 : (i : ℝ) + L ≤ a := by exact_mod_cast hiL
    have r2 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have r3 : (0 : ℝ) ≤ i := i.cast_nonneg
    have r4 : (a : ℝ) ≤ b := by exact_mod_cast haM.trans hMb
    -- the harmonic part
    have H1 : (W : ℝ) * (L * (((i : ℝ) + 1) + (i + L)) / (2 * (((i : ℝ) + 1) * (i + L)))) ≤
        uH (Nat.mul W L) (i + 1) (Nat.add i L) := by
      have := le_fl (x := W * L * ((i + 1) + (i + L))) (y := 2 * ((i + 1) * (i + L))) (by positivity)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · push_cast; ring
      · exact (Nat.cast_succ _).symm
    generalize uH (Nat.mul W L) (i + 1) (Nat.add i L) = hh at h hx H1
    have R1 : (W : ℝ) * (L * (((i : ℝ) + 1) + (i + L)) / (2 * (((i : ℝ) + 1) * (i + L))) +
        L * (((a : ℝ) - i) + (a + 1 - (i + L))) / (2 * (((a : ℝ) - i) * (a + 1 - (i + L))))) ≤
        uR (Nat.mul W L) hh (Nat.sub a i) (Nat.sub (a + 1) (Nat.add i L)) := by
      have h1 := le_fl (x := W * L * ((a - i) + (a + 1 - (i + L))))
        (y := 2 * ((a - i) * (a + 1 - (i + L))))
        (Nat.mul_pos two_pos (Nat.mul_pos (by omega) (by omega)))
      have e : ((uR (Nat.mul W L) hh (Nat.sub a i) (Nat.sub (a + 1) (Nat.add i L)) : ℕ) : ℝ) =
          hh + (((W * L * ((a - i) + (a + 1 - (i + L))) / (2 * ((a - i) * (a + 1 - (i + L)))) : ℕ) : ℝ)
            + 1) := by
        rw [← Nat.cast_succ, ← Nat.cast_add]; rfl
      rw [e, mul_add]
      refine add_le_add H1 (le_trans (le_of_eq ?_) h1)
      push_cast [Nat.cast_sub hia.le, Nat.cast_sub (by omega : i + L ≤ a + 1)]
      ring
    generalize uR (Nat.mul W L) hh (Nat.sub a i) (Nat.sub (a + 1) (Nat.add i L)) = rr at h hx R1
    have M1 : (W : ℝ) * (L * (((i : ℝ) + 1) + (i + L)) / (2 * (((i : ℝ) + 1) * (i + L))) -
        2 * L / (2 * ((b : ℝ) + 1) + (((i : ℝ) + 1) + (i + L)))) ≤
        (Nat.sub hh (Nat.div (Nat.mul 2 (Nat.mul W L)) (Nat.add (Nat.mul 2 (Nat.add a (b - a + 1)))
          (Nat.add (i + 1) (Nat.add i L)))) : ℕ) := by
      have h1 := fl_le (2 * (W * L)) (2 * (a + (b - a + 1)) + (i + 1 + (i + L)))
      refine le_trans ?_ (sub_le_cast hh (2 * (W * L) / (2 * (a + (b - a + 1)) + (i + 1 + (i + L)))))
      rw [mul_sub]
      refine sub_le_sub H1 (h1.trans (le_of_eq ?_))
      have : a + (b - a + 1) = b + 1 := by omega
      rw [this]; push_cast; ring
    generalize Nat.sub hh (Nat.div (Nat.mul 2 (Nat.mul W L)) (Nat.add (Nat.mul 2 (Nat.add a (b - a + 1)))
          (Nat.add (i + 1) (Nat.add i L)))) = mm at h hx M1
    have hS := cS_pos
    rw [Nat.add_eq, Nat.mul_eq] at hx h
    rw [cF_eq, cT_eq, Nat.succ_eq_add_one] at h
    have X := up_sites (ρ := phRho 1 M) (μ := phMu 1 M) (v := v) (i := i) (L := L) (t := T / cS)
      (R := rr / cS) (m := mm / cS)
      (fun j hj => (mul_pos hv (phRho_pos (by omega))).le) (fun j _ => (mul_pos hv (phMu_pos _ _ _)).le)
      (by
        rw [← mul_sum]
        have h0 := sum_rho_le haM hMb hL1 hiL
        have h1 : 0 ≤ ∑ j ∈ range L, phRho 1 M (i + j) := sum_nonneg fun j hj =>
          (phRho_pos (by have := mem_range.1 hj; omega)).le
        exact (mul_le_mul_of_nonneg_left h0 hv.le).trans ((scale_le (h1.trans h0) hW).trans
          (div_le_div_of_nonneg_right R1 hS.le)))
      (by
        rw [← mul_sum]
        have h0 := sum_mu_le haM hMb hL1 hiL
        have h1 : 0 ≤ ∑ j ∈ range L, phMu 1 M (i + j) := sum_nonneg fun j _ => (phMu_pos _ _ _).le
        exact (mul_le_mul_of_nonneg_left h0 hv.le).trans ((scale_le (h1.trans h0) hW).trans
          (div_le_div_of_nonneg_right M1 hS.le)))
      (by
        have : (mm : ℝ) * (T + rr) < cS * cS := by rw [← cQ_eq]; exact_mod_cast hx
        rw [← add_div, div_mul_div_comm, div_lt_one (by positivity)]; exact this)
      (by positivity) hY hZ hT
    obtain ⟨x1, x2, x3⟩ := X
    refine ih _ _ hiL x2 x1 (x3.trans (mul_le_mul_of_nonneg_right ?_ x1.le)) T' h
    have hq := quot_eq (T := T + rr) (x := mm * (T + rr)) (m := mm) (by push_cast; ring) hx
    rw [← add_div, ← Nat.cast_add, hq]
    refine div_le_div_of_nonneg_right ?_ hS.le
    have h1 := le_fl (x := (T + rr) * cQ) (y := cQ - mm * (T + rr)) (Nat.sub_pos_of_lt hx)
    rw [Nat.cast_sub hx.le] at h1
    rw [Nat.cast_add_one]
    refine le_trans (le_of_eq ?_) h1
    push_cast; ring

theorem dnLoop_sound (haM : a ≤ M) (hMb : M ≤ b) (hv : 0 < v) {W c : ℕ} (hW : (W : ℝ) ≤ v * cS)
    (hZ : ∀ j ≤ a, 0 < sZ (phRho 1 M) (phMu 1 M) v j) :
    ∀ f i T : ℕ, i ≤ a → T / cS * sZ (phRho 1 M) (phMu 1 M) v i ≤ sY (phRho 1 M) (phMu 1 M) v i →
      dnLoop a (Nat.mul 2 (a + 1)) (Nat.mul 2 (b + 1)) W c f i T = false := by
  intro f
  induction f with
  | zero => intro i T _ _; rfl
  | succ f ih =>
    intro i T hi hT
    rw [dnLoop]
    simp only [cF_eq]
    split
    · rfl
    rename_i hb
    have hia : i < a := blt_iff.1 hb
    obtain ⟨hL1, hL2⟩ := cL_spec (s := i + 1) (r := Nat.sub a i) (c := c) (Nat.sub_pos_of_lt hia)
    generalize cL (i + 1) (Nat.sub a i) c = L at hL1 hL2 ⊢
    have hiL : i + L ≤ a := by have : L ≤ a - i := hL2; omega
    have r1 : (i : ℝ) + L ≤ a := by exact_mod_cast hiL
    have r2 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    have r3 : (0 : ℝ) ≤ i := i.cast_nonneg
    have r4 : (a : ℝ) ≤ b := by exact_mod_cast haM.trans hMb
    have hab : i + 1 + (i + L) ≤ 2 * (b + 1) := by omega
    have H1 : ((Nat.div (Nat.mul 2 (Nat.mul W L)) (Nat.add (i + 1) (Nat.add i L)) : ℕ) : ℝ) ≤
        W * (2 * L / (((i : ℝ) + 1) + (i + L))) := by
      refine (fl_le (2 * (W * L)) (i + 1 + (i + L))).trans (le_of_eq ?_)
      push_cast; ring
    generalize Nat.div (Nat.mul 2 (Nat.mul W L)) (Nat.add (i + 1) (Nat.add i L)) = hh at H1 ⊢
    have R1 : ((Nat.add hh (Nat.div (Nat.mul 2 (Nat.mul W L))
        (Nat.sub (Nat.mul 2 (b + 1)) (Nat.add (i + 1) (Nat.add i L)))) : ℕ) : ℝ) ≤
        W * (2 * L / (((i : ℝ) + 1) + (i + L)) +
          2 * L / (2 * ((b : ℝ) + 1) - (((i : ℝ) + 1) + (i + L)))) := by
      have h1 := fl_le (2 * (W * L)) (2 * (b + 1) - (i + 1 + (i + L)))
      rw [mul_add]
      refine (le_of_eq (Nat.cast_add _ _)).trans (add_le_add H1 (h1.trans (le_of_eq ?_)))
      rw [Nat.cast_sub hab]; push_cast; ring
    generalize Nat.add hh (Nat.div (Nat.mul 2 (Nat.mul W L))
        (Nat.sub (Nat.mul 2 (b + 1)) (Nat.add (i + 1) (Nat.add i L)))) = rr at R1 ⊢
    have hS := cS_pos
    have hmu0 : 0 ≤ ∑ j ∈ range L, v * phMu 1 M (i + j) :=
      sum_nonneg fun j _ => (mul_pos hv (phMu_pos _ _ _)).le
    have M1 : ((Nat.sub hh (Nat.succ (Nat.div (Nat.mul (Nat.mul W L)
        (Nat.add (Nat.mul 2 (a + 1)) (Nat.add (i + 1) (Nat.add i L))))
        (Nat.mul 2 (Nat.mul (Nat.add a (i + 2)) (Nat.add (a + 1) (Nat.add i L)))))) : ℕ) : ℝ) / cS ≤
        ∑ j ∈ range L, v * phMu 1 M (i + j) := by
      rw [div_le_iff₀ hS]
      refine cast_sub_le ?_ (by positivity)
      have h1 := le_fl (x := W * L * (2 * (a + 1) + (i + 1 + (i + L))))
        (y := 2 * ((a + (i + 2)) * (a + 1 + (i + L)))) (by positivity)
      have h2 := le_sum_mu haM hMb hL1 hiL
      have h3 : (W : ℝ) * ∑ j ∈ range L, phMu 1 M (i + j) ≤
          (∑ j ∈ range L, v * phMu 1 M (i + j)) * cS := by
        rw [← mul_sum]
        have := mul_le_mul_of_nonneg_right hW
          (sum_nonneg fun j (_ : j ∈ range L) => (phMu_pos 1 M (i + j)).le)
        linarith
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left h2 W.cast_nonneg).trans h3)
      rw [mul_sub]
      refine sub_le_sub H1 ((le_of_eq ?_).trans (h1.trans (le_of_eq (Nat.cast_succ _).symm)))
      push_cast; ring
    generalize Nat.sub hh (Nat.succ (Nat.div (Nat.mul (Nat.mul W L)
        (Nat.add (Nat.mul 2 (a + 1)) (Nat.add (i + 1) (Nat.add i L))))
        (Nat.mul 2 (Nat.mul (Nat.add a (i + 2)) (Nat.add (a + 1) (Nat.add i L)))))) = mm at M1 ⊢
    have R2 : (rr : ℝ) / cS ≤ ∑ j ∈ range L, v * phRho 1 M (i + j) := by
      have h0 := le_sum_rho haM hMb hL1 hiL
      have hd : 0 < 2 * ((b : ℝ) + 1) - (((i : ℝ) + 1) + (i + L)) := by linarith
      rw [← mul_sum]
      exact (div_le_div_of_nonneg_right R1 hS.le).trans ((le_scale (by positivity) hW).trans
        (mul_le_mul_of_nonneg_left h0 hv.le))
    simp only [cT_eq, Nat.add_eq, Nat.mul_eq]
    split
    · -- one site
      rename_i hL
      obtain rfl : L = 1 := Nat.eq_of_beq_eq_true hL
      simp only [sum_range_one, add_zero] at M1 R2
      obtain ⟨y1, y2⟩ := dn_one (t := T / cS) (mul_pos hv (phMu_pos _ _ _)).le R2 M1 (by positivity)
        (by positivity) (hZ i hi) (hZ (i + 1) hia) hT
      have hx : mm * (T + rr) < cQ := by
        rw [← add_div, div_mul_div_comm, div_lt_one (by positivity), ← cQ_eq] at y1
        exact_mod_cast y1
      split
      · rename_i hx'
        exact absurd ((blt_iff.2 hx).symm.trans hx') (by decide)
      refine ih _ _ hiL (le_trans (mul_le_mul_of_nonneg_right ?_ (hZ (i + 1) hia).le) y2)
      have hq := quot_eq (T := T + rr) (x := mm * (T + rr)) (m := mm) (by push_cast; ring) hx
      rw [← add_div, ← Nat.cast_add, hq]
      refine div_le_div_of_nonneg_right ?_ hS.le
      have h1 := fl_le ((T + rr) * cQ) (cQ - mm * (T + rr))
      rw [Nat.cast_sub hx.le] at h1
      refine h1.trans (le_of_eq ?_)
      push_cast; ring
    · obtain ⟨y1, y2⟩ := dn_sites (t := T / cS) (fun j hj => (mul_pos hv (phRho_pos (by omega))).le)
        (fun j _ => (mul_pos hv (phMu_pos _ _ _)).le) R2 M1 (by positivity)
        (fun j hj => hZ (i + j) (by omega)) hT
      have hx : mm * T < cQ := by
        rw [div_mul_div_comm, div_lt_one (by positivity), ← cQ_eq] at y1
        exact_mod_cast y1
      split
      · rename_i hx'
        exact absurd ((blt_iff.2 hx).symm.trans hx') (by decide)
      refine ih _ _ hiL (le_trans (mul_le_mul_of_nonneg_right ?_ (hZ (i + L) hiL).le) y2)
      have hq := quot_eq (T := T) (x := mm * T) (m := mm) (by push_cast; ring) hx
      rw [hq, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hS.le
      have h1 := fl_le (T * cQ) (cQ - mm * T)
      rw [Nat.cast_sub hx.le] at h1
      rw [Nat.cast_add]
      refine (add_le_add (h1.trans (le_of_eq ?_)) le_rfl)
      push_cast; ring

end

end SharpHalfGap

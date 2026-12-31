/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the edges in the cut row, from the bounds
at the two corners and the force below.
-/
import SquareRootGrowth.DiamTailForce
import SquareRootGrowth.DiamTailPow
import SquareRootGrowth.DiamTailLower
import SquareRootGrowth.DiamRound

namespace SquareRootGrowth.Diam

open Finset UniformGap

/-- The two bounds of the entries up to the row `J`. -/
structure Cor (c : Spins) (w : ℕ → ℕ → ℝ) (J : ℕ) (H : ℝ) : Prop where
  H0 : 0 ≤ H
  c1 : ∀ i l : ℕ, i ≤ J → |w i l| ≤ H * (((i : ℝ) + l) / cK c) ^ (3 / 8 : ℝ)
  c2 : ∀ i l : ℕ, i ≤ J → |w i l| ≤ H * ((i : ℝ) / cK c) ^ (1 / 8 : ℝ)

/-- The part of the force in the edges of the row `J`. -/
noncomputable def Fo (c : Spins) (w : ℕ → ℕ → ℝ) (J m : ℕ) : ℝ :=
  ∑ j ∈ range J, 2 / c.b * (if (j, m) ∈ cls c then |czZ c w j m| else 0)

noncomputable def rQ (D : ℕ) (Γ R : ℝ) : ℝ := 4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D)
noncomputable def rC (D : ℕ) (Γ R : ℝ) : ℝ := 480 * ((D : ℝ) + 1) ^ 2 + 12 * ((R + 1) * (R + 2)) * rQ D Γ R

lemma rpow_le_base {x y p : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ y) (hp : 0 ≤ p) (hp1 : p ≤ 1) : x ^ p ≤ y :=
  (Real.rpow_le_rpow hx hxy hp).trans ((Real.rpow_le_rpow_of_exponent_le hy hp1).trans (le_of_eq (Real.rpow_one y)))

section
variable {c : Spins} {D J : ℕ} {Γ R H : ℝ} {w : ℕ → ℕ → ℝ}

lemma cK_pos (c : Spins) : (1 : ℝ) ≤ cK c := by exact_mod_cast (show 1 ≤ cK c by unfold cK; omega)

lemma row_diff (hΓ : 1 ≤ Γ) (h : Far D Γ R c J) (hw : OnNds c w) (hH : Cor c w J H) {m : ℕ} (hm : m < LL c.S) :
    |w J (m + 1) - w J m| ≤ Fo c w J m +
      rC D Γ R * H * (pf (cK c) (3 / 8) m + pf (cK c) (1 / 8) (LL c.S - 1 - m) + 1 / cK c) := by
  have hK := cK_pos c
  have hK1 : 1 ≤ cK c := by unfold cK; omega
  have hK0 : (0 : ℝ) < cK c := by linarith
  obtain ⟨k1, k2⟩ := kap_cK c
  have hκ := kap_pos c
  have hH0 := hH.H0
  have hR := h.R0
  have hJ : (J : ℝ) ≤ (R + 1) * cK c := h.I_le.trans (mul_le_mul_of_nonneg_left k1 (by linarith))
  have hLK : LL c.S ≤ cK c := by unfold LL cK; omega
  have hQ : 0 ≤ rQ D Γ R := by unfold rQ; positivity
  set m' := LL c.S - 1 - m with hm'
  set u : ℕ → ℝ := fun j => ((((j + m : ℕ) : ℝ) + 1) / cK c) ^ (3 / 8 : ℝ)
  set v : ℕ → ℝ := fun j => ((((j + m' : ℕ) : ℝ) + 1) / cK c) ^ (1 / 8 : ℝ)
  have hw0 : ∀ l, w 0 l = 0 := fun l => hw 0 l fun hn => by have := (mem_nds h.win.fit).1 hn; omega
  have e : w J (m + 1) - w J m = ∑ j ∈ range J, mix w j m := by
    have h1 := sum_range_sub (fun j => w j (m + 1) - w j m) J
    simp only [hw0, sub_self, sub_zero] at h1
    rw [← h1]
    exact sum_congr rfl fun j _ => by unfold mix; ring
  have cell : ∀ j ∈ range J, |mix w j m| ≤ 2 / c.b * (if (j, m) ∈ cls c then |czZ c w j m| else 0) +
      (80 * ((D : ℝ) + 1) ^ 2 * H * (u j * zz (j + m)) + 40 * ((D : ℝ) + 1) ^ 2 * H * (v j * zz (j + m')) +
        12 * (R + 2) * rQ D Γ R * H / (cK c : ℝ) ^ 2) := by
    intro j hj
    rw [mem_range] at hj
    have hjr : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
    have hmr : (m : ℝ) + 1 ≤ cK c := by exact_mod_cast (show m + 1 ≤ cK c by omega)
    have hmr' : (m' : ℝ) + 1 ≤ cK c := by exact_mod_cast (show m' + 1 ≤ cK c by omega)
    have u0 : 0 ≤ u j := by positivity
    have v0 : 0 ≤ v j := by positivity
    have u1 : u j ≤ R + 2 := rpow_le_base (by positivity) (by
      rw [div_le_iff₀ hK0]; push_cast; linarith) (by linarith) (by norm_num) (by norm_num)
    have v1 : v j ≤ R + 2 := rpow_le_base (by positivity) (by
      rw [div_le_iff₀ hK0]; push_cast; linarith) (by linarith) (by norm_num) (by norm_num)
    have hx : ∀ i l, i = j ∨ i = j + 1 → l = m ∨ l = m + 1 → |w i l| ≤ 2 * H * u j := by
      intro i l hi hl
      have hi1 : (i : ℝ) ≤ j + 1 := by exact_mod_cast (show i ≤ j + 1 by omega)
      have hl1 : (l : ℝ) ≤ m + 1 := by exact_mod_cast (show l ≤ m + 1 by omega)
      refine (hH.c1 i l (by omega)).trans ?_
      have h2 : (((i : ℝ) + l) / cK c) ^ (3 / 8 : ℝ) ≤ 2 * u j := by
        have h3 : ((i : ℝ) + l) / cK c ≤ 2 * ((((j + m : ℕ) : ℝ) + 1) / cK c) := by
          rw [← mul_div_assoc]; refine div_le_div_of_nonneg_right ?_ hK0.le
          push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
        refine (Real.rpow_le_rpow (by positivity) h3 (by norm_num)).trans ?_
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        exact mul_le_mul_of_nonneg_right (rpow_le_base (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)) u0
      calc _ ≤ H * (2 * u j) := mul_le_mul_of_nonneg_left h2 hH0
        _ = _ := by ring
    have hy : ∀ i l, i = j ∨ i = j + 1 → l = m ∨ l = m + 1 → |w i l| ≤ H * v j := by
      intro i l hi hl
      have hi1 : (i : ℝ) ≤ j + 1 := by exact_mod_cast (show i ≤ j + 1 by omega)
      refine (hH.c2 i l (by omega)).trans (mul_le_mul_of_nonneg_left ?_ hH0)
      refine Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ?_ hK0.le) (by norm_num)
      push_cast; linarith [(Nat.cast_nonneg m' : (0 : ℝ) ≤ m')]
    refine (mix_cell2 h hw hj hm hx hy).trans (add_le_add le_rfl ?_)
    have hq : 4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2 ≤ 4 * rQ D Γ R / (cK c : ℝ) ^ 2 := by
      change rQ D Γ R / kap c ^ 2 ≤ _
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (cK c : ℝ) ^ 2 ≤ (2 * kap c) ^ 2 := pow_le_pow_left₀ hK0.le k2 2
      calc _ ≤ rQ D Γ R * (2 * kap c) ^ 2 := mul_le_mul_of_nonneg_left this hQ
        _ = _ := by ring
    have hq0 : 0 ≤ 4 * rQ D Γ R / (cK c : ℝ) ^ 2 := by positivity
    have t1 : 2 * H * u j * (4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2) ≤ 2 * H * (R + 2) * (4 * rQ D Γ R / (cK c : ℝ) ^ 2) := by
      gcongr
    have t2 : H * v j * (4 * (4 * Γ ^ 2 * (R + 3) ^ 2 + Γ * D) / kap c ^ 2) ≤ H * (R + 2) * (4 * rQ D Γ R / (cK c : ℝ) ^ 2) := by
      gcongr
    have e2 : 12 * (R + 2) * rQ D Γ R * H / (cK c : ℝ) ^ 2 = 2 * H * (R + 2) * (4 * rQ D Γ R / (cK c : ℝ) ^ 2) +
        H * (R + 2) * (4 * rQ D Γ R / (cK c : ℝ) ^ 2) := by ring
    rw [e2, mul_add (2 * H * u j), mul_add (H * v j)]
    calc _ ≤ 2 * H * u j * (40 * ((D : ℝ) + 1) ^ 2 * zz (j + m)) + 2 * H * (R + 2) * (4 * rQ D Γ R / (cK c : ℝ) ^ 2) +
          (H * v j * (40 * ((D : ℝ) + 1) ^ 2 * zz (j + m')) + H * (R + 2) * (4 * rQ D Γ R / (cK c : ℝ) ^ 2)) :=
          add_le_add (add_le_add le_rfl t1) (add_le_add le_rfl t2)
      _ = _ := by ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum cell).trans ?_)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum _ _ (80 * ((D : ℝ) + 1) ^ 2 * H),
    ← mul_sum _ _ (40 * ((D : ℝ) + 1) ^ 2 * H), sum_const, card_range, nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  have s1 : ∑ j ∈ range J, u j * zz (j + m) ≤ 6 * pf (cK c) (3 / 8) m := pf_col hK1 (by norm_num) (by norm_num) m J
  have s2 : ∑ j ∈ range J, v j * zz (j + m') ≤ 6 * pf (cK c) (1 / 8) m' := pf_col hK1 (by norm_num) (by norm_num) m' J
  have s3 : (J : ℝ) * (12 * (R + 2) * rQ D Γ R * H / (cK c : ℝ) ^ 2) ≤ 12 * ((R + 1) * (R + 2)) * rQ D Γ R * H * (1 / cK c) := by
    calc _ ≤ (R + 1) * cK c * (12 * (R + 2) * rQ D Γ R * H / (cK c : ℝ) ^ 2) := by gcongr
      _ = _ := by field_simp
  have p1 := pf_nonneg (cK c) (3 / 8) m
  have p2 := pf_nonneg (cK c) (1 / 8) m'
  have hD2 : 0 ≤ ((D : ℝ) + 1) ^ 2 * H := by positivity
  have hX : 0 ≤ 12 * ((R + 1) * (R + 2)) * rQ D Γ R * H := by positivity
  have p3 : 0 ≤ 1 / (cK c : ℝ) := by positivity
  have s1' := mul_le_mul_of_nonneg_left s1 (by positivity : 0 ≤ 80 * ((D : ℝ) + 1) ^ 2 * H)
  have s2' := mul_le_mul_of_nonneg_left s2 (by positivity : 0 ≤ 40 * ((D : ℝ) + 1) ^ 2 * H)
  have m1 := mul_nonneg hD2 p1; have m2 := mul_nonneg hD2 p2; have m3 := mul_nonneg hD2 p3
  have m4 := mul_nonneg hX p1; have m5 := mul_nonneg hX p2
  unfold rC
  generalize pf (cK c) (3 / 8) m = A at *
  generalize pf (cK c) (1 / 8) m' = B at *
  generalize 1 / (cK c : ℝ) = E at *
  have e3 : (480 * ((D : ℝ) + 1) ^ 2 + 12 * ((R + 1) * (R + 2)) * rQ D Γ R) * H * (A + B + E) =
      480 * (((D : ℝ) + 1) ^ 2 * H * A) + 480 * (((D : ℝ) + 1) ^ 2 * H * B) + 480 * (((D : ℝ) + 1) ^ 2 * H * E) +
        12 * ((R + 1) * (R + 2)) * rQ D Γ R * H * A + 12 * ((R + 1) * (R + 2)) * rQ D Γ R * H * B +
        12 * ((R + 1) * (R + 2)) * rQ D Γ R * H * E := by ring
  have e4 : 80 * ((D : ℝ) + 1) ^ 2 * H * (6 * A) = 480 * (((D : ℝ) + 1) ^ 2 * H * A) := by ring
  have e5 : 40 * ((D : ℝ) + 1) ^ 2 * H * (6 * B) = 240 * (((D : ℝ) + 1) ^ 2 * H * B) := by ring
  rw [e4] at s1'; rw [e5] at s2'; rw [e3]
  linarith only [s1', s2', s3, m1, m2, m3, m4, m5]

lemma rwt_facts {K m : ℕ} (hm : m < K) : 0 ≤ rwt K m ∧ rwt K m ≤ 2 * (√(K : ℝ) * √((m : ℝ) + 1)) ∧ rwt K m ≤ K - m := by
  have hmr : (m : ℝ) + 1 ≤ K := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨le_min (SquareRootGrowth.qq_nonneg K m) (by linarith), (min_le_left _ _).trans ?_, min_le_right _ _⟩
  unfold SquareRootGrowth.qq
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  nlinarith

/-- The force part of the edges. -/
lemma row_force (h : Far D Γ R c J) :
    ∑ m ∈ range (LL c.S), rwt (cK c) m * Fo c w J m ^ 2 ≤ 256 * (R + 1) * (forceD c w / c.b ^ 2) := by
  classical
  have hK := cK_pos c
  have hK0 : (0 : ℝ) < cK c := by linarith
  have hsK : 0 < √(cK c : ℝ) := Real.sqrt_pos.2 hK0
  have hKK := Real.mul_self_sqrt hK0.le
  obtain ⟨k1, k2⟩ := kap_cK c
  have hκ := kap_pos c
  have hS := h.win.fit.pos
  have hb := win_b h.win
  have hR := h.R0
  have hLK : LL c.S ≤ cK c := by unfold LL cK; omega
  have hsJ : √(J : ℝ) ≤ (R + 1) * √(cK c : ℝ) :=
    sqrt_card hK0 hR (h.I_le.trans (mul_le_mul_of_nonneg_left k1 (by linarith)))
  set g : ℕ → ℕ → ℝ := fun j m => if (j, m) ∈ cls c then |czZ c w j m| else 0
  have hg : ∀ j m, 0 ≤ Do c.S j m * g j m ^ 2 := fun j m => mul_nonneg (Do_pos _ _ _).le (sq_nonneg _)
  have col : ∀ m ∈ range (LL c.S), rwt (cK c) m * Fo c w J m ^ 2 ≤
      256 * (R + 1) / c.b ^ 2 * ∑ j ∈ range J, Do c.S j m * g j m ^ 2 := by
    intro m hm
    rw [mem_range] at hm
    set m' := LL c.S - 1 - m
    obtain ⟨r0, r1, r2⟩ := rwt_facts (K := cK c) (m := m) (by omega)
    have hm'1 : (cK c : ℝ) - m ≤ 2 * ((m' : ℝ) + 1) := by
      have : cK c ≤ 2 * (m' + 1) + m := by simp only [m']; unfold LL cK at *; omega
      have : (cK c : ℝ) ≤ 2 * (m' + 1) + m := by exact_mod_cast this
      linarith
    have hm'2 : (m' : ℝ) + 1 ≤ cK c := by exact_mod_cast (show m' + 1 ≤ cK c by omega)
    have cs : (∑ j ∈ range J, g j m) ^ 2 ≤ (∑ j ∈ range J, 1 / Do c.S j m) * ∑ j ∈ range J, Do c.S j m * g j m ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => (one_div_pos.2 (Do_pos _ _ _)).le) (fun j _ => hg j m)
        fun j _ => le_of_eq (by have := (Do_pos c.S j m).ne'; field_simp)
    have inv : ∑ j ∈ range J, 1 / Do c.S j m ≤ 8 / cK c * √(J : ℝ) * (uu m + uu m') := by
      refine (sum_le_sum fun j _ => inv_Do hS hm).trans ?_
      rw [← mul_sum, ← sum_mul]
      have t1 := uu_range J
      have t2 : 1 / (c.S : ℝ) ≤ 2 / cK c := (inv_S hS).trans (by rw [div_le_div_iff₀ hκ hK0]; linarith)
      have u1 := uu_nonneg m; have u2 := uu_nonneg m'
      calc 2 / (c.S : ℝ) * ((∑ j ∈ range J, uu j) * (uu m + uu m')) =
            2 * (1 / (c.S : ℝ)) * (∑ j ∈ range J, uu j) * (uu m + uu m') := by ring
        _ ≤ 2 * (2 / cK c) * (2 * √(J : ℝ)) * (uu m + uu m') := by
            have : 0 ≤ ∑ j ∈ range J, uu j := sum_nonneg fun j _ => uu_nonneg j
            gcongr
        _ = _ := by ring
    have a1 : √((m : ℝ) + 1) * uu m ≤ 1 := by
      unfold uu
      rw [mul_one_div, div_le_one (Real.sqrt_pos.2 (by positivity))]
      exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have a2 : ((m' : ℝ) + 1) * uu m' ≤ √(cK c : ℝ) := by
      have p : (0 : ℝ) < √(2 * (m' : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      unfold uu
      rw [mul_one_div, div_le_iff₀ p, ← Real.sqrt_mul hK0.le]
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq]
      exact mul_le_mul hm'2 (by linarith [(Nat.cast_nonneg m' : (0 : ℝ) ≤ m')]) (by positivity) hK0.le
    have wt : rwt (cK c) m * (uu m + uu m') ≤ 4 * √(cK c : ℝ) := by
      have t1 : rwt (cK c) m * uu m ≤ 2 * √(cK c : ℝ) := by
        calc _ ≤ 2 * (√(cK c : ℝ) * √((m : ℝ) + 1)) * uu m := mul_le_mul_of_nonneg_right r1 (uu_nonneg m)
          _ = 2 * √(cK c : ℝ) * (√((m : ℝ) + 1) * uu m) := by ring
          _ ≤ 2 * √(cK c : ℝ) * 1 := mul_le_mul_of_nonneg_left a1 (by positivity)
          _ = _ := mul_one _
      have t2 : rwt (cK c) m * uu m' ≤ 2 * √(cK c : ℝ) := by
        calc _ ≤ 2 * ((m' : ℝ) + 1) * uu m' := mul_le_mul_of_nonneg_right (r2.trans hm'1) (uu_nonneg m')
          _ = 2 * (((m' : ℝ) + 1) * uu m') := by ring
          _ ≤ _ := by linarith
      rw [mul_add]; linarith
    have hP : 0 ≤ ∑ j ∈ range J, Do c.S j m * g j m ^ 2 := sum_nonneg fun j _ => hg j m
    have eF : Fo c w J m = 2 / c.b * ∑ j ∈ range J, g j m := by unfold Fo; rw [← mul_sum]
    have main : rwt (cK c) m * ∑ j ∈ range J, 1 / Do c.S j m ≤ 32 * (R + 1) := by
      calc _ ≤ rwt (cK c) m * (8 / cK c * √(J : ℝ) * (uu m + uu m')) := mul_le_mul_of_nonneg_left inv r0
        _ = 8 / cK c * √(J : ℝ) * (rwt (cK c) m * (uu m + uu m')) := by ring
        _ ≤ 8 / cK c * ((R + 1) * √(cK c : ℝ)) * (4 * √(cK c : ℝ)) := by
            have : 0 ≤ rwt (cK c) m * (uu m + uu m') := mul_nonneg r0 (add_nonneg (uu_nonneg _) (uu_nonneg _))
            gcongr
        _ = 32 * (R + 1) * (√(cK c : ℝ) * √(cK c : ℝ)) / cK c := by ring
        _ = _ := by rw [hKK]; field_simp
    calc rwt (cK c) m * Fo c w J m ^ 2 = 4 / c.b ^ 2 * (rwt (cK c) m * (∑ j ∈ range J, g j m) ^ 2) := by rw [eF]; ring
      _ ≤ 4 / c.b ^ 2 * (rwt (cK c) m * ((∑ j ∈ range J, 1 / Do c.S j m) * ∑ j ∈ range J, Do c.S j m * g j m ^ 2)) := by
          gcongr
      _ = 4 / c.b ^ 2 * (rwt (cK c) m * ∑ j ∈ range J, 1 / Do c.S j m) * ∑ j ∈ range J, Do c.S j m * g j m ^ 2 := by ring
      _ ≤ 4 / c.b ^ 2 * (32 * (R + 1)) * ∑ j ∈ range J, Do c.S j m * g j m ^ 2 := by gcongr
      _ = 128 * (R + 1) / c.b ^ 2 * ∑ j ∈ range J, Do c.S j m * g j m ^ 2 := by ring
      _ ≤ _ := by gcongr; norm_num
  refine (sum_le_sum col).trans ?_
  rw [← mul_sum]
  have tot : ∑ m ∈ range (LL c.S), ∑ j ∈ range J, Do c.S j m * g j m ^ 2 ≤ forceD c w := by
    rw [sum_comm, ← sum_product']
    unfold forceD
    have : ∀ p ∈ range J ×ˢ range (LL c.S), Do c.S p.1 p.2 * g p.1 p.2 ^ 2 ≤
        if p ∈ cls c then Do c.S p.1 p.2 * czZ c w p.1 p.2 ^ 2 else 0 := by
      rintro ⟨j, m⟩ _
      simp only [g]
      split_ifs
      · rw [sq_abs]
      · norm_num
    refine (sum_le_sum this).trans ?_
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.1 hp).2) fun p _ _ =>
      mul_nonneg (Do_pos _ _ _).le (sq_nonneg _)
  calc _ ≤ 256 * (R + 1) / c.b ^ 2 * forceD c w := by gcongr
    _ = _ := by ring

/-- **The edges of the cut row.** -/
lemma row_sum (hΓ : 1 ≤ Γ) (h : Far D Γ R c J) (hw : OnNds c w) (hH : Cor c w J H) :
    ∑ m ∈ range (LL c.S), rwt (cK c) m * (w J (m + 1) - w J m) ^ 2 ≤
      512 * (R + 1) * (forceD c w / c.b ^ 2) + 102 * rC D Γ R ^ 2 * H ^ 2 := by
  have hK := cK_pos c
  have hK1 : 1 ≤ cK c := by unfold cK; omega
  have hK0 : (0 : ℝ) < cK c := by linarith
  have hLK : LL c.S ≤ cK c := by unfold LL cK; omega
  set C := rC D Γ R
  set A : ℕ → ℝ := fun m => pf (cK c) (3 / 8) m
  set B : ℕ → ℝ := fun m => pf (cK c) (1 / 8) m
  have pt : ∀ m ∈ range (LL c.S), rwt (cK c) m * (w J (m + 1) - w J m) ^ 2 ≤ 2 * (rwt (cK c) m * Fo c w J m ^ 2) +
      6 * C ^ 2 * H ^ 2 * (2 * (√(cK c : ℝ) * √((m : ℝ) + 1) * A m ^ 2) +
        2 * ((((LL c.S - 1 - m : ℕ) : ℝ) + 1) * B (LL c.S - 1 - m) ^ 2) + 1 / cK c) := by
    intro m hm
    rw [mem_range] at hm
    obtain ⟨r0, r1, r2⟩ := rwt_facts (K := cK c) (m := m) (by omega)
    have h1 := sq_abs_le (row_diff hΓ h hw hH hm)
    set m' := LL c.S - 1 - m
    have hm'1 : (cK c : ℝ) - m ≤ 2 * ((m' : ℝ) + 1) := by
      have : cK c ≤ 2 * (m' + 1) + m := by simp only [m']; unfold LL cK at *; omega
      have : (cK c : ℝ) ≤ 2 * (m' + 1) + m := by exact_mod_cast this
      linarith
    have h2 : (Fo c w J m + C * H * (A m + B m' + 1 / cK c)) ^ 2 ≤
        2 * Fo c w J m ^ 2 + 6 * C ^ 2 * H ^ 2 * (A m ^ 2 + B m' ^ 2 + (1 / cK c) ^ 2) := by
      have t1 : (A m + B m' + 1 / cK c) ^ 2 ≤ 3 * (A m ^ 2 + B m' ^ 2 + (1 / cK c) ^ 2) := by
        nlinarith [sq_nonneg (A m - B m'), sq_nonneg (A m - 1 / cK c), sq_nonneg (B m' - 1 / cK c)]
      have t2 := mul_le_mul_of_nonneg_left t1 (sq_nonneg (C * H))
      nlinarith [sq_nonneg (Fo c w J m - C * H * (A m + B m' + 1 / cK c))]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) r0
    refine h3.trans ?_
    have s1 := mul_le_mul_of_nonneg_right r1 (sq_nonneg (A m))
    have s2 := mul_le_mul_of_nonneg_right (r2.trans hm'1) (sq_nonneg (B m'))
    have s3 : rwt (cK c) m * (1 / cK c) ^ 2 ≤ 1 / cK c := by
      calc _ ≤ (cK c : ℝ) * (1 / cK c) ^ 2 :=
            mul_le_mul_of_nonneg_right (r2.trans (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])) (sq_nonneg _)
        _ = _ := by field_simp
    have s4 : rwt (cK c) m * (A m ^ 2 + B m' ^ 2 + (1 / cK c) ^ 2) ≤ 2 * (√(cK c : ℝ) * √((m : ℝ) + 1) * A m ^ 2) +
        2 * (((m' : ℝ) + 1) * B m' ^ 2) + 1 / cK c := by
      rw [mul_add, mul_add]; linarith
    have s5 := mul_le_mul_of_nonneg_left s4 (by positivity : 0 ≤ 6 * C ^ 2 * H ^ 2)
    calc _ = 2 * (rwt (cK c) m * Fo c w J m ^ 2) +
          6 * C ^ 2 * H ^ 2 * (rwt (cK c) m * (A m ^ 2 + B m' ^ 2 + (1 / cK c) ^ 2)) := by ring
      _ ≤ _ := by linarith
  refine (sum_le_sum pt).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_range_reflect (fun x : ℕ => ((x : ℝ) + 1) * B x ^ 2) (LL c.S), sum_const, card_range, nsmul_eq_mul]
  have f1 := row_force (w := w) h
  have f2 : ∑ x ∈ range (LL c.S), √(cK c : ℝ) * √((x : ℝ) + 1) * A x ^ 2 ≤ 4 := corner_row hK1 hLK
  have f3 : ∑ x ∈ range (LL c.S), ((x : ℝ) + 1) * B x ^ 2 ≤ 4 := wall_row hK1 hLK
  have f4 : (LL c.S : ℝ) * (1 / cK c) ≤ 1 := by
    rw [mul_one_div, div_le_one hK0]; exact_mod_cast hLK
  have f5 := mul_le_mul_of_nonneg_left (show 2 * ∑ x ∈ range (LL c.S), √(cK c : ℝ) * √((x : ℝ) + 1) * A x ^ 2 +
    2 * ∑ x ∈ range (LL c.S), ((x : ℝ) + 1) * B x ^ 2 + (LL c.S : ℝ) * (1 / cK c) ≤ 17 by linarith)
    (by positivity : 0 ≤ 6 * C ^ 2 * H ^ 2)
  linarith

end

end SquareRootGrowth.Diam

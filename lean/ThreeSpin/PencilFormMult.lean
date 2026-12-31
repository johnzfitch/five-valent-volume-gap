/-
Helpers for `ThreeSpin.PencilForm`: operators given block by block, `∑ c(γ', γ) P_γ' X P_γ`, and the norm of
the multipliers that keep only the links between neighbouring blocks. Theorem 7.1, the bound (21).
-/
import ThreeSpin.PencilFormBlock

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ}

variable (a) in
/-- The blocks that can occur. -/
abbrev nB : ℕ := a 0 + a 1 + a 2 + 1

variable (M) in
/-- `∑ c(γ', γ) P_γ' X P_γ`. -/
noncomputable def mul (X : Module.End ℂ (E a)) (c : ℕ → ℕ → ℂ) : Module.End ℂ (E a) :=
  ∑ γ' ∈ range (nB a), ∑ γ ∈ range (nB a), c γ' γ • (pr a M γ' ∘ₗ X ∘ₗ pr a M γ)

variable (a M) in
/-- `∑ s(γ) P_γ`. -/
noncomputable def dg (s : ℕ → ℂ) : Module.End ℂ (E a) := ∑ γ ∈ range (nB a), s γ • pr a M γ

lemma lt_nB {γ : ℕ} {v : E a} (hv : v ∈ W a M γ) (h0 : v ≠ 0) : γ ∈ range (nB a) := by
  by_contra h
  rw [W_large (by simp [nB] at h; omega)] at hv
  exact h0 (by simpa using hv)

lemma W_le {γ : ℕ} {v : E a} (hv : v ∈ W a M γ) : v ∈ V a M := (mem_W.1 hv).1

lemma mul_mem (X : Module.End ℂ (E a)) (c : ℕ → ℕ → ℂ) (v : E a) : mul M X c v ∈ V a M := by
  simp only [mul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  exact Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (W_le (pr_mem _ _))

lemma dg_mem (s : ℕ → ℂ) (v : E a) : dg a M s v ∈ V a M := by
  simp only [dg, LinearMap.sum_apply, LinearMap.smul_apply]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (W_le (pr_mem _ _))

lemma dg_block (s : ℕ → ℂ) {γ : ℕ} {v : E a} (hv : v ∈ W a M γ) : dg a M s v = s γ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  simp only [dg, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [sum_eq_single_of_mem γ (lt_nB hv h0) fun γ' _ h => by rw [pr_other h hv, smul_zero], pr_self hv]

lemma inner_dg (s : ℕ → ℂ) {γ : ℕ} {x : E a} (hx : x ∈ W a M γ) (y : E a) :
    inner ℂ x (dg a M s y) = s γ * inner ℂ x y := by
  by_cases h0 : x = 0
  · simp [h0]
  simp only [dg, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
  rw [sum_eq_single_of_mem γ (lt_nB hx h0) fun γ' _ h => by
    rw [← pr_symm, pr_other h hx, inner_zero_left, mul_zero], inner_pr hx]

lemma inner_mul (X : Module.End ℂ (E a)) (c : ℕ → ℕ → ℂ) {γ γ' : ℕ} {x v : E a} (hx : x ∈ W a M γ')
    (hv : v ∈ W a M γ) : inner ℂ x (mul M X c v) = c γ' γ * inner ℂ x (X v) := by
  by_cases h0 : x = 0
  · simp [h0]
  by_cases h1 : v = 0
  · simp [h1]
  simp only [mul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, inner_sum,
    inner_smul_right]
  rw [sum_eq_single_of_mem γ' (lt_nB hx h0) fun δ _ h => sum_eq_zero fun δ' _ => by
      rw [← pr_symm, pr_other h hx, inner_zero_left, mul_zero],
    sum_eq_single_of_mem γ (lt_nB hv h1) fun δ _ h => by
      rw [pr_other h hv, map_zero, map_zero, inner_zero_right, mul_zero], inner_pr hx, pr_self hv]

lemma ext_V {y z : E a} (hy : y ∈ V a M) (hz : z ∈ V a M)
    (h : ∀ γ, ∀ x ∈ W a M γ, inner ℂ x y = inner ℂ x z) : y = z := by
  have hd : y - z ∈ V a M := (V a M).sub_mem hy hz
  have key : ∀ x ∈ V a M, inner ℂ x (y - z) = 0 := by
    intro x hx
    rw [← iSup_W] at hx
    refine Submodule.iSup_induction _ (motive := fun x => inner ℂ x (y - z) = 0) hx (fun γ x hx => ?_) ?_ ?_
    · rw [inner_sub_right, h γ x hx, sub_self]
    · exact inner_zero_left _
    · intro x x' h1 h2; rw [inner_add_left, h1, h2, add_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (key _ hd))

/-- Two operators agree on the weight space if they agree between the blocks. -/
lemma ext_blocks {f g : Module.End ℂ (E a)} (hf : ∀ v ∈ V a M, f v ∈ V a M) (hg : ∀ v ∈ V a M, g v ∈ V a M)
    (h : ∀ γ γ', ∀ v ∈ W a M γ, ∀ x ∈ W a M γ', inner ℂ x (f v) = inner ℂ x (g v)) {v : E a}
    (hv : v ∈ V a M) : f v = g v := by
  rw [← iSup_W] at hv
  refine Submodule.iSup_induction _ (motive := fun v => f v = g v) hv (fun γ x hx => ?_) ?_ ?_
  · exact ext_V (hf _ (W_le hx)) (hg _ (W_le hx)) fun γ' y hy => h γ γ' x hx y hy
  · rw [map_zero, map_zero]
  · intro x y h1 h2; rw [map_add, map_add, h1, h2]

lemma mul_symm (X : Module.End ℂ (E a)) (hX : ∀ x y, inner ℂ (X x) y = inner ℂ x (X y)) {c : ℕ → ℕ → ℂ}
    (hc : ∀ γ γ', (starRingEnd ℂ) (c γ γ') = c γ' γ) (x y : E a) :
    inner ℂ (mul M X c x) y = inner ℂ x (mul M X c y) := by
  simp only [mul, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, inner_sum, sum_inner,
    inner_smul_right, inner_smul_left, hc, pr_symm, hX]
  exact sum_comm

lemma norm_dg {s : ℕ → ℝ} (hs : ∀ γ, s γ * s γ = 1) {v : E a} (hv : v ∈ V a M) :
    ‖dg a M (fun γ => (s γ : ℂ)) v‖ = ‖v‖ := by
  have h1 : ∀ x y, inner ℂ (dg a M (fun γ => (s γ : ℂ)) x) y = inner ℂ x (dg a M (fun γ => (s γ : ℂ)) y) := by
    intro x y
    simp only [dg, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, sum_inner, inner_smul_right,
      inner_smul_left, Complex.conj_ofReal, pr_symm]
  have h2 : dg a M (fun γ => (s γ : ℂ)) (dg a M (fun γ => (s γ : ℂ)) v) = v := by
    refine ext_V (dg_mem _ _) hv fun γ x hx => ?_
    rw [inner_dg _ hx, inner_dg _ hx, ← mul_assoc, ← Complex.ofReal_mul, hs, Complex.ofReal_one, one_mul]
  have h3 : inner ℂ (dg a M (fun γ => (s γ : ℂ)) v) (dg a M (fun γ => (s γ : ℂ)) v) = inner ℂ v v := by
    rw [h1, h2]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h3
  have h4 : ‖dg a M (fun γ => (s γ : ℂ)) v‖ ^ 2 = ‖v‖ ^ 2 := by
    have : ((‖dg a M (fun γ => (s γ : ℂ)) v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; exact h3
    exact Complex.ofReal_injective this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h4

/-- The multiplier with the factor `θ γ` on the link between `γ` and `γ + 2`. -/
noncomputable def lc (θ : ℕ → ℝ) (γ' γ : ℕ) : ℂ :=
  if γ' = γ + 2 then (θ γ : ℂ) else if γ = γ' + 2 then (θ γ' : ℂ) else 0

/-- Signs with prescribed products on the links. -/
def sg (ε : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => ε n * sg ε n

lemma sg_sq {ε : ℕ → ℝ} (hε : ∀ n, ε n * ε n = 1) (n : ℕ) : sg ε n * sg ε n = 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sg]
  | one => simp [sg]
  | more n h1 _ =>
    rw [sg]; linear_combination (sg ε n * sg ε n) * hε n + h1

lemma mul_affine (θ θ' : ℕ → ℝ) (t t' : ℝ) (v : E a) : mul M (op (uT a 2)) (lc fun n => t * θ n + t' * θ' n) v =
    (t : ℂ) • mul M (op (uT a 2)) (lc θ) v + (t' : ℂ) • mul M (op (uT a 2)) (lc θ') v := by
  have e : ∀ γ' γ, lc (fun n => t * θ n + t' * θ' n) γ' γ = t * lc θ γ' γ + t' * lc θ' γ' γ := by
    intro γ' γ
    unfold lc
    split_ifs <;> push_cast <;> ring
  simp only [mul, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum, ← sum_add_distrib, e]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by module

/-- The bound for signs. -/
lemma norm_mul_sign {ε : ℕ → ℝ} (hε : ∀ n, ε n * ε n = 1) {u : ℝ}
    (hu : ∀ w ∈ V a M, ‖op (uT a 2) w‖ ≤ u * ‖w‖) {v : E a} (hv : v ∈ V a M) :
    ‖mul M (op (uT a 2)) (lc ε) v‖ ≤ u * ‖v‖ := by
  set D : (ℕ → ℝ) → Module.End ℂ (E a) := fun s => dg a M fun γ => (s γ : ℂ) with hD
  have hε' : ∀ n, (-ε n) * (-ε n) = 1 := fun n => by rw [neg_mul_neg, hε]
  set s := sg ε
  set s' := sg fun n => -ε n
  have e : mul M (op (uT a 2)) (lc ε) v =
      ((1 / 2 : ℂ) • (D s ∘ₗ (op (uT a 2) : Module.End ℂ (E a)) ∘ₗ D s -
        D s' ∘ₗ (op (uT a 2) : Module.End ℂ (E a)) ∘ₗ D s')) v := by
    refine ext_blocks (fun v _ => mul_mem _ _ _) (fun v _ => ?_) (fun γ γ' v hv x hx => ?_) hv
    · exact (V a M).smul_mem _ ((V a M).sub_mem (dg_mem _ _) (dg_mem _ _))
    rw [inner_mul _ _ hx hv, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, inner_smul_right, inner_sub_right]
    simp only [hD]
    rw [inner_dg _ hx, inner_dg _ hx, dg_block _ hv, dg_block _ hv, map_smul, map_smul, inner_smul_right,
      inner_smul_right]
    by_cases c0 : γ = γ'
    · subst c0
      have h1 : ((s γ : ℝ) : ℂ) * s γ = 1 := by exact_mod_cast sg_sq hε γ
      have h2 : ((s' γ : ℝ) : ℂ) * s' γ = 1 := by exact_mod_cast sg_sq hε' γ
      rw [lc, ite_eq_right (by omega), ite_eq_right (by omega)]
      linear_combination (-(1 / 2) * inner ℂ x (op (uT a 2) v)) * h1 +
        (1 / 2) * inner ℂ x (op (uT a 2) v) * h2
    by_cases c1 : γ' = γ + 2
    · subst c1
      have h1 : ((s (γ + 2) : ℝ) : ℂ) * s γ = ε γ := by
        have : s (γ + 2) * s γ = ε γ := by
          change ε γ * sg ε γ * sg ε γ = _; rw [mul_assoc, sg_sq hε, mul_one]
        exact_mod_cast this
      have h2 : ((s' (γ + 2) : ℝ) : ℂ) * s' γ = -ε γ := by
        have : s' (γ + 2) * s' γ = -ε γ := by
          change -ε γ * sg _ γ * sg _ γ = _; rw [mul_assoc, sg_sq hε', mul_one]
        exact_mod_cast this
      rw [lc, ite_eq_left rfl]
      linear_combination (-(1 / 2) * inner ℂ x (op (uT a 2) v)) * h1 +
        (1 / 2) * inner ℂ x (op (uT a 2) v) * h2
    by_cases c2 : γ = γ' + 2
    · subst c2
      have h1 : ((s (γ' + 2) : ℝ) : ℂ) * s γ' = ε γ' := by
        have : s (γ' + 2) * s γ' = ε γ' := by
          change ε γ' * sg ε γ' * sg ε γ' = _; rw [mul_assoc, sg_sq hε, mul_one]
        exact_mod_cast this
      have h2 : ((s' (γ' + 2) : ℝ) : ℂ) * s' γ' = -ε γ' := by
        have : s' (γ' + 2) * s' γ' = -ε γ' := by
          change -ε γ' * sg _ γ' * sg _ γ' = _; rw [mul_assoc, sg_sq hε', mul_one]
        exact_mod_cast this
      rw [lc, ite_eq_right (by omega), ite_eq_left rfl]
      linear_combination (-(1 / 2) * inner ℂ x (op (uT a 2) v)) * h1 +
        (1 / 2) * inner ℂ x (op (uT a 2) v) * h2
    · rw [U_select hv hx c0 c2 c1]; simp
  have hb : ∀ {s : ℕ → ℝ}, (∀ n, s n * s n = 1) → ‖D s (op (uT a 2) (D s v))‖ ≤ u * ‖v‖ := by
    intro s hs
    rw [hD]
    dsimp only
    rw [norm_dg hs (U_mem (dg_mem _ _))]
    exact (hu _ (dg_mem _ _)).trans (by rw [norm_dg hs hv])
  rw [e, LinearMap.smul_apply, LinearMap.sub_apply, norm_smul]
  have h1 := hb (sg_sq hε)
  have h2 := hb (sg_sq hε')
  have h3 := norm_sub_le (D s (op (uT a 2) (D s v))) (D s' (op (uT a 2) (D s' v)))
  have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [h4]
  change 1 / 2 * ‖D s (op (uT a 2) (D s v)) - D s' (op (uT a 2) (D s' v))‖ ≤ _
  linarith

/-- **The multiplier bound.** -/
theorem norm_mul_le {δ : ℝ} (hδ : 0 ≤ δ) {u : ℝ} (hu : ∀ w ∈ V a M, ‖op (uT a 2) w‖ ≤ u * ‖w‖)
    {v : E a} (hv : v ∈ V a M) (θ : ℕ → ℝ) (hθ : ∀ n, |θ n| ≤ δ) :
    ‖mul M (op (uT a 2)) (lc θ) v‖ ≤ δ * (u * ‖v‖) := by
  -- reduction to finitely many links
  have key : ∀ (F : Finset ℕ) (θ : ℕ → ℝ), (∀ n, |θ n| ≤ 1) → (∀ n ∉ F, θ n * θ n = 1) →
      ‖mul M (op (uT a 2)) (lc θ) v‖ ≤ u * ‖v‖ := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact fun θ _ h => norm_mul_sign (fun n => h n (by simp)) hu hv
    | insert m F hm ih =>
      intro θ h1 h2
      have hup : ∀ t : ℝ, t * t = 1 → ‖mul M (op (uT a 2)) (lc (Function.update θ m t)) v‖ ≤ u * ‖v‖ := by
        intro t ht
        have ht' : |t| = 1 := by
          have : |t| * |t| = 1 := by rw [abs_mul_abs_self, ht]
          nlinarith [abs_nonneg t]
        refine ih _ (fun n => ?_) fun n hn => ?_
        · by_cases h : n = m
          · subst h; rw [Function.update_self, ht']
          · rw [Function.update_of_ne h]; exact h1 n
        · by_cases h : n = m
          · subst h; rw [Function.update_self, ht]
          · rw [Function.update_of_ne h]
            exact h2 n (by simp [h, hn])
      have e : θ = fun n => (1 + θ m) / 2 * Function.update θ m 1 n +
          (1 - θ m) / 2 * Function.update θ m (-1) n := by
        ext n
        by_cases h : n = m
        · subst h; rw [Function.update_self, Function.update_self]; ring
        · rw [Function.update_of_ne h, Function.update_of_ne h]; ring
      have hm1 := abs_le.1 (h1 m)
      rw [e, mul_affine]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      have k1 := mul_le_mul_of_nonneg_left (hup 1 (by norm_num)) (by linarith : 0 ≤ (1 + θ m) / 2)
      have k2 := mul_le_mul_of_nonneg_left (hup (-1) (by norm_num)) (by linarith : 0 ≤ (1 - θ m) / 2)
      calc _ ≤ _ := add_le_add k1 k2
        _ = u * ‖v‖ := by ring
  rcases hδ.eq_or_lt with h0 | h0
  · have : θ = fun n => (0 : ℝ) * θ n + 0 * θ n := by
      ext n
      have := hθ n
      rw [← h0, abs_nonpos_iff] at this
      rw [this]; ring
    rw [this, mul_affine, ← h0]; simp
  -- outside the blocks that occur the factor is irrelevant
  set θ' : ℕ → ℝ := fun n => if n < nB a then θ n / δ else 1 with hθ'
  have h1 : ‖mul M (op (uT a 2)) (lc θ') v‖ ≤ u * ‖v‖ := by
    refine key (range (nB a)) θ' (fun n => ?_) fun n hn => ?_
    · simp only [hθ']
      split_ifs
      · rw [abs_div, abs_of_pos h0]; exact (div_le_one h0).2 (hθ n)
      · simp
    · simp only [hθ']
      rw [ite_eq_right (by simpa using hn)]; norm_num
  have h2 : mul M (op (uT a 2)) (lc θ) v = (δ : ℂ) • mul M (op (uT a 2)) (lc θ') v := by
    simp only [mul, LinearMap.sum_apply, LinearMap.smul_apply, smul_sum]
    refine sum_congr rfl fun γ' h1 => sum_congr rfl fun γ h2 => ?_
    rw [smul_smul]
    congr 1
    rw [mem_range] at h1 h2
    have hd : ∀ n < nB a, ((θ n : ℝ) : ℂ) = δ * θ' n := by
      intro n hn
      simp only [hθ']
      rw [ite_eq_left hn, ← Complex.ofReal_mul, mul_div_cancel₀ _ h0.ne']
    unfold lc
    split_ifs
    · exact hd _ h2
    · exact hd _ h1
    · simp
  rw [h2, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  exact mul_le_mul_of_nonneg_left h1 h0.le

end PForm

end ThreeSpin

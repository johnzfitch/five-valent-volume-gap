/-
Helpers for `ThreeSpin.PencilForm`: Theorem 7.1. The operator `ℒ(H) = H U_z + N` on the blocks, the
pencil `A + μ B = (ℒ + 2 μ) B / 2`, the similarity with the symmetric form, and the spectrum.
-/
import ThreeSpin.PencilFormMult

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux

local notation "op" => toEuclideanLin

variable (a : Fin 3 → ℕ)

/-- `N = K - [G², U_z] / 2`. -/
noncomputable def nM : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  tripleProduct a 0 1 2 - (1 / 2 : ℂ) • (sq a * uT a 2 - uT a 2 * sq a)

/-- `ℒ(H) = H U_z + N`. -/
noncomputable def lM (H : ℂ) : Matrix (SpinIndex a) (SpinIndex a) ℂ := H • uT a 2 + nM a

variable {a} {M : ℤ}

lemma lM_apply (H : ℂ) (v : E a) : op (lM a H) v = H • op (uT a 2) v + (op (tripleProduct a 0 1 2) v -
    (1 / 2 : ℂ) • (op (sq a) (op (uT a 2) v) - op (uT a 2) (op (sq a) v))) := by
  simp only [lM, nM, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, op_mul]

lemma lM_mem (H : ℂ) {v : E a} (hv : v ∈ V a M) : op (lM a H) v ∈ V a M := by
  rw [lM_apply]
  exact (V a M).add_mem ((V a M).smul_mem _ (U_mem hv)) ((V a M).sub_mem (K_mem hv)
    ((V a M).smul_mem _ ((V a M).sub_mem (sq_mem (U_mem hv)) (U_mem (sq_mem hv)))))

/-- `ℒ(H) = (H + M/2 - 1) U_z + U₊ G₋` on the weight `M/2`. -/
lemma lM_ladder (H : ℂ) {v : E a} (hv : v ∈ V a M) : op (lM a H) v =
    (H + (M : ℂ) / 2 - 1) • op (uT a 2) v + op (jPlus (uT a)) (op (jMinus (gT a)) v) := by
  rw [lM, nM, nForm_three]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, op_mul, mem_V.1 hv]
  module

/-- The factors of the links of `ℒ`. -/
noncomputable def lco (H : ℂ) (γ' γ : ℕ) : ℂ :=
  if γ' = γ then H else if γ' = γ + 2 then H - (γ' : ℂ) / 2 else if γ = γ' + 2 then H + (γ : ℂ) / 2 else 0

lemma sq_left {γ' : ℕ} {w : E a} (hw : w ∈ W a M γ') (x : E a) :
    inner ℂ w (op (sq a) x) = ((γ' : ℂ) / 2) * ((γ' : ℂ) / 2 + 1) * inner ℂ w x := by
  rw [← op_adj' sq_herm, (mem_W.1 hw).2, inner_smul_left]
  congr 1
  have : ((γ' : ℂ) / 2) * ((γ' : ℂ) / 2 + 1) = (((γ' : ℝ) / 2 * ((γ' : ℝ) / 2 + 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.conj_ofReal]

/-- The matrix elements of `ℒ` between the blocks. -/
lemma inner_lM (H : ℂ) {γ γ' : ℕ} {v w : E a} (hv : v ∈ W a M γ) (hw : w ∈ W a M γ') :
    inner ℂ w (op (lM a H) v) = lco H γ' γ * inner ℂ w (op (uT a 2) v) +
      if γ' = γ then inner ℂ w (op (tripleProduct a 0 1 2) v) else 0 := by
  rw [lM_apply, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_right,
    sq_left hw, (mem_W.1 hv).2, map_smul, inner_smul_right]
  unfold lco
  by_cases h0 : γ' = γ
  · subst h0; rw [ite_eq_left rfl, ite_eq_left rfl]; ring
  have hK : inner ℂ w (op (tripleProduct a 0 1 2) v) = 0 := W_orth h0 hw (K_block hv)
  rw [ite_eq_right h0, ite_eq_right h0, hK]
  by_cases h1 : γ' = γ + 2
  · subst h1; rw [ite_eq_left rfl]; push_cast; ring
  by_cases h2 : γ = γ' + 2
  · subst h2; rw [ite_eq_right h1, ite_eq_left rfl]; push_cast; ring
  · rw [U_select hv hw (Ne.symm h0) h2 h1]; ring

/-- The symmetric factors. -/
noncomputable def hco (H : ℝ) (γ' γ : ℕ) : ℂ :=
  if γ' = γ then (H : ℂ) else if γ' = γ + 2 ∨ γ = γ' + 2 then
    ((√(H ^ 2 - ((max γ γ' : ℕ) / 2 : ℝ) ^ 2) : ℝ) : ℂ) else 0

lemma hco_symm (H : ℝ) (γ γ' : ℕ) : (starRingEnd ℂ) (hco H γ γ') = hco H γ' γ := by
  unfold hco
  rw [max_comm γ' γ]
  split_ifs <;> first | omega | simp [Complex.conj_ofReal]

variable (a M) in
/-- The symmetric form of the pencil, as an operator. -/
noncomputable def hOp (H : ℝ) : Module.End ℂ (E a) := mul M (op (uT a 2)) (hco H) +
  mul M (op (tripleProduct a 0 1 2)) fun γ' γ => if γ' = γ then 1 else 0

lemma U_symm (x y : E a) : inner ℂ (op (uT a 2) x) y = inner ℂ x (op (uT a 2) y) :=
  op_adj' (uT_herm a 2) x y

lemma hOp_symm (H : ℝ) (x y : E a) : inner ℂ (hOp a M H x) y = inner ℂ x (hOp a M H y) := by
  rw [hOp, LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right,
    mul_symm _ U_symm (hco_symm H), mul_symm _ (op_adj' K_herm)]
  intro γ γ'
  by_cases h : γ = γ'
  · simp [h]
  · simp [h, Ne.symm h]

lemma hOp_mem (H : ℝ) (v : E a) : hOp a M H v ∈ V a M := (V a M).add_mem (mul_mem _ _ _) (mul_mem _ _ _)

lemma inner_hOp (H : ℝ) {γ γ' : ℕ} {v w : E a} (hv : v ∈ W a M γ) (hw : w ∈ W a M γ') :
    inner ℂ w (hOp a M H v) = hco H γ' γ * inner ℂ w (op (uT a 2) v) +
      if γ' = γ then inner ℂ w (op (tripleProduct a 0 1 2) v) else 0 := by
  rw [hOp, LinearMap.add_apply, inner_add_right, inner_mul _ _ hw hv, inner_mul _ _ hw hv, ite_mul, one_mul,
    zero_mul]

/-! ### The blocks of the pencil -/

variable (a M) in
/-- The blocks `γ ≤ Γ`. -/
noncomputable def PB (Γ : ℤ) : Submodule ℂ (E a) := ⨆ γ : ℕ, ⨆ _ : (γ : ℤ) ≤ Γ, W a M γ

lemma W_le_PB {Γ : ℤ} {γ : ℕ} (h : (γ : ℤ) ≤ Γ) : W a M γ ≤ PB a M Γ :=
  le_iSup₂_of_le (f := fun (γ : ℕ) (_ : (γ : ℤ) ≤ Γ) => W a M γ) γ h le_rfl

lemma PB_le {Γ : ℤ} : PB a M Γ ≤ V a M := iSup₂_le fun _ _ => inf_le_left

lemma PB_induction {Γ : ℤ} {p : E a → Prop} (h : ∀ γ : ℕ, (γ : ℤ) ≤ Γ → ∀ v ∈ W a M γ, p v) (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) {v : E a} (hv : v ∈ PB a M Γ) : p v := by
  refine Submodule.iSup_induction _ (motive := p) hv (fun γ x hx => ?_) h0 hadd
  by_cases hγ : (γ : ℤ) ≤ Γ
  · rw [iSup_pos hγ] at hx; exact h γ hγ x hx
  · rw [iSup_neg hγ, Submodule.mem_bot] at hx; rw [hx]; exact h0

/-- A vector of the weight space without components in the higher blocks. -/
lemma mem_PB {Γ : ℤ} {v : E a} (hv : v ∈ V a M)
    (h : ∀ γ : ℕ, Γ < γ → ∀ w ∈ W a M γ, inner ℂ w v = 0) : v ∈ PB a M Γ := by
  rw [← sum_pr hv]
  refine Submodule.sum_mem _ fun γ _ => ?_
  by_cases hγ : (γ : ℤ) ≤ Γ
  · exact W_le_PB hγ (pr_mem _ _)
  · have : pr a M γ v = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ), inner_pr (pr_mem _ _)]
      exact h γ (not_le.1 hγ) _ (pr_mem _ _)
    rw [this]; exact Submodule.zero_mem _

lemma dg_PB {Γ : ℤ} (s : ℕ → ℂ) {v : E a} (hv : v ∈ PB a M Γ) : dg a M s v ∈ PB a M Γ :=
  PB_induction (p := fun v => dg a M s v ∈ PB a M Γ)
    (fun γ h v hv => by rw [dg_block _ hv]; exact Submodule.smul_mem _ _ (W_le_PB h hv))
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2) hv

lemma dg_inv {Γ : ℤ} {s t : ℕ → ℂ} (hs : ∀ γ : ℕ, (γ : ℤ) ≤ Γ → s γ * t γ = 1) {v : E a} (hv : v ∈ PB a M Γ) :
    dg a M s (dg a M t v) = v :=
  PB_induction (p := fun v => dg a M s (dg a M t v) = v)
    (fun γ h v hv => by rw [dg_block _ hv, map_smul, dg_block _ hv, smul_smul, mul_comm, hs γ h, one_smul])
    (by simp) (fun x y h1 h2 => by rw [map_add, map_add, h1, h2]) hv

/-- The symmetric form preserves the blocks `γ ≤ 2 H - 2`, if `2 H` has the parity of the blocks. -/
lemma hOp_PB {H : ℝ} {Γ : ℤ} (hH : 2 * H = Γ + 2) (hΓ : (Γ - M) % 2 = 0) {v : E a} (hv : v ∈ PB a M Γ) :
    hOp a M H v ∈ PB a M Γ := by
  refine PB_induction (p := fun v => hOp a M H v ∈ PB a M Γ) (fun γ h v hv => ?_)
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun x y h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2) hv
  refine mem_PB (hOp_mem _ _) fun γ' h' w hw => ?_
  by_cases h0 : w = 0
  · rw [h0, inner_zero_left]
  obtain ⟨r, hr⟩ := W_parity hw h0
  rw [inner_hOp _ hv hw, ite_eq_right (by omega), add_zero]
  unfold hco
  rw [ite_eq_right (by omega)]
  split_ifs with h1
  · have h2 : (γ' : ℤ) = Γ + 2 := by omega
    have h3 : ((max γ γ' : ℕ) : ℝ) = 2 * H := by
      rw [max_eq_right (by omega), hH]; exact_mod_cast h2
    rw [h3]; simp
  · rw [zero_mul]

/-! ### The similarity -/

/-- The scale factors. -/
noncomputable def scl (H : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => scl H n * √((H - ((n + 2 : ℕ) : ℝ) / 2) / (H + ((n + 2 : ℕ) : ℝ) / 2))

lemma scl_pos {H : ℝ} (n : ℕ) (h : (n : ℝ) / 2 < H) : 0 < scl H n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [scl]
  | one => simp [scl]
  | more n h1 _ =>
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast at h
    rw [scl]
    refine _root_.mul_pos (h1 (by linarith)) (Real.sqrt_pos.2 (div_pos ?_ ?_)) <;> push_cast <;> linarith

lemma scl_up {H : ℝ} (n : ℕ) (h : ((n + 2 : ℕ) : ℝ) / 2 < H) : scl H n * (H - ((n + 2 : ℕ) : ℝ) / 2) =
      √(H ^ 2 - (((n + 2 : ℕ) : ℝ) / 2) ^ 2) * scl H (n + 2) ∧
    scl H (n + 2) * (H + ((n + 2 : ℕ) : ℝ) / 2) = √(H ^ 2 - (((n + 2 : ℕ) : ℝ) / 2) ^ 2) * scl H n := by
  rw [scl]
  set g := ((n + 2 : ℕ) : ℝ) / 2
  have hg : 0 ≤ g := by positivity
  have h1 : 0 < H - g := by linarith
  have h2 : 0 < H + g := by linarith
  have e1 : √(H ^ 2 - g ^ 2) = √(H - g) * √(H + g) := by
    rw [← Real.sqrt_mul h1.le]; congr 1; ring
  have p1 := Real.mul_self_sqrt h1.le
  have p2 := Real.mul_self_sqrt h2.le
  have p3 := Real.sqrt_pos.2 h2
  rw [e1, Real.sqrt_div h1.le]
  generalize √(H - g) = x at *
  generalize √(H + g) = y at *
  have hy : y * y⁻¹ = 1 := mul_inv_cancel₀ p3.ne'
  constructor
  · rw [div_eq_mul_inv]; linear_combination -(scl H n) * p1 - scl H n * x * x * hy
  · rw [div_eq_mul_inv]; linear_combination -(scl H n * x * y⁻¹) * p2 + scl H n * x * y * hy

/-- `ℒ D = D h` on the blocks of the pencil. -/
lemma similar {H : ℝ} {Γ : ℤ} (hH : 2 * H = Γ + 2) (hΓ : (Γ - M) % 2 = 0) {v : E a} (hv : v ∈ PB a M Γ) :
    op (lM a H) (dg a M (fun n => (scl H n : ℂ)) v) = dg a M (fun n => (scl H n : ℂ)) (hOp a M H v) := by
  refine PB_induction (p := fun v => op (lM a H) (dg a M (fun n => (scl H n : ℂ)) v) =
    dg a M (fun n => (scl H n : ℂ)) (hOp a M H v)) (fun γ h v hv => ?_) (by simp)
    (fun x y h1 h2 => by simp only [map_add, h1, h2]) hv
  refine ext_V (lM_mem _ (dg_mem _ _)) (dg_mem _ _) fun γ' w hw => ?_
  rw [dg_block _ hv, map_smul, inner_smul_right, inner_dg _ hw, inner_lM _ hv hw, inner_hOp _ hv hw]
  by_cases h0 : w = 0
  · rw [h0]; simp
  obtain ⟨r, hr⟩ := W_parity hw h0
  unfold lco hco
  have hlt : ∀ n : ℕ, (n : ℤ) ≤ Γ → (n : ℝ) / 2 < H := by
    intro n hn
    have : (n : ℝ) ≤ Γ := by exact_mod_cast hn
    linarith
  by_cases c0 : γ' = γ
  · subst c0; simp only [ite_true]
  simp only [c0, ite_false, add_zero]
  by_cases c1 : γ' = γ + 2
  · subst c1
    rw [ite_eq_left rfl, ite_eq_left (Or.inl rfl), max_eq_right (by omega)]
    by_cases hle : ((γ + 2 : ℕ) : ℤ) ≤ Γ
    · have := (scl_up γ (hlt _ hle)).1
      have hc : (scl H γ : ℂ) * ((H : ℂ) - ((γ + 2 : ℕ) : ℂ) / 2) =
          ((√(H ^ 2 - (((γ + 2 : ℕ) : ℝ) / 2) ^ 2) : ℝ) : ℂ) * scl H (γ + 2) := by
        have := congrArg Complex.ofReal this
        simpa only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
          Complex.ofReal_ofNat] using this
      linear_combination inner ℂ w (op (uT a 2) v) * hc
    · have h2 : ((γ + 2 : ℕ) : ℤ) = Γ + 2 := by omega
      have h3 : ((γ + 2 : ℕ) : ℝ) = 2 * H := by rw [hH]; exact_mod_cast h2
      have h4 : ((γ + 2 : ℕ) : ℂ) = 2 * (H : ℂ) := by exact_mod_cast h3
      rw [h3, h4]; simp
  by_cases c2 : γ = γ' + 2
  · subst c2
    rw [ite_eq_right c1, ite_eq_left rfl, ite_eq_left (Or.inr rfl), max_eq_left (by omega)]
    have := (scl_up γ' (hlt _ h)).2
    have hc : (scl H (γ' + 2) : ℂ) * ((H : ℂ) + ((γ' + 2 : ℕ) : ℂ) / 2) =
        ((√(H ^ 2 - (((γ' + 2 : ℕ) : ℝ) / 2) ^ 2) : ℝ) : ℂ) * scl H γ' := by
      have := congrArg Complex.ofReal this
      simpa only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_ofNat] using this
    linear_combination inner ℂ w (op (uT a 2) v) * hc
  · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right (by tauto)]; ring

/-- The eigenspaces of the symmetric form and of `ℒ`. -/
lemma finrank_similar {H : ℝ} {Γ : ℤ} (hH : 2 * H = Γ + 2) (hΓ : (Γ - M) % 2 = 0) (ν : ℂ) :
    finrank ℂ ↥(PB a M Γ ⊓ LinearMap.ker (hOp a M H - ν • LinearMap.id)) =
      finrank ℂ ↥(PB a M Γ ⊓ LinearMap.ker (op (lM a H) - ν • LinearMap.id)) := by
  set D : Module.End ℂ (E a) := dg a M fun n => (scl H n : ℂ) with hD
  set D' : Module.End ℂ (E a) := dg a M fun n => ((scl H n : ℂ))⁻¹ with hD'
  have hne : ∀ γ : ℕ, (γ : ℤ) ≤ Γ → (scl H γ : ℂ) ≠ 0 := by
    intro γ hγ
    have : (γ : ℝ) ≤ Γ := by exact_mod_cast hγ
    exact_mod_cast (scl_pos γ (by linarith)).ne'
  have i1 : ∀ v ∈ PB a M Γ, D (D' v) = v := fun v => dg_inv fun γ h => mul_inv_cancel₀ (hne γ h)
  have i2 : ∀ v ∈ PB a M Γ, D' (D v) = v := fun v => dg_inv fun γ h => inv_mul_cancel₀ (hne γ h)
  have m1 : ∀ v ∈ PB a M Γ ⊓ LinearMap.ker (hOp a M H - ν • LinearMap.id),
      D v ∈ PB a M Γ ⊓ LinearMap.ker (op (lM a H) - ν • LinearMap.id) := by
    rintro v ⟨h1, h2⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
    refine ⟨dg_PB _ h1, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, similar hH hΓ h1, h2]
    simp [hD]
  have m2 : ∀ v ∈ PB a M Γ ⊓ LinearMap.ker (op (lM a H) - ν • LinearMap.id),
      D' v ∈ PB a M Γ ⊓ LinearMap.ker (hOp a M H - ν • LinearMap.id) := by
    rintro v ⟨h1, h2⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h2
    have h3 : D' v ∈ PB a M Γ := dg_PB _ h1
    refine ⟨h3, ?_⟩
    have h4 := similar hH hΓ h3
    rw [← hD, i1 v h1, h2] at h4
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, ← i2 _ (hOp_PB hH hΓ h3), ← h4]
    simp
  exact LinearEquiv.finrank_eq
    { toFun := fun v => ⟨D v.1, m1 _ v.2⟩
      map_add' := fun x y => Subtype.ext (map_add D _ _)
      map_smul' := fun c x => Subtype.ext (map_smul D _ _)
      invFun := fun v => ⟨D' v.1, m2 _ v.2⟩
      left_inv := fun v => Subtype.ext (i2 _ v.2.1)
      right_inv := fun v => Subtype.ext (i1 _ v.2.1) }

end PForm

end ThreeSpin

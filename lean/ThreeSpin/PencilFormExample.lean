/-
Helpers for `ThreeSpin.PencilForm`: the two examples, `(B, C, A) = (1, 1, 1/2)` (the rank of `ℒ(5/2)`) and
`(1/2, 1, 1)` (the characteristic polynomial of `U_z`), by explicit matrices on the five states.
-/
import ThreeSpin.PencilFormCount

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ} {F : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (pairSite (a 0) (a 1)) ℂ}

/-- `2 U_z` on the states. -/
theorem uT_state (hF : IsFrame F) {x k m : ℤ} (hp : (x, k) ∈ pairSite (a 0) (a 1)) {u v p q : ℂ}
    (hu : u = ((x : ℂ) + k) / 2) (hv : v = ((x : ℂ) - k) / 2)
    (hp' : p = ((a 2 : ℂ) + m) / 2) (hq : q = ((a 2 : ℂ) - m) / 2) (hm : -(a 2 : ℤ) ≤ m ∧ m ≤ a 2) :
    op ((2 : ℂ) • uT a 2) (st F x k m) =
      (xl (a 0) (a 1) (x + 2) : ℂ) • st F (x + 2) k m + ((xl (a 0) (a 1) x : ℂ) * (u * v)) • st F (x - 2) k m +
      Complex.I • ((v * p) • st F x (k + 2) (m - 2) - (u * q) • st F x (k - 2) (m + 2)) := by
  have hpk := mem_pairSite.1 hp
  dsimp only at hpk
  rw [uz_kr, map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, st,
    op_kr, op_kr, op_kr, phi_cross hF.cr hp, phi_plus hF.plus (by omega), phi_minus hF.minus (by omega),
    eta_plus (by omega), eta_minus (by omega), one_mulVec, ← hu, ← hv, ← hp', ← hq]
  simp only [tens_add_left, tens_smul_left, tens_smul_right, st]
  module

lemma st_congr {x k m x' k' m' : ℤ} (h1 : x = x') (h2 : k = k') (h3 : m = m') : st F x k m = st F x' k' m' := by
  rw [h1, h2, h3]

/-- The states numbered by a list of the sites. -/
lemma st_list (hF : IsFrame F) {n : ℕ} (s : Fin n → ℤ × ℤ) (h1 : Function.Injective s)
    (h2 : sSite a M = univ.image s) : LinearIndependent ℂ (fun i => st F (s i).1 (s i).2 (M - (s i).2)) ∧
      Submodule.span ℂ (Set.range fun i => st F (s i).1 (s i).2 (M - (s i).2)) = V a M := by
  have hs : ∀ i, s i ∈ sSite a M := fun i => by rw [h2]; exact mem_image_of_mem _ (mem_univ _)
  refine ⟨(st_indep hF).comp (fun i => (⟨s i, hs i⟩ : sSite a M)) fun i j h => h1 (congrArg Subtype.val h), ?_⟩
  rw [← st_span hF]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨⟨s i, hs i⟩, rfl⟩
  · rintro ⟨⟨p, hp⟩, rfl⟩
    rw [h2] at hp
    obtain ⟨i, -, rfl⟩ := mem_image.1 hp
    exact ⟨i, rfl⟩

/-! ### The spins `1, 1, 1/2` -/

def l₁ : Fin 5 → ℤ × ℤ := ![(0, 0), (2, 0), (2, 2), (4, 0), (4, 2)]

lemma l₁_site : sSite ![2, 2, 1] 1 = univ.image l₁ := by decide +kernel
lemma l₁_inj : Function.Injective l₁ := by decide

/-- The matrix of `2ℒ(5/2)`. -/
def N₁ (x y : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, 4 * x, 0, 0, 0;
     2 * x, -2 * Complex.I, -4 * Complex.I, 20 * y, 0;
     -x, 3 * Complex.I, 2 * Complex.I, 2 * y, 12 * y;
     0, y, 0, -6 * Complex.I, -6 * Complex.I;
     0, -y, 0, 6 * Complex.I, 6 * Complex.I]

lemma N₁_rank {x y : ℂ} (hx : x ≠ 0) : (N₁ x y).rank = 3 := by
  refine le_antisymm ?_ ?_
  · have e : N₁ x y = !![0, 4 * x, 0; 2 * x, -2 * Complex.I, 0; -x, 3 * Complex.I, 12 * y; 0, y, -6 * Complex.I;
        0, -y, 6 * Complex.I] * !![1, 0, -2 * Complex.I / x, 10 * y / x, 0; 0, 1, 0, 0, 0; 0, 0, 0, 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [N₁, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
    rw [e]
    exact (rank_mul_le_left _ _).trans ((rank_le_width _))
  · refine rank_ge_of_det (N₁ x y) ![0, 1, 3] ![0, 1, 3] ?_
    rw [det_fin_three]
    simp [N₁, hx]

set_option maxHeartbeats 800000 in
theorem ex₁ : finrank ℂ ↥((V ![2, 2, 1] 1).map (op (lM ![2, 2, 1] (5 / 2)))) = 3 := by
  obtain ⟨F, hF⟩ := exists_isFrame ((![2, 2, 1] : Fin 3 → ℕ) 0) ((![2, 2, 1] : Fin 3 → ℕ) 1)
  obtain ⟨h1, h2⟩ := st_list (a := ![2, 2, 1]) (M := 1) hF l₁ l₁_inj l₁_site
  obtain ⟨x, hx⟩ : ∃ x : ℂ, x = (xl 2 2 2 : ℂ) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y = (xl 2 2 4 : ℂ) := ⟨_, rfl⟩
  have hx0 : x ≠ 0 := by rw [hx]; exact xl_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz : ∀ x k m : ℤ, ¬((x, k) ∈ pairSite 2 2 ∧ -(1 : ℤ) ≤ m ∧ m ≤ 1 ∧ (m - 1) % 2 = 0) →
      st (a := ![2, 2, 1]) F x k m = 0 := fun x k m h => st_zero h
  have key : ∀ i, op (lM ![2, 2, 1] (5 / 2)) (st (a := ![2, 2, 1]) F (l₁ i).1 (l₁ i).2 (1 - (l₁ i).2)) =
      ∑ j, ((1 / 2 : ℂ) • N₁ x y) j i • st (a := ![2, 2, 1]) F (l₁ j).1 (l₁ j).2 (1 - (l₁ j).2) := by
    have half : ∀ v w : E ![2, 2, 1], (2 : ℂ) • v = w → v = (1 / 2 : ℂ) • w := fun v w h => by
      rw [← h, smul_smul]; norm_num
    intro i
    rw [Fin.sum_univ_five]
    fin_cases i
    · refine (congrArg _ (st_congr (x' := 0) (k' := 0) (m' := 1) (by decide) (by decide) (by decide))).trans ?_
      refine (half _ _ (lM_state (a := ![2, 2, 1]) hF (5 / 2) (x := 0) (k := 0) (m := 1) (by decide) (by decide)
        (u := 0) (v := 0) (p := 1) (q := 0) (σ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))).trans ?_
      simp [l₁, N₁, ← hx]
      module
    · refine (congrArg _ (st_congr (x' := 2) (k' := 0) (m' := 1) (by decide) (by decide) (by decide))).trans ?_
      refine (half _ _ (lM_state (a := ![2, 2, 1]) hF (5 / 2) (x := 2) (k := 0) (m := 1) (by decide) (by decide)
        (u := 1) (v := 1) (p := 1) (q := 0) (σ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))).trans ?_
      simp [l₁, N₁, ← hx, ← hy]
      module
    · refine (congrArg _ (st_congr (x' := 2) (k' := 2) (m' := -1) (by decide) (by decide) (by decide))).trans ?_
      refine (half _ _ (lM_state (a := ![2, 2, 1]) hF (5 / 2) (x := 2) (k := 2) (m := -1) (by decide) (by decide)
        (u := 2) (v := 0) (p := 0) (q := 1) (σ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))).trans ?_
      simp [l₁, N₁]
      module
    · refine (congrArg _ (st_congr (x' := 4) (k' := 0) (m' := 1) (by decide) (by decide) (by decide))).trans ?_
      refine (half _ _ (lM_state (a := ![2, 2, 1]) hF (5 / 2) (x := 4) (k := 0) (m := 1) (by decide) (by decide)
        (u := 2) (v := 2) (p := 1) (q := 0) (σ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))).trans ?_
      simp [l₁, N₁, ← hy, hz 6 2 (-1) (by decide)]
      module
    · refine (congrArg _ (st_congr (x' := 4) (k' := 2) (m' := -1) (by decide) (by decide) (by decide))).trans ?_
      refine (half _ _ (lM_state (a := ![2, 2, 1]) hF (5 / 2) (x := 4) (k := 2) (m := -1) (by decide) (by decide)
        (u := 3) (v := 1) (p := 0) (q := 1) (σ := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num))).trans ?_
      simp [l₁, N₁, ← hy, hz 6 2 (-1) (by decide)]
      module
  rw [finrank_map_basis h1 h2 _ _ key, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num)),
    N₁_rank hx0]

theorem ex₁' : finrank ℂ ↥((V ![2, 2, 1] 1).map (op (uT ![2, 2, 1] 2))) = 4 := by
  have h := nu_mixed (a := ![2, 2, 1]) (M := 1) (by decide) (by decide) ⟨(0, 0), by decide⟩
  have h1 := finrank_map_ker (op (uT ![2, 2, 1] 2)) (V ![2, 2, 1] 1)
  have h2 : (srcS ![2, 2, 1] 1).card = 2 := by decide +kernel
  have h3 : (tarS ![2, 2, 1] 1).card = 3 := by decide +kernel
  have h4 : (sSite ![2, 2, 1] 1).card = 5 := by decide +kernel
  rw [finrank_V, h4] at h1
  rw [h2, h3] at h
  have h5 : nu ![2, 2, 1] 1 = 1 := by omega
  change _ + nu ![2, 2, 1] 1 = 5 at h1
  omega

/-! ### The spins `1/2, 1, 1` -/

def l₂ : Fin 5 → ℤ × ℤ := ![(1, -1), (1, 1), (3, -1), (3, 1), (3, 3)]

lemma l₂_site : sSite ![1, 2, 2] 1 = univ.image l₂ := by decide +kernel
lemma l₂_inj : Function.Injective l₂ := by decide

/-- The matrix of `2 U_z`. -/
def N₂ : Matrix (Fin 5) (Fin 5) ℂ :=
  !![0, -Complex.I, 2, 0, 0;
     2 * Complex.I, 0, 0, 2, 0;
     1, 0, 0, -2 * Complex.I, 0;
     0, 1, 4 * Complex.I, 0, -6 * Complex.I;
     0, 0, 0, Complex.I, 0]

lemma N₂_charpoly : ((1 / 2 : ℂ) • N₂).charpoly =
    Polynomial.C (1 / 4) * (Polynomial.X * (4 * Polynomial.X ^ 4 - 20 * Polynomial.X ^ 2 + 7)) := by
  refine Polynomial.funext fun z => ?_
  rw [Matrix.eval_charpoly]
  have e : scalar (Fin 5) z - (1 / 2 : ℂ) • N₂ =
      !![z, Complex.I / 2, -1, 0, 0;
         -Complex.I, z, 0, -1, 0;
         -1 / 2, 0, z, Complex.I, 0;
         0, -1 / 2, -2 * Complex.I, z, 3 * Complex.I;
         0, 0, 0, -Complex.I / 2, z] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N₂] <;> ring
  rw [e]
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring_nf
  simp only [Complex.I_sq, show Complex.I ^ 4 = 1 from Complex.I_pow_four]
  ring

set_option maxHeartbeats 800000 in
theorem ex₂ (h : ∀ v ∈ V ![1, 2, 2] 1, op (uT ![1, 2, 2] 2) v ∈ V ![1, 2, 2] 1) :
    ((op (uT ![1, 2, 2] 2)).restrict h).charpoly =
      Polynomial.C (1 / 4) * (Polynomial.X * (4 * Polynomial.X ^ 4 - 20 * Polynomial.X ^ 2 + 7)) := by
  obtain ⟨F, hF⟩ := exists_isFrame ((![1, 2, 2] : Fin 3 → ℕ) 0) ((![1, 2, 2] : Fin 3 → ℕ) 1)
  obtain ⟨h1, h2⟩ := st_list (a := ![1, 2, 2]) (M := 1) hF l₂ l₂_inj l₂_site
  have hx : (xl 1 2 3 : ℂ) = 1 := by
    rw [xl, pairLinkSq]
    norm_num
  have hz : ∀ x k m : ℤ, ¬((x, k) ∈ pairSite 1 2 ∧ -(2 : ℤ) ≤ m ∧ m ≤ 2 ∧ (m - 2) % 2 = 0) →
      st (a := ![1, 2, 2]) F x k m = 0 := fun x k m h => st_zero h
  have key : ∀ i, op (uT ![1, 2, 2] 2) (st (a := ![1, 2, 2]) F (l₂ i).1 (l₂ i).2 (1 - (l₂ i).2)) =
      ∑ j, ((1 / 2 : ℂ) • N₂) j i • st (a := ![1, 2, 2]) F (l₂ j).1 (l₂ j).2 (1 - (l₂ j).2) := by
    have half : ∀ v w : E ![1, 2, 2], op ((2 : ℂ) • uT ![1, 2, 2] 2) v = w →
        op (uT ![1, 2, 2] 2) v = (1 / 2 : ℂ) • w := fun v w h => by
      rw [← h, map_smul, LinearMap.smul_apply, smul_smul]; norm_num
    intro i
    rw [Fin.sum_univ_five]
    fin_cases i
    · refine (congrArg _ (st_congr (x' := 1) (k' := -1) (m' := 2) (by decide) (by decide) (by decide))).trans ?_
      refine (half _ _ (uT_state (a := ![1, 2, 2]) hF (x := 1) (k := -1) (m := 2) (by decide)
        (u := 0) (v := 1) (p := 2) (q := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide))).trans ?_
      simp [l₂, N₂, hx]
      module
    · refine (congrArg _ (st_congr (x' := 1) (k' := 1) (m' := 0) (by decide) (by decide) (by decide))).trans ?_
      refine (half _ _ (uT_state (a := ![1, 2, 2]) hF (x := 1) (k := 1) (m := 0) (by decide)
        (u := 1) (v := 0) (p := 1) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide))).trans ?_
      simp [l₂, N₂, hx]
      module
    · refine (congrArg _ (st_congr (x' := 3) (k' := -1) (m' := 2) (by decide) (by decide) (by decide))).trans ?_
      refine (half _ _ (uT_state (a := ![1, 2, 2]) hF (x := 3) (k := -1) (m := 2) (by decide)
        (u := 1) (v := 2) (p := 2) (q := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide))).trans ?_
      simp [l₂, N₂, hx, hz 5 (-1) 2 (by decide)]
      module
    · refine (congrArg _ (st_congr (x' := 3) (k' := 1) (m' := 0) (by decide) (by decide) (by decide))).trans ?_
      refine (half _ _ (uT_state (a := ![1, 2, 2]) hF (x := 3) (k := 1) (m := 0) (by decide)
        (u := 2) (v := 1) (p := 1) (q := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide))).trans ?_
      simp [l₂, N₂, hx, hz 5 1 0 (by decide)]
      module
    · refine (congrArg _ (st_congr (x' := 3) (k' := 3) (m' := -2) (by decide) (by decide) (by decide))).trans ?_
      refine (half _ _ (uT_state (a := ![1, 2, 2]) hF (x := 3) (k := 3) (m := -2) (by decide)
        (u := 3) (v := 0) (p := 0) (q := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by decide))).trans ?_
      simp [l₂, N₂, hz 5 3 (-2) (by decide)]
      module
  let b : Basis (Fin 5) ℂ (V ![1, 2, 2] 1) := (Basis.span h1).map (LinearEquiv.ofEq _ _ h2)
  have hb : ∀ i, (b i : E ![1, 2, 2]) = st (a := ![1, 2, 2]) F (l₂ i).1 (l₂ i).2 (1 - (l₂ i).2) := by
    intro i
    simp only [b, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]
  have hf : (op (uT ![1, 2, 2] 2)).restrict h = toLin b b ((1 / 2 : ℂ) • N₂) := by
    refine b.ext fun i => Subtype.ext ?_
    rw [toLin_self, LinearMap.coe_restrict_apply, hb, key]
    simp only [Submodule.coe_sum, Submodule.coe_smul, hb]
  rw [← LinearMap.charpoly_toMatrix _ b, hf, LinearMap.toMatrix_toLin, N₂_charpoly]

end PForm

end ThreeSpin

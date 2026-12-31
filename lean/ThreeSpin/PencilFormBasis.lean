/-
Helpers for `ThreeSpin.PencilForm`: the states `st F x k (M - k)` form a basis of the weight space
(`st_indep`, `st_span`), numbered by the sites `sSite a M`.
-/
import ThreeSpin.PencilFormHops

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux
open scoped Kronecker

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ}

variable (a M) in
/-- The sites `(2ℓ, 2k)` of the weight `M / 2`. -/
def sSite : Finset (ℤ × ℤ) := (pairSite (a 0) (a 1)).filter fun p =>
  -(a 2 : ℤ) ≤ M - p.2 ∧ M - p.2 ≤ a 2 ∧ (M - p.2 - a 2) % 2 = 0

lemma mem_sSite {p : ℤ × ℤ} : p ∈ sSite a M ↔ p ∈ pairSite (a 0) (a 1) ∧
    -(a 2 : ℤ) ≤ M - p.2 ∧ M - p.2 ≤ a 2 ∧ (M - p.2 - a 2) % 2 = 0 := by
  rw [sSite, mem_filter]

variable {F : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (pairSite (a 0) (a 1)) ℂ}

lemma inner_tens (f f' : Fin (a 0 + 1) × Fin (a 1 + 1) → ℂ) (g g' : Fin (a 2 + 1) → ℂ) :
    inner ℂ (tens (a := a) f g) (tens f' g') = (star f ⬝ᵥ f') * (star g ⬝ᵥ g') := by
  rw [PiLp.inner_apply]
  simp only [tens, RCLike.inner_apply]
  refine ((threeEquiv a).sum_comp fun r => f' r.1 * g' r.2 * (starRingEnd ℂ) (f r.1 * g r.2)).trans ?_
  rw [Fintype.sum_prod_type, dotProduct, dotProduct, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, map_mul, Complex.star_def]
  ring

lemma ext0_inner (hF : IsFrame F) {p q : ℤ × ℤ} (hp : p ∈ pairSite (a 0) (a 1))
    (hq : q ∈ pairSite (a 0) (a 1)) : star (ext0 F p) ⬝ᵥ ext0 F q = if p = q then 1 else 0 := by
  have h := congrFun (congrFun hF.left ⟨p, hp⟩) ⟨q, hq⟩
  rw [mul_apply, one_apply] at h
  rw [ext0, ext0, dite_eq_left hp, dite_eq_left hq]
  simp only [Subtype.mk.injEq] at h
  exact h

lemma eta_inner {n : ℕ} {m : ℤ} (h : -(n : ℤ) ≤ m ∧ m ≤ n ∧ (m - n) % 2 = 0) :
    ∃ i : Fin (n + 1), m = n - 2 * (i : ℕ) ∧ eta n m = (Wl n m : ℂ) • Pi.single i 1 := by
  refine ⟨⟨((n - m) / 2).toNat, by omega⟩, by dsimp only; omega, ?_⟩
  ext j
  rw [eta, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases hj : m = n - 2 * (j : ℕ)
  · rw [ite_eq_left hj, ite_eq_left (Fin.ext (by dsimp only; omega)), mul_one]
  · rw [ite_eq_right hj, ite_eq_right (fun h' => hj (by rw [h']; dsimp only; omega)), mul_zero]

lemma Wl_ne (x k : ℤ) : (Wl x k : ℂ) ≠ 0 := by exact_mod_cast (Wt_pos _ _).ne'

/-- The states of different sites are orthogonal. -/
lemma st_inner (hF : IsFrame F) {p q : ℤ × ℤ} (hp : p ∈ sSite a M) (hq : q ∈ sSite a M) :
    ∃ c : ℂ, c ≠ 0 ∧ inner ℂ (st F p.1 p.2 (M - p.2)) (st F q.1 q.2 (M - q.2)) = if p = q then c else 0 := by
  obtain ⟨p1, p2⟩ := mem_sSite.1 hp
  obtain ⟨q1, q2⟩ := mem_sSite.1 hq
  obtain ⟨i, hi, ei⟩ := eta_inner p2
  obtain ⟨j, hj, ej⟩ := eta_inner q2
  have h1 : inner ℂ (st F p.1 p.2 (M - p.2)) (st F q.1 q.2 (M - q.2)) =
      ((Wl p.1 p.2 : ℂ) * Wl q.1 q.2 * (if p = q then 1 else 0)) *
        ((Wl (a 2) (M - p.2) : ℂ) * Wl (a 2) (M - q.2) * (if i = j then 1 else 0)) := by
    rw [st, st, inner_tens, ei, ej, phi, phi]
    congr 1
    · rw [← ext0_inner hF p1 q1, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal, mul_assoc]
    · rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
        Complex.conj_ofReal, mul_assoc]
      congr 2
      rw [dotProduct_single, mul_one, Pi.star_apply, Pi.single_apply]
      by_cases h : j = i
      · rw [ite_eq_left h, ite_eq_left h.symm, star_one]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]
  refine ⟨(Wl p.1 p.2 : ℂ) * Wl q.1 q.2 * ((Wl (a 2) (M - p.2) : ℂ) * Wl (a 2) (M - q.2)),
    mul_ne_zero (mul_ne_zero (Wl_ne _ _) (Wl_ne _ _)) (mul_ne_zero (Wl_ne _ _) (Wl_ne _ _)), ?_⟩
  rw [h1]
  by_cases h : p = q
  · have : i = j := by subst h; exact Fin.ext (by omega)
    rw [ite_eq_left h, ite_eq_left h, ite_eq_left this, mul_one, mul_one]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_mul]

lemma st_mem (hF : IsFrame F) (x k : ℤ) : st F x k (M - k) ∈ V a M := by
  rw [mem_V, st_gz hF]; congr 1; push_cast; ring

/-- The states are independent. -/
theorem st_indep (hF : IsFrame F) :
    LinearIndependent ℂ fun p : sSite a M => st F p.1.1 p.1.2 (M - p.1.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have h := congrArg (fun v => inner ℂ (st F p.1.1 p.1.2 (M - p.1.2)) v) hg
  simp only [inner_sum, inner_smul_right, inner_zero_right] at h
  rw [sum_eq_single p (fun q _ hq => ?_) (by simp)] at h
  · obtain ⟨c, hc, e⟩ := st_inner hF p.2 p.2
    rw [e, ite_eq_left rfl] at h
    exact (mul_eq_zero.1 h).resolve_right hc
  · obtain ⟨c, hc, e⟩ := st_inner hF p.2 q.2
    rw [e, ite_eq_right fun h' => hq (Subtype.ext h'.symm), mul_zero]

/-- A vector of the weight space orthogonal to all states vanishes. -/
lemma st_complete (hF : IsFrame F) {v : E a} (hv : v ∈ V a M)
    (h : ∀ p ∈ sSite a M, inner ℂ (st F p.1 p.2 (M - p.2)) v = 0) : v = 0 := by
  have h1 : ∀ (p : ℤ × ℤ) (hp : p ∈ pairSite (a 0) (a 1)) (i : Fin (a 2 + 1)),
      inner ℂ (tens (a := a) (ext0 F p) (Pi.single i 1)) v = 0 := by
    intro p hp i
    set m : ℤ := a 2 - 2 * (i : ℕ) with hm
    have hr : -(a 2 : ℤ) ≤ m ∧ m ≤ a 2 ∧ (m - a 2) % 2 = 0 := by have := i.2; omega
    obtain ⟨j, hj, ej⟩ := eta_inner hr
    have hij : j = i := Fin.ext (by omega)
    subst hij
    have est : st F p.1 p.2 m = ((Wl p.1 p.2 : ℂ) * Wl (a 2) m) •
        tens (a := a) (ext0 F p) (Pi.single j 1) := by
      rw [st, ej, phi, tens_smul_left, tens_smul_right, smul_smul]
    have hz : inner ℂ (st F p.1 p.2 m) v = 0 := by
      by_cases hM : p.2 + m = M
      · have : m = M - p.2 := by omega
        rw [this] at hr ⊢
        exact h p (mem_sSite.2 ⟨hp, hr⟩)
      · have h2 := op_adj' ((gT_isRep a).herm 2) (st F p.1 p.2 m) v
        rw [mem_V.1 hv, st_gz hF, inner_smul_left, inner_smul_right] at h2
        have e : (starRingEnd ℂ) (((p.2 : ℂ) + m) / 2) = ((p.2 : ℂ) + m) / 2 := by
          have : ((p.2 : ℂ) + m) / 2 = ((((p.2 : ℝ) + m) / 2 : ℝ) : ℂ) := by push_cast; rfl
          rw [this, Complex.conj_ofReal]
        rw [e, ← sub_eq_zero, ← sub_mul] at h2
        refine (mul_eq_zero.1 h2).resolve_left fun h3 => hM ?_
        have : (p.2 : ℂ) + m = M := by linear_combination 2 * h3
        exact_mod_cast this
    rw [est, inner_smul_left] at hz
    exact (mul_eq_zero.1 hz).resolve_left fun h0 =>
      mul_ne_zero (Wl_ne _ _) (Wl_ne _ _) ((map_eq_zero _).1 h0)
  -- the columns of `v`
  ext s
  let f : Fin (a 0 + 1) × Fin (a 1 + 1) → ℂ := fun r => v ((threeEquiv a).symm (r, s 2))
  have hf : Fᴴ *ᵥ f = 0 := by
    ext p
    have h2 := h1 p.1 p.2 (s 2)
    rw [PiLp.inner_apply] at h2
    simp only [tens, RCLike.inner_apply] at h2
    have h3 := ((threeEquiv a).symm.sum_comp fun r : SpinIndex a => v r *
      (starRingEnd ℂ) (ext0 F p.1 (r 0, r 1) * (Pi.single (s 2) 1 : Fin (a 2 + 1) → ℂ) (r 2))).trans h2
    rw [Fintype.sum_prod_type] at h3
    refine Eq.trans ?_ h3
    rw [mulVec, dotProduct]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_eq_single (s 2) (fun j _ hj => ?_) (by simp)]
    · change star (F r p) * f r = f r * (starRingEnd ℂ) (ext0 F p.1 r *
        (Pi.single (s 2) 1 : Fin (a 2 + 1) → ℂ) (s 2))
      rw [Pi.single_eq_same, mul_one, ext0, dite_eq_left p.2, mul_comm]; rfl
    · change v ((threeEquiv a).symm (r, j)) * (starRingEnd ℂ) (ext0 F p.1 r *
        (Pi.single (s 2) 1 : Fin (a 2 + 1) → ℂ) j) = 0
      rw [Pi.single_eq_of_ne hj, mul_zero, map_zero, mul_zero]
  have hf0 : f = 0 := by rw [← one_mulVec f, ← hF.right, ← mulVec_mulVec, hf, mulVec_zero]
  have := congrFun hf0 (s 0, s 1)
  have e : (threeEquiv a).symm ((s 0, s 1), s 2) = s := (threeEquiv a).symm_apply_apply s
  change v ((threeEquiv a).symm ((s 0, s 1), s 2)) = 0 at this
  rwa [e] at this

/-- The states span the weight space. -/
theorem st_span (hF : IsFrame F) :
    Submodule.span ℂ (Set.range fun p : sSite a M => st F p.1.1 p.1.2 (M - p.1.2)) = V a M := by
  set S := Submodule.span ℂ (Set.range fun p : sSite a M => st F p.1.1 p.1.2 (M - p.1.2)) with hS
  have hle : S ≤ V a M := Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact st_mem hF _ _)
  refine le_antisymm hle fun v hv => ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := S.exists_add_mem_mem_orthogonal v
  have hz0 : z = 0 := by
    refine st_complete hF (by simpa using (V a M).sub_mem hv (hle hy)) fun p hp => ?_
    exact (Submodule.mem_orthogonal _ _).1 hz _ (Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩)
  rw [hz0, add_zero]; exact hy

/-- The dimension of the weight space. -/
theorem finrank_V : finrank ℂ ↥(V a M) = (sSite a M).card := by
  obtain ⟨F, hF⟩ := exists_isFrame (a 0) (a 1)
  rw [← st_span hF, finrank_span_eq_card (st_indep hF), Fintype.card_coe]

lemma st_zero {x k m : ℤ} (h : ¬((x, k) ∈ pairSite (a 0) (a 1) ∧ -(a 2 : ℤ) ≤ m ∧ m ≤ a 2 ∧ (m - a 2) % 2 = 0)) :
    st F x k m = 0 := by
  by_cases h1 : (x, k) ∈ pairSite (a 0) (a 1)
  · rw [st, eta_zero fun h2 => h ⟨h1, h2⟩, tens_zero_right]
  · rw [st, phi_zero h1, tens_zero_left]

end PForm

end ThreeSpin

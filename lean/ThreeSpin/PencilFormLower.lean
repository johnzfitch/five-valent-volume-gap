/-
Helpers for `ThreeSpin.PencilForm`: the matrix of `ℒ(H)` on the triangular basis, away from the lattice
(`lM_matrix`), and the bound of its rank from two blocks (`rank_two_blocks`).
-/
import ThreeSpin.PencilFormTri
import ThreeSpin.PencilFormRank

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ} {F : Matrix (Fin (a 0 + 1) × Fin (a 1 + 1)) (pairSite (a 0) (a 1)) ℂ}

lemma tri_eq (σ : ℂ) (p : ℤ × ℤ) : ∃ g : ℕ → ℂ, ∃ N : ℕ,
    tri F σ p.1 p.2 (M - p.2) = st F p.1 p.2 (M - p.2) +
      ∑ j ∈ range N, g j • st F p.1 (p.2 + 2 * (j + 1 : ℕ)) (M - (p.2 + 2 * (j + 1 : ℕ))) := by
  refine ⟨fun j => cf (σ - p.2) ((a 2 + (M - p.2)) / 2).toNat ((p.1 - p.2) / 2).toNat (j + 1),
    ((a 2 + (M - p.2)) / 2).toNat, ?_⟩
  rw [tri, sum_range_succ', add_comm, cf_zero, one_smul]
  congr 1
  · congr 1 <;> simp
  · refine sum_congr rfl fun j _ => ?_
    congr 2; ring

lemma tri_mem (hF : IsFrame F) (σ : ℂ) (p : ℤ × ℤ) :
    tri F σ p.1 p.2 (M - p.2) ∈ V a M := by
  obtain ⟨g, N, e⟩ := tri_eq (F := F) (M := M) σ p
  rw [e]
  exact Submodule.add_mem _ (st_mem hF _ _) (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (st_mem hF _ _))

/-- The triangular states are independent. -/
theorem tri_indep (hF : IsFrame F) (σ : ℂ) :
    LinearIndependent ℂ fun p : sSite a M => tri F σ p.1.1 p.1.2 (M - p.1.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  obtain ⟨p, hp, hmin⟩ := exists_min_image (univ.filter fun p : sSite a M => g p ≠ 0) (fun p => p.1.2)
    ⟨hne.choose, by simpa using hne.choose_spec⟩
  rw [mem_filter] at hp
  have horth : ∀ (x k : ℤ), (x, k) ≠ p.1 →
      inner ℂ (st F p.1.1 p.1.2 (M - p.1.2)) (st F x k (M - k)) = 0 := by
    intro x k hxk
    by_cases h : (x, k) ∈ sSite a M
    · obtain ⟨c, -, e⟩ := st_inner hF p.2 h
      rw [e, ite_eq_right (Ne.symm hxk)]
    · rw [st_zero fun h' => h (mem_sSite.2 h'), inner_zero_right]
  have h := congrArg (fun v => inner ℂ (st F p.1.1 p.1.2 (M - p.1.2)) v) hg
  simp only [inner_sum, inner_smul_right, inner_zero_right] at h
  rw [sum_eq_single p (fun q _ hq => ?_) (by simp)] at h
  · obtain ⟨g', N, e⟩ := tri_eq (F := F) (M := M) σ p.1
    obtain ⟨c, hc, ec⟩ := st_inner hF p.2 p.2
    rw [ite_eq_left rfl] at ec
    rw [e, inner_add_right, ec, inner_sum, sum_eq_zero (fun j _ => ?_), add_zero] at h
    · exact (mul_ne_zero hp.2 hc) h
    · rw [inner_smul_right, horth, mul_zero]
      intro h'; have := congrArg Prod.snd h'; dsimp only at this; omega
  · by_cases h0 : g q = 0
    · rw [h0, zero_mul]
    have hle := hmin q (by simpa using h0)
    obtain ⟨g', N, e⟩ := tri_eq (F := F) (M := M) σ q.1
    rw [e, inner_add_right, horth q.1.1 q.1.2 fun h' => hq (Subtype.ext h'), inner_sum,
      sum_eq_zero (fun j _ => ?_), add_zero, mul_zero]
    rw [inner_smul_right, horth, mul_zero]
    intro h'; have := congrArg Prod.snd h'; dsimp only at this; omega

theorem tri_span (hF : IsFrame F) (σ : ℂ) :
    Submodule.span ℂ (Set.range fun p : sSite a M => tri F σ p.1.1 p.1.2 (M - p.1.2)) = V a M := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨p, rfl⟩; exact tri_mem hF σ p.1
  · rw [finrank_span_eq_card (tri_indep hF σ), finrank_V, Fintype.card_coe]

/-- The parameter is not on the lattice, nor above it. -/
def Off (a : Fin 3 → ℕ) (H : ℂ) : Prop := ∀ n : ℕ, H ≠ -((a 0 + a 1 + a 2 : ℕ) : ℂ) / 2 + n

variable (a) in
/-- The links of `ℒ(H)` in the triangular basis. -/
noncomputable def Nf (M : ℤ) (σ : ℂ) (p q : ℤ × ℤ) : ℂ :=
  if p = (q.1 + 2, q.2) then 1 / 2 * ((xl (a 0) (a 1) (q.1 + 2) : ℂ) * (σ - ((q.1 : ℂ) + q.2) / 2))
  else if p = (q.1 - 2, q.2) then 1 / 2 * ((xl (a 0) (a 1) q.1 : ℂ) *
    (((q.1 : ℂ) + q.2) / 2 * (((q.1 : ℂ) - q.2) / 2) * (((q.1 : ℂ) - q.2) / 2 + σ + 1)))
  else if p = (q.1, q.2 - 2) then -(1 / 2 * (Complex.I * (((a 2 : ℂ) - (M - q.2)) / 2 *
    (((q.1 : ℂ) + q.2) / 2) * (σ - q.2 + 2))))
  else if p = (q.1, q.2 + 2) then 1 / 2 * (Complex.I * (((a 2 : ℂ) + (M - q.2)) / 2 * (((q.1 : ℂ) - q.2) / 2) *
    ((σ - ((q.1 : ℂ) + q.2) / 2) * (σ - q.2 - ((a 2 : ℂ) + (M - q.2)) / 2) *
      (((q.1 : ℂ) - q.2) / 2 + σ + 1) * (σ - q.2 + ((a 2 : ℂ) - (M - q.2)) / 2 + 1)) /
        ((σ - q.2) * (σ - q.2 - 1) * (σ - q.2 + 1))))
  else 0

/-- The labels of a site as natural numbers. -/
lemma site_nat {p : ℤ × ℤ} (hp : p ∈ sSite a M) : ∃ u v r q : ℕ, p.1 = u + v ∧ p.2 = u - v ∧
    (a 2 : ℤ) = r + q ∧ M - p.2 = r - q ∧ (u + v : ℤ) ≤ a 0 + a 1 ∧ (u + v : ℤ) % 2 = (a 0 + a 1) % 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_sSite.1 hp
  rw [mem_pairSite] at h1
  exact ⟨((p.1 + p.2) / 2).toNat, ((p.1 - p.2) / 2).toNat, ((a 2 + (M - p.2)) / 2).toNat,
    ((a 2 - (M - p.2)) / 2).toNat, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- The factors that do not vanish away from the lattice. -/
lemma off_ne {H : ℂ} (hH : Off a H) {p : ℤ × ℤ} (hp : p ∈ sSite a M) {u v r q : ℕ} (h1 : p.1 = u + v)
    (h2 : p.2 = u - v) (h3 : (a 2 : ℤ) = r + q) (h4 : M - p.2 = r - q) {σ : ℂ} (hσ : σ = H + (M : ℂ) / 2 - 1) :
    (∀ j : ℕ, σ - p.2 ≠ j) ∧ σ - p.2 + 1 ≠ 0 ∧ (σ - p.2 + 2 ≠ 0 ∨ (q : ℂ) * u = 0) ∧ σ - u ≠ 0 ∧
      (v : ℂ) + σ + 1 ≠ 0 ∧ σ - p.2 - r ≠ 0 ∧ σ - p.2 + q + 1 ≠ 0 := by
  obtain ⟨p1, p2, p3, p4⟩ := mem_sSite.1 hp
  rw [mem_pairSite] at p1
  have hz : ∀ (n : ℕ) (t : ℂ) (z : ℤ), t = H + ((a 0 + a 1 + a 2 : ℕ) : ℂ) / 2 - z → z = n → t ≠ 0 := by
    intro n t z ht hz h0
    refine hH n ?_
    have : (z : ℂ) = n := by rw [hz]; push_cast; rfl
    linear_combination h0 - ht + this
  have c1 : (p.1 : ℂ) = u + v := by rw [h1]; push_cast; rfl
  have c2 : (p.2 : ℂ) = u - v := by rw [h2]; push_cast; rfl
  have c3 : (a 2 : ℂ) = r + q := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h3
  have c4 : (M : ℂ) = u - v + r - q := by
    have : M = u - v + r - q := by omega
    rw [this]; push_cast; ring
  obtain ⟨t, ht⟩ : ∃ t : ℕ, a 0 + a 1 = u + v + 2 * t := ⟨((a 0 + a 1) - (u + v)) / 2, by omega⟩
  have ht' : (a 0 : ℂ) + a 1 = u + v + 2 * t := by exact_mod_cast congrArg (Nat.cast : ℕ → ℂ) ht
  refine ⟨fun j => sub_ne_zero.1 ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hz (u + t + q + 1 + j) _ (u + t + q + 1 + j) ?_ (by push_cast; ring)
    rw [hσ, c2, c4]; push_cast; rw [c3, ht']; ring
  · refine hz (u + t + q) _ (u + t + q) ?_ (by push_cast; ring)
    rw [hσ, c2, c4]; push_cast; rw [c3, ht']; ring
  · rcases Nat.eq_zero_or_pos (q * u) with h | h
    · right; exact_mod_cast h
    · left
      have hu : 0 < u := Nat.pos_of_mul_pos_left h
      refine hz (u + t + q - 1) _ (u + t + q - 1) ?_ (by push_cast [Nat.cast_sub (show 1 ≤ u + t + q by omega)]; ring)
      rw [hσ, c2, c4]; push_cast; rw [c3, ht']; ring
  · refine hz (u + v + t + q + 1) _ (u + v + t + q + 1) ?_ (by push_cast; ring)
    rw [hσ, c4]; push_cast; rw [c3, ht']; ring
  · refine hz (t + q) _ (t + q) ?_ (by push_cast; ring)
    rw [hσ, c4]; push_cast; rw [c3, ht']; ring
  · refine hz (u + t + r + q + 1) _ (u + t + r + q + 1) ?_ (by push_cast; ring)
    rw [hσ, c2, c4]; push_cast; rw [c3, ht']; ring
  · refine hz (u + t) _ (u + t) ?_ (by push_cast; ring)
    rw [hσ, c2, c4]; push_cast; rw [c3, ht']; ring

/-- A link leads to a site, or its term vanishes. -/
lemma sum_link {W : Type*} [AddCommGroup W] [Module ℂ W] (t : ℤ × ℤ → W) {s : Finset (ℤ × ℤ)} (p₀ : ℤ × ℤ)
    (c : ℂ) (h : p₀ ∉ s → c • t p₀ = 0) : ∑ p : s, (if p.1 = p₀ then c else 0) • t p.1 = c • t p₀ := by
  rw [Finset.sum_coe_sort s fun p => (if p = p₀ then c else 0) • t p]
  simp only [ite_smul, zero_smul]
  rw [sum_ite_eq' s p₀]
  split_ifs with h'
  · rfl
  · exact (h h').symm

/-- **The matrix of `ℒ(H)` away from the lattice.** -/
theorem lM_matrix (hF : IsFrame F) {H : ℂ} (hH : Off a H) {σ : ℂ} (hσ : σ = H + (M : ℂ) / 2 - 1)
    (q : sSite a M) : op (lM a H) (tri F σ q.1.1 q.1.2 (M - q.1.2)) =
      ∑ p : sSite a M, Nf a M σ p.1 q.1 • tri F σ p.1.1 p.1.2 (M - p.1.2) := by
  obtain ⟨⟨x, k⟩, hq⟩ := q
  obtain ⟨u, v, r, q', e1, e2, e3, e4, e5, e6⟩ := site_nat hq
  obtain ⟨p1, p2, p3, p4⟩ := mem_sSite.1 hq
  obtain ⟨o1, o2, o3, -⟩ := off_ne hH hq e1 e2 e3 e4 hσ
  dsimp only at *
  have hM : ((k : ℂ) + (M - k : ℤ)) / 2 = (M : ℂ) / 2 := by push_cast; ring
  have h := lM_tri hF H p1 ⟨p2, p3, p4⟩ e1 e2 e3 e4 (σ := σ) (by rw [hM]; exact hσ) rfl o1 o2 o3
  have cu : ((x : ℂ) + k) / 2 = u := by rw [e1, e2]; push_cast; ring
  have cv : ((x : ℂ) - k) / 2 = v := by rw [e1, e2]; push_cast; ring
  have cA : (a 2 : ℂ) = r + q' := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) e3
  have cm : ((M : ℂ) - k) = r - q' := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) e4
  have cr : ((a 2 : ℂ) + (M - k)) / 2 = r := by rw [cA, cm]; ring
  have cq : ((a 2 : ℂ) - (M - k)) / 2 = q' := by rw [cA, cm]; ring
  have h' : op (lM a H) (tri F σ x k (M - k)) = (1 / 2 : ℂ) • ((2 : ℂ) • op (lM a H) (tri F σ x k (M - k))) := by
    module
  let t : ℤ × ℤ → E a := fun p => tri F σ p.1 p.2 (M - p.2)
  have hN : ∀ p : sSite a M, Nf a M σ p.1 (x, k) • tri F σ p.1.1 p.1.2 (M - p.1.2) =
      (if p.1 = (x + 2, k) then 1 / 2 * ((xl (a 0) (a 1) (x + 2) : ℂ) * (σ - u)) else 0) • t p.1 +
      (if p.1 = (x - 2, k) then 1 / 2 * ((xl (a 0) (a 1) x : ℂ) * (u * v * (v + σ + 1))) else 0) • t p.1 +
      (if p.1 = (x, k - 2) then -(1 / 2 * (Complex.I * (q' * u * (σ - k + 2)))) else 0) • t p.1 +
      (if p.1 = (x, k + 2) then 1 / 2 * (Complex.I * (r * v * ((σ - u) * (σ - k - r) * (v + σ + 1) *
        (σ - k + q' + 1)) / ((σ - k) * (σ - k - 1) * (σ - k + 1)))) else 0) • t p.1 := by
    intro p
    rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
    unfold Nf
    dsimp only
    rw [cu, cv, cr, cq]
    have d1 : x + 2 ≠ x - 2 := by omega
    have d3 : k - 2 ≠ k + 2 := by omega
    by_cases h1 : p.1 = (x + 2, k)
    · simp [h1, d1]
    by_cases h2 : p.1 = (x - 2, k)
    · simp [h2, d1.symm]
    by_cases h3 : p.1 = (x, k - 2)
    · simp [h3, d3]
    by_cases h4 : p.1 = (x, k + 2)
    · simp [h4, d3.symm]
    · simp [h1, h2, h3, h4]
  have tz : ∀ x' k' : ℤ, ¬(0 ≤ x' ∧ x' ≤ a 0 + a 1 ∧ (a 0 : ℤ) - a 1 ≤ x' ∧ (a 1 : ℤ) - a 0 ≤ x') →
      t (x', k') = 0 := by
    intro x' k' hx
    refine sum_eq_zero fun j _ => ?_
    rw [st_zero fun h' => hx ?_, smul_zero]
    have := mem_pairSite.1 h'.1
    dsimp only at this
    omega
  rw [mem_pairSite] at p1
  dsimp only at p1
  have hns : ∀ x' k' : ℤ, (x', k') ∉ sSite a M → (0 ≤ x' ∧ x' ≤ a 0 + a 1 ∧ (a 0 : ℤ) - a 1 ≤ x' ∧
      (a 1 : ℤ) - a 0 ≤ x') → (x' - x) % 2 = 0 → (k' - k) % 2 = 0 → (k' ≤ x' ∧ -k' ≤ x') →
      ¬(-(a 2 : ℤ) ≤ M - k' ∧ M - k' ≤ a 2) := by
    intro x' k' h1 h2 h3 h4 h5 h6
    refine h1 (mem_sSite.2 ⟨mem_pairSite.2 ?_, ?_⟩) <;> dsimp only <;> omega
  simp only [hN, sum_add_distrib]
  rw [sum_link t, sum_link t, sum_link t, sum_link t, h', h]
  · simp only [t]
    rw [show M - (k - 2) = M - k + 2 by ring, show M - (k + 2) = M - k - 2 by ring]
    module
  · intro hs
    by_cases hv : v = 0
    · simp [hv]
    by_cases hr : r = 0
    · simp [hr]
    exact absurd (by omega) (hns _ _ hs (by omega) (by omega) (by omega) (by omega))
  · intro hs
    by_cases hv : u = 0
    · simp [hv]
    by_cases hr : q' = 0
    · simp [hr]
    exact absurd (by omega) (hns _ _ hs (by omega) (by omega) (by omega) (by omega))
  · intro hs
    by_cases hv : u = 0
    · simp [hv]
    by_cases hr : v = 0
    · simp [hr]
    by_cases hx : 0 ≤ x - 2 ∧ x - 2 ≤ a 0 + a 1 ∧ (a 0 : ℤ) - a 1 ≤ x - 2 ∧ (a 1 : ℤ) - a 0 ≤ x - 2
    · exact absurd (by omega) (hns _ _ hs hx (by omega) (by omega) (by omega))
    · rw [tz _ _ hx, smul_zero]
  · intro hs
    by_cases hx : 0 ≤ x + 2 ∧ x + 2 ≤ a 0 + a 1 ∧ (a 0 : ℤ) - a 1 ≤ x + 2 ∧ (a 1 : ℤ) - a 0 ≤ x + 2
    · exact absurd (by omega) (hns _ _ hs hx (by omega) (by omega) (by omega))
    · rw [tz _ _ hx, smul_zero]

/-- The rank of `ℒ(H)` away from the lattice. -/
theorem rank_lM {H : ℂ} (hH : Off a H) {σ : ℂ} (hσ : σ = H + (M : ℂ) / 2 - 1) :
    finrank ℂ ↥((V a M).map (op (lM a H))) =
      (Matrix.of fun p q : sSite a M => Nf a M σ p.1 q.1).rank := by
  obtain ⟨F, hF⟩ := exists_isFrame (a 0) (a 1)
  exact finrank_map_basis (tri_indep hF σ) (tri_span hF σ) _ _ fun q => lM_matrix hF hH hσ q

/-- The colour of a site. -/
def cl (p : ℤ × ℤ) : Bool := decide ((p.1 - p.2) / 2 % 2 = 0)

lemma Nf_colour {σ : ℂ} {p q : ℤ × ℤ} (h : cl p = cl q) : Nf a M σ p q = 0 := by
  simp only [cl, decide_eq_decide] at h
  unfold Nf
  split_ifs with h1 h2 h3 h4
  · exfalso; rw [h1] at h; dsimp only at h; omega
  · exfalso; rw [h2] at h; dsimp only at h; omega
  · exfalso; rw [h3] at h; dsimp only at h; omega
  · exfalso; rw [h4] at h; dsimp only at h; omega
  · rfl

/-- Two blocks between the colours. -/
lemma rank_two_blocks {σ : ℂ} {m₁ n₁ m₂ n₂ : Type} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
    (r₁ : m₁ → sSite a M) (c₁ : n₁ → sSite a M) (r₂ : m₂ → sSite a M) (c₂ : n₂ → sSite a M)
    (h1 : ∀ i, cl (r₁ i).1 = true) (h2 : ∀ i, cl (c₁ i).1 = false) (h3 : ∀ i, cl (r₂ i).1 = false)
    (h4 : ∀ i, cl (c₂ i).1 = true) :
    (Matrix.of fun i j => Nf a M σ (r₁ i).1 (c₁ j).1).rank + (Matrix.of fun i j => Nf a M σ (r₂ i).1 (c₂ j).1).rank ≤
      (Matrix.of fun p q : sSite a M => Nf a M σ p.1 q.1).rank := by
  rw [← rank_blocks]
  refine le_trans (le_of_eq ?_) (rank_sub_le _ (Sum.elim r₁ r₂) (Sum.elim c₁ c₂))
  congr 1
  ext p q
  rcases p with p | p <;> rcases q with q | q <;> simp only [fromBlocks, of_apply, Sum.elim_inl, Sum.elim_inr,
    submatrix_apply, Matrix.zero_apply]
  · exact (Nf_colour ((h1 _).trans (h4 _).symm)).symm
  · exact (Nf_colour ((h3 _).trans (h2 _).symm)).symm

end PForm

end ThreeSpin

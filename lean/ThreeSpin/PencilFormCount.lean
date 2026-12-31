/-
Helpers for `ThreeSpin.PencilForm`: the criterion for the injectivity of `U_z` on a weight space
(`uz_inj_iff`), by counting the sites of the two colours.
-/
import ThreeSpin.PencilFormReflect
import ThreeSpin.PencilFormMixed

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ}

/-- The dimension of the kernel of `U_z`. -/
noncomputable def nu (a : Fin 3 → ℕ) (M : ℤ) : ℕ := finrank ℂ ↥(V a M ⊓ LinearMap.ker (op (uT a 2)))

lemma nu_ray (hbc : (a 0 + a 1) % 2 = 0) :
    nu a M = finrank ℝ (LinearMap.ker (toLin' (rayMatrix (a 0) (a 1) (a 2) M))) := by
  have h1 := finrank_map_ker (op (uT a 2)) (V a M)
  obtain ⟨h2, h3⟩ := rank_uT (M := M) hbc
  have e8 : (rayMatrix (a 0) (a 1) (a 2) M).rank +
      finrank ℝ (LinearMap.ker (toLin' (rayMatrix (a 0) (a 1) (a 2) M))) =
      (raySite (a 0) (a 1) (a 2) M).card := by
    have h := (toLin' (rayMatrix (a 0) (a 1) (a 2) M)).finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    exact h
  rw [h2, h3, ← e8] at h1
  exact Nat.add_left_cancel h1

lemma nu_perm (σ : Equiv.Perm (Fin 3)) (M : ℤ) : nu (a ∘ σ) M = nu a M := by
  have h1 := finrank_map_ker (op (uT a 2)) (V a M)
  have h2 := finrank_map_ker (op (uT (a ∘ σ) 2)) (V (a ∘ σ) M)
  have h3 : finrank ℂ ↥(V (a ∘ σ) M) = finrank ℂ ↥(V a M) := by
    have := rank_relE (relabel3 a σ) (V_relabel (a := a) (M := M) σ) 1
    have e1 : ∀ (b : Fin 3 → ℕ) (P : Submodule ℂ (E b)), P.map (op (1 : Matrix (SpinIndex b) (SpinIndex b) ℂ)) = P :=
      fun b P => by
        have : (op (1 : Matrix (SpinIndex b) (SpinIndex b) ℂ)) = LinearMap.id :=
          LinearMap.ext fun v => by rw [op_one]; rfl
        rw [this, Submodule.map_id]
    rw [submatrix_one_equiv, e1, e1] at this
    exact this
  rw [((same_perm σ a) M).2, h3, ← h1] at h2
  exact Nat.add_left_cancel h2

/-- A site exists on an occurring weight. -/
lemma site_of_V (h : V a M ≠ ⊥) : (sSite a M).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro h0
  have := finrank_V (a := a) (M := M)
  rw [h0, card_empty, Submodule.finrank_eq_zero] at this
  exact h this

lemma nu_zero_iff : nu a M = 0 ↔ V a M ⊓ LinearMap.ker (op (uT a 2)) = ⊥ := Submodule.finrank_eq_zero

lemma card_srcS (hbc : (a 0 + a 1) % 2 = 0) : (srcS a M).card = (raySource (a 0) (a 1) (a 2) M).card :=
  (card_colour hbc).1
lemma card_tarS (hbc : (a 0 + a 1) % 2 = 0) : (tarS a M).card = (rayTarget (a 0) (a 1) (a 2) M).card :=
  (card_colour hbc).2

lemma src_iff {p : ℤ × ℤ} : p ∈ srcS a M ↔ (p.1 ≤ a 0 + a 1 ∧ (a 0 : ℤ) - a 1 ≤ p.1 ∧ (a 1 : ℤ) - a 0 ≤ p.1 ∧
    (p.1 - a 0 - a 1) % 2 = 0 ∧ (p.1 - p.2) % 2 = 0 ∧ p.2 ≤ p.1 ∧ -p.2 ≤ p.1) ∧ (-(a 2 : ℤ) ≤ M - p.2 ∧
      M - p.2 ≤ a 2 ∧ (M - p.2 - a 2) % 2 = 0) ∧ (p.1 - p.2) / 2 % 2 = 1 := by
  rw [mem_srcS, mem_sSite, mem_pairSite]
  simp only [cl, decide_eq_false_iff_not]; omega

lemma tar_iff {p : ℤ × ℤ} : p ∈ tarS a M ↔ (p.1 ≤ a 0 + a 1 ∧ (a 0 : ℤ) - a 1 ≤ p.1 ∧ (a 1 : ℤ) - a 0 ≤ p.1 ∧
    (p.1 - a 0 - a 1) % 2 = 0 ∧ (p.1 - p.2) % 2 = 0 ∧ p.2 ≤ p.1 ∧ -p.2 ≤ p.1) ∧ (-(a 2 : ℤ) ≤ M - p.2 ∧
      M - p.2 ≤ a 2 ∧ (M - p.2 - a 2) % 2 = 0) ∧ (p.1 - p.2) / 2 % 2 = 0 := by
  rw [mem_tarS, mem_sSite, mem_pairSite]
  simp only [cl, decide_eq_true_eq]; omega

/-- An injection of the sources into the targets that misses one. -/
lemma card_lt_of_miss {s t : Finset (ℤ × ℤ)} (F : ℤ × ℤ → ℤ × ℤ) (h1 : ∀ p ∈ s, F p ∈ t)
    (h2 : ∀ p ∈ s, ∀ q ∈ s, F p = F q → p = q) {q : ℤ × ℤ} (hq : q ∈ t) (h3 : ∀ p ∈ s, F p ≠ q) : s.card < t.card := by
  classical
  have h : (s.image F).card = s.card := card_image_of_injOn h2
  rw [← h]
  refine card_lt_card ⟨fun x hx => ?_, fun h' => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact h1 p hp
  · obtain ⟨p, hp, e⟩ := mem_image.1 (h' hq); exact h3 p hp e

/-- Equal parities: `U_z` has a kernel. -/
lemma nu_pos_equal (ha : ∀ i, 1 ≤ a i) (hbc : (a 0 + a 1) % 2 = 0) (hab : (a 2 + a 0) % 2 = 0) (h1 : a 2 ≤ a 0)
    (h2 : a 0 ≤ a 1) (hV : (sSite a M).Nonempty) : 0 < nu a M := by
  obtain ⟨p₀, hp₀⟩ := hV
  rw [mem_sSite, mem_pairSite] at hp₀
  have hpar : (a 2 + a 0 + a 1 + M) % 2 = 0 := by omega
  have a2 := ha 2
  have e1 := (ray_nullity (a 0) (a 1) (a 2) M hbc hpar).2 hab h1 h2
  rw [← nu_ray hbc, ← card_srcS hbc, ← card_tarS hbc] at e1
  have e2 : (srcS a M).card ≤ (upS a M).card + rayH (a 0) (a 1) (a 2) M := card_src_le hbc h2 hpar
  have e3 : (upS a M).card < (tarS a M).card := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ((a 0 : ℤ) + a 1, k) ∈ tarS a M := by
      by_cases c1 : M - a 2 ≤ -((a 0 : ℤ) + a 1)
      · exact ⟨-((a 0 : ℤ) + a 1), by rw [tar_iff]; dsimp only; omega⟩
      by_cases c2 : ((a 0 : ℤ) + a 1 - (M - a 2)) / 2 % 2 = 0
      · exact ⟨M - a 2, by rw [tar_iff]; dsimp only; omega⟩
      · exact ⟨M - a 2 + 2, by rw [tar_iff]; dsimp only; omega⟩
    refine card_lt_of_miss (fun p => (p.1 - 2, p.2)) (fun p hp => mem_tarS.2 (down_mem hbc hp))
      (fun p _ q _ h => ?_) hk fun p hp h => ?_
    · have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      dsimp only at e1 e2
      exact Prod.ext (by omega) e2
    · have e1 := congrArg Prod.fst h
      have := (mem_pairSite.1 (mem_sSite.1 (mem_upS.1 hp).1).1)
      dsimp only at e1; omega
  omega

lemma nu_mixed (hbc : (a 0 + a 1) % 2 = 0) (hmix : (a 2 + a 0) % 2 = 1) (hV : (sSite a M).Nonempty) :
    nu a M + (srcS a M).card = (tarS a M).card := by
  obtain ⟨p₀, hp₀⟩ := hV
  rw [mem_sSite, mem_pairSite] at hp₀
  have e1 := (ray_nullity (a 0) (a 1) (a 2) M hbc (by omega)).1 (Or.inl hmix)
  rwa [← nu_ray hbc, ← card_srcS hbc, ← card_tarS hbc] at e1

/-- Exchange of neighbouring rows. -/
def flipR (m : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (if (p.1 - m) / 2 % 2 = 0 then p.1 + 2 else p.1 - 2, p.2)
/-- Exchange of neighbouring columns. -/
def flipC (m : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.1, if (p.2 - m) / 2 % 2 = 0 then p.2 + 2 else p.2 - 2)

lemma flipR_inj {m : ℤ} {p q : ℤ × ℤ} (h1 : (p.1 - m) % 2 = 0) (h2 : (q.1 - m) % 2 = 0) (h : flipR m p = flipR m q) :
    p = q := by
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [flipR] at e1 e2
  refine Prod.ext ?_ e2
  split_ifs at e1 <;> omega

lemma flipC_inj {m : ℤ} {p q : ℤ × ℤ} (h1 : (p.2 - m) % 2 = 0) (h2 : (q.2 - m) % 2 = 0) (h : flipC m p = flipC m q) :
    p = q := by
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  simp only [flipC] at e1 e2
  refine Prod.ext e1 ?_
  split_ifs at e2 <;> omega

/-- Mixed parities and the full rectangle: the colours balance. -/
lemma card_rect (hbc : (a 0 + a 1) % 2 = 0) (hmix : (a 2 + a 0) % 2 = 1) (h2 : (a 2 : ℤ) + a 0 + |M| ≤ a 1) :
    (tarS a M).card ≤ (srcS a M).card := by
  have hM := abs_le.1 (le_refl |M|)
  by_cases hb : a 0 % 2 = 1
  · refine card_le_card_of_injOn (flipR ((a 1 : ℤ) - a 0)) (fun p hp => ?_) fun p hp q hq h => ?_
    · rw [mem_coe, tar_iff] at hp
      rw [mem_coe, src_iff]
      simp only [flipR]
      split_ifs <;> omega
    · rw [mem_coe, tar_iff] at hp hq
      exact flipR_inj (by omega) (by omega) h
  · refine card_le_card_of_injOn (flipC (M - a 2)) (fun p hp => ?_) fun p hp q hq h => ?_
    · rw [mem_coe, tar_iff] at hp
      rw [mem_coe, src_iff]
      simp only [flipC]
      split_ifs <;> omega
    · rw [mem_coe, tar_iff] at hp hq
      exact flipC_inj (by omega) (by omega) h

set_option maxHeartbeats 800000 in
/-- Mixed parities without the full rectangle: there are more targets. -/
lemma card_no_rect (ha : ∀ i, 1 ≤ a i) (hbc : (a 0 + a 1) % 2 = 0) (hmix : (a 2 + a 0) % 2 = 1) (h01 : a 0 ≤ a 1)
    (h2 : (a 1 : ℤ) < a 2 + a 0 + |M|) (hV : (sSite a M).Nonempty) : (srcS a M).card < (tarS a M).card := by
  obtain ⟨p₀, hp₀⟩ := hV
  rw [mem_sSite, mem_pairSite] at hp₀
  have a0 := ha 0
  have a2 := ha 2
  have hM : |M| = M ∧ 0 ≤ M ∨ |M| = -M ∧ M ≤ 0 := by
    rcases le_total 0 M with h | h
    · exact Or.inl ⟨abs_of_nonneg h, h⟩
    · exact Or.inr ⟨abs_of_nonpos h, h⟩
  by_cases hb : a 0 % 2 = 1
  · -- the row and the column of the missed target
    obtain ⟨x, k, hx, hk, ho⟩ : ∃ x k : ℤ, (k = x ∨ k = -x) ∧ (x, k) ∈ tarS a M ∧ (x - ((a 1 : ℤ) - a 0)) / 2 % 2 = 1 := by
      simp only [tar_iff]
      rcases hM with ⟨h, h'⟩ | ⟨h, h'⟩
      · by_cases c1 : M - a 2 ≤ (a 1 : ℤ) - a 0 + 2
        · exact ⟨(a 1 : ℤ) - a 0 + 2, (a 1 : ℤ) - a 0 + 2, by omega⟩
        by_cases c2 : (M - a 2 - ((a 1 : ℤ) - a 0)) / 2 % 2 = 1
        · exact ⟨M - a 2, M - a 2, by omega⟩
        · exact ⟨M - a 2 + 2, M - a 2 + 2, by omega⟩
      · by_cases c1 : -M - a 2 ≤ (a 1 : ℤ) - a 0 + 2
        · exact ⟨(a 1 : ℤ) - a 0 + 2, -((a 1 : ℤ) - a 0 + 2), by omega⟩
        by_cases c2 : (-M - a 2 - ((a 1 : ℤ) - a 0)) / 2 % 2 = 1
        · exact ⟨-M - a 2, -(-M - a 2), by omega⟩
        · exact ⟨-M - a 2 + 2, -(-M - a 2 + 2), by omega⟩
    refine card_lt_of_miss (flipR ((a 1 : ℤ) - a 0)) (fun p hp => ?_) (fun p hp q hq h => ?_) hk fun p hp h => ?_
    · rw [src_iff] at hp
      rw [tar_iff]
      simp only [flipR]
      split_ifs <;> omega
    · rw [src_iff] at hp hq
      exact flipR_inj (by omega) (by omega) h
    · rw [src_iff] at hp
      have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      simp only [flipR] at e1 e2
      split_ifs at e1 <;> omega
  · obtain ⟨x, k, hk, ho⟩ : ∃ x k : ℤ, (x, k) ∈ tarS a M ∧ (k = x ∧ (k - (M - a 2)) / 2 % 2 = 0 ∨
        k = -x ∧ (k - (M - a 2)) / 2 % 2 = 1) := by
      simp only [tar_iff]
      rcases hM with ⟨h, h'⟩ | ⟨h, h'⟩
      · by_cases c1 : (a 1 : ℤ) - a 0 ≤ M - a 2
        · exact ⟨M - a 2, M - a 2, by omega⟩
        by_cases c2 : ((a 1 : ℤ) - a 0 - (M - a 2)) / 2 % 2 = 0
        · exact ⟨(a 1 : ℤ) - a 0, (a 1 : ℤ) - a 0, by omega⟩
        · exact ⟨(a 1 : ℤ) - a 0 + 2, (a 1 : ℤ) - a 0 + 2, by omega⟩
      · by_cases c1 : (a 1 : ℤ) - a 0 ≤ -M - a 2
        · exact ⟨-M - a 2, -(-M - a 2), by omega⟩
        by_cases c2 : ((a 1 : ℤ) - a 0 - (-M - a 2)) / 2 % 2 = 0
        · exact ⟨(a 1 : ℤ) - a 0, -((a 1 : ℤ) - a 0), by omega⟩
        · exact ⟨(a 1 : ℤ) - a 0 + 2, -((a 1 : ℤ) - a 0 + 2), by omega⟩
    refine card_lt_of_miss (flipC (M - a 2)) (fun p hp => ?_) (fun p hp q hq h => ?_) hk fun p hp h => ?_
    · rw [src_iff] at hp
      rw [tar_iff]
      simp only [flipC]
      split_ifs <;> omega
    · rw [src_iff] at hp hq
      exact flipC_inj (by omega) (by omega) h
    · rw [src_iff] at hp
      have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      simp only [flipC] at e1 e2
      obtain ⟨⟨-, -, -, -, -, q1, q2⟩, ⟨-, -, q3⟩, q4⟩ := hp
      clear hp₀ hM hk hbc hmix h01 h2 a0 a2 hb h
      rcases ho with ⟨o1, o2⟩ | ⟨o1, o2⟩ <;> split_ifs at e2 <;> omega

/-- **The criterion.** -/
theorem uz_inj_iff (ha : ∀ i, 1 ≤ a i) (hbc : (a 0 + a 1) % 2 = 0) (h01 : a 0 ≤ a 1) (hV : V a M ≠ ⊥) :
    V a M ⊓ LinearMap.ker (op (uT a 2)) = ⊥ ↔ (a 0 + a 2) % 2 = 1 ∧ (a 2 : ℤ) + a 0 + |M| ≤ a 1 := by
  have hS := site_of_V hV
  rw [← nu_zero_iff]
  by_cases hmix : (a 2 + a 0) % 2 = 1
  · have h := nu_mixed hbc hmix hS
    constructor
    · intro h0
      refine ⟨by omega, ?_⟩
      by_contra h2
      have := card_no_rect ha hbc hmix h01 (not_le.1 h2) hS
      omega
    · rintro ⟨-, h2⟩
      have := card_rect hbc hmix h2
      omega
  · constructor
    swap
    · rintro ⟨h, -⟩; omega
    intro h0
    exfalso
    obtain ⟨τ, k1, k2, hpar⟩ := exists_sort (a := a) hbc (by omega)
    have h3 : V (a ∘ τ) M ≠ ⊥ := fun h => hV (by
      rw [Submodule.eq_bot_iff] at h ⊢
      intro v hv
      have := h _ ((V_relabel τ v).2 hv)
      exact (LinearEquiv.map_eq_zero_iff _).1 this)
    have p0 := hpar (τ 0)
    have p1 := hpar (τ 1)
    have p2 := hpar (τ 2)
    have q1 : ((a ∘ τ) 0 + (a ∘ τ) 1) % 2 = 0 := by simp only [Function.comp_apply]; omega
    have q2 : ((a ∘ τ) 2 + (a ∘ τ) 0) % 2 = 0 := by simp only [Function.comp_apply]; omega
    have h4 := nu_pos_equal (a := a ∘ τ) (M := M) (fun i => ha (τ i)) q1 q2 k1 k2 (site_of_V h3)
    have h5 := nu_perm (a := a) τ M
    rw [h5, h0] at h4
    exact lt_irrefl _ h4

end PForm

end ThreeSpin

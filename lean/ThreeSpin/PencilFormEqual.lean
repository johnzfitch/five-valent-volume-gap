/-
Helpers for `ThreeSpin.PencilForm`: the lower bound of the rank of `ℒ(H)` away from the lattice from the
sources above the first row (`rank_ge_rows`), and Theorem A.1 for equal parities with `A ≤ B ≤ C`.
-/
import ThreeSpin.PencilFormLower
import ThreeSpin.PencilFormUpper

namespace ThreeSpin

namespace PForm

open Finset Matrix Module VolumeGap VolumeGap.Racah VolumeGap.PencilAux

local notation "op" => toEuclideanLin

variable {a : Fin 3 → ℕ} {M : ℤ}

lemma xl_ne {b c : ℕ} {x : ℤ} (h1 : (b : ℤ) - c < x) (h2 : (c : ℤ) - b < x) (h3 : x ≤ b + c)
    (h4 : (x - b - c) % 2 = 0) : (xl b c x : ℂ) ≠ 0 := by
  have hx : (2 : ℤ) ≤ x := by omega
  have hx' : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have h1' : (b : ℝ) - c < x := by exact_mod_cast h1
  have h2' : (c : ℝ) - b < x := by exact_mod_cast h2
  have h3' : (x : ℝ) ≤ b + c := by exact_mod_cast h3
  rw [Complex.ofReal_ne_zero, xl]
  refine (Real.sqrt_pos.2 (div_pos (_root_.mul_pos ?_ ?_) ?_)).ne' <;> nlinarith

variable (a M) in
/-- The sources above the first row. -/
def upS : Finset (ℤ × ℤ) := (sSite a M).filter fun p => cl p = false ∧ |(a 0 : ℤ) - a 1| < p.1

lemma mem_upS {p : ℤ × ℤ} : p ∈ upS a M ↔ p ∈ sSite a M ∧ cl p = false ∧ |(a 0 : ℤ) - a 1| < p.1 := by
  rw [upS, mem_filter]

lemma down_mem (hbc : (a 0 + a 1) % 2 = 0) {p : ℤ × ℤ} (hp : p ∈ upS a M) :
    (p.1 - 2, p.2) ∈ sSite a M ∧ cl (p.1 - 2, p.2) = true := by
  obtain ⟨h1, h2, h3⟩ := mem_upS.1 hp
  obtain ⟨h4, h5⟩ := mem_sSite.1 h1
  rw [mem_pairSite] at h4
  have h6 := abs_lt.1 h3
  simp only [cl, decide_eq_false_iff_not] at h2
  refine ⟨mem_sSite.2 ⟨mem_pairSite.2 ?_, h5⟩, ?_⟩
  · dsimp only; omega
  · simp only [cl, decide_eq_true_eq]; omega

/-- **The bound from the rows above the first one.** -/
theorem rank_ge_rows (hbc : (a 0 + a 1) % 2 = 0) {H : ℂ} (hH : Off a H) {σ : ℂ} (hσ : σ = H + (M : ℂ) / 2 - 1) :
    2 * (upS a M).card ≤ (Matrix.of fun p q : sSite a M => Nf a M σ p.1 q.1).rank := by
  classical
  let c : upS a M → sSite a M := fun p => ⟨p.1, (mem_upS.1 p.2).1⟩
  let d : upS a M → sSite a M := fun p => ⟨(p.1.1 - 2, p.1.2), (down_mem hbc p.2).1⟩
  have hc : ∀ p, cl (c p).1 = false := fun p => (mem_upS.1 p.2).2.1
  have hd : ∀ p, cl (d p).1 = true := fun p => (down_mem hbc p.2).2
  have h := rank_two_blocks (σ := σ) d c c d hd hc hc hd
  have hxl : ∀ p : upS a M, (xl (a 0) (a 1) p.1.1 : ℂ) ≠ 0 := by
    intro p
    obtain ⟨h1, h2, h3⟩ := mem_upS.1 p.2
    have h4 := (mem_sSite.1 h1).1
    rw [mem_pairSite] at h4
    have h6 := abs_lt.1 h3
    exact xl_ne (by omega) (by omega) (by omega) (by omega)
  have b1 : (Matrix.of fun i j => Nf a M σ (d i).1 (c j).1).rank = Fintype.card (upS a M) := by
    refine rank_of_inj _ fun w hw => ?_
    by_contra hne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
    obtain ⟨i, hi, hmin⟩ := exists_min_image (univ.filter fun p => w p ≠ 0) (fun p : upS a M => p.1.1)
      ⟨i₀, by simpa using hi₀⟩
    rw [mem_filter] at hi
    have h1 := congrFun hw i
    rw [mulVec, dotProduct, sum_eq_single i (fun j _ hj => ?_) (by simp), Pi.zero_apply] at h1
    · refine hi.2 ((mul_eq_zero.1 h1).resolve_left ?_)
      obtain ⟨u, v, r, q, e1, e2, e3, e4, -, -⟩ := site_nat (c i).2
      obtain ⟨-, -, -, -, o5, -⟩ := off_ne hH (c i).2 e1 e2 e3 e4 hσ
      have h2 := hc i
      simp only [cl, decide_eq_false_iff_not] at h2
      have hu : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => h2 (by
        have h4 := (mem_pairSite.1 (mem_sSite.1 (c i).2).1); omega)
      have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => h2 (by omega)
      have cu : (((c i).1.1 : ℂ) + (c i).1.2) / 2 = u := by rw [e1, e2]; push_cast; ring
      have cv : (((c i).1.1 : ℂ) - (c i).1.2) / 2 = v := by rw [e1, e2]; push_cast; ring
      have e : Nf a M σ (d i).1 (c i).1 = 1 / 2 * ((xl (a 0) (a 1) (c i).1.1 : ℂ) * (u * v * (v + σ + 1))) := by
        unfold Nf
        rw [cu, cv, ite_eq_right (fun h' => by
          have := congrArg Prod.fst h'; simp only [c, d] at this; omega), ite_eq_left rfl]
      change Nf a M σ (d i).1 (c i).1 ≠ 0
      rw [e]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (hxl i) (mul_ne_zero (mul_ne_zero hu hv) o5))
    · by_cases h0 : w j = 0
      · rw [h0, mul_zero]
      have h2 := hmin j (by simpa using h0)
      have h3 : j.1 ≠ i.1 := fun h => hj (Subtype.ext h)
      have : Nf a M σ (d i).1 (c j).1 = 0 := by
        unfold Nf
        simp only [c, d, Prod.mk.injEq]
        rw [ite_eq_right (by omega), ite_eq_right, ite_eq_right (by omega), ite_eq_right (by omega)]
        rintro ⟨h4, h5⟩
        exact h3 (Prod.ext (by omega) h5.symm)
      change Nf a M σ (d i).1 (c j).1 * w j = 0
      rw [this, zero_mul]
  have b2 : (Matrix.of fun i j => Nf a M σ (c i).1 (d j).1).rank = Fintype.card (upS a M) := by
    refine rank_of_inj _ fun w hw => ?_
    by_contra hne
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hne
    obtain ⟨i, hi, hmax⟩ := exists_max_image (univ.filter fun p => w p ≠ 0) (fun p : upS a M => p.1.1)
      ⟨i₀, by simpa using hi₀⟩
    rw [mem_filter] at hi
    have h1 := congrFun hw i
    rw [mulVec, dotProduct, sum_eq_single i (fun j _ hj => ?_) (by simp), Pi.zero_apply] at h1
    · refine hi.2 ((mul_eq_zero.1 h1).resolve_left ?_)
      obtain ⟨u, v, r, q, e1, e2, e3, e4, -, -⟩ := site_nat (d i).2
      obtain ⟨-, -, -, o4, -⟩ := off_ne hH (d i).2 e1 e2 e3 e4 hσ
      have cu : (((d i).1.1 : ℂ) + (d i).1.2) / 2 = u := by rw [e1, e2]; push_cast; ring
      have hx : (d i).1.1 + 2 = i.1.1 := by simp only [d]; ring
      have e : Nf a M σ (c i).1 (d i).1 = 1 / 2 * ((xl (a 0) (a 1) i.1.1 : ℂ) * (σ - u)) := by
        unfold Nf
        rw [cu, hx, ite_eq_left rfl]
      change Nf a M σ (c i).1 (d i).1 ≠ 0
      rw [e]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (hxl i) o4)
    · by_cases h0 : w j = 0
      · rw [h0, mul_zero]
      have h2 := hmax j (by simpa using h0)
      have h3 : j.1 ≠ i.1 := fun h => hj (Subtype.ext h)
      have : Nf a M σ (c i).1 (d j).1 = 0 := by
        have hij : ¬(i.1.1 = j.1.1 - 2 + 2 ∧ i.1.2 = j.1.2) :=
          fun ⟨h4, h5⟩ => h3 (Prod.ext (by omega) h5.symm)
        have k1 : i.1 ≠ (j.1.1 - 2 + 2, j.1.2) := fun h => by
          have h4 : i.1.1 = j.1.1 - 2 + 2 := congrArg Prod.fst h
          have h5 : i.1.2 = j.1.2 := by rw [h]
          exact hij ⟨h4, h5⟩
        have k2 : i.1 ≠ (j.1.1 - 2 - 2, j.1.2) := fun h => by have := congrArg Prod.fst h; dsimp only at this; omega
        have k3 : i.1 ≠ (j.1.1 - 2, j.1.2 - 2) := fun h => by have := congrArg Prod.fst h; dsimp only at this; omega
        have k4 : i.1 ≠ (j.1.1 - 2, j.1.2 + 2) := fun h => by have := congrArg Prod.fst h; dsimp only at this; omega
        unfold Nf
        simp only [c, d]
        rw [ite_eq_right k1, ite_eq_right k2, ite_eq_right k3, ite_eq_right k4]
      change Nf a M σ (c i).1 (d j).1 * w j = 0
      rw [this, zero_mul]
  rw [b1, b2, Fintype.card_coe] at h
  omega

/-- The sources and the targets among the sites. -/
lemma card_colour (hbc : (a 0 + a 1) % 2 = 0) :
    ((sSite a M).filter fun p => cl p = false).card = (raySource (a 0) (a 1) (a 2) M).card ∧
      ((sSite a M).filter fun p => cl p = true).card = (rayTarget (a 0) (a 1) (a 2) M).card := by
  constructor
  all_goals
    refine card_bij (fun p _ => (p.1, -p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_) fun p hp => ⟨(p.1, -p.2), ?_, ?_⟩
  all_goals first
    | (simp; done)
    | exact Prod.ext (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h)
    | (simp only [mem_filter, mem_sSite, mem_pairSite, cl, raySource, rayTarget, mem_raySite,
        decide_eq_true_eq, decide_eq_false_iff_not] at hp ⊢; omega)

/-- The sources of the first row. -/
lemma card_src_le (hbc : (a 0 + a 1) % 2 = 0) (h2 : a 0 ≤ a 1) (hpar : (a 2 + a 0 + a 1 + M) % 2 = 0) :
    ((sSite a M).filter fun p => cl p = false).card ≤ (upS a M).card + rayH (a 0) (a 1) (a 2) M := by
  rw [← card_filter_add_card_filter_not (s := (sSite a M).filter fun p => cl p = false)
    fun p => |(a 0 : ℤ) - a 1| < p.1]
  refine add_le_add (le_of_eq ?_) ?_
  · rw [filter_filter]; rfl
  · unfold rayH
    refine card_le_card_of_injOn (fun p => -p.2) (fun p hp => ?_) fun p hp q hq h => ?_
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_sSite, mem_pairSite, cl,
        decide_eq_false_iff_not, mem_Icc, abs_lt] at hp ⊢
      omega
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_filter, mem_sSite, mem_pairSite, abs_lt] at hp hq h
      exact Prod.ext (by omega) (by omega)

/-- **Theorem A.1** for equal parities and `A ≤ B ≤ C`, away from the lattice and the points above it. -/
theorem rank_equal (hbc : (a 0 + a 1) % 2 = 0) (hab : (a 2 + a 0) % 2 = 0) (h1 : a 2 ≤ a 0) (h2 : a 0 ≤ a 1)
    {H : ℂ} (hH : Off a H) :
    finrank ℂ ↥((V a M).map (op (uT a 2))) ≤ finrank ℂ ↥((V a M).map (op (lM a H))) := by
  by_cases hpar : (a 2 + a 0 + a 1 + M) % 2 = 0
  swap
  · rw [V_eq_bot_of_parity hpar, Submodule.map_bot, Submodule.map_bot]
  rw [rank_lM hH rfl, (rank_uT hbc).1]
  refine le_trans ?_ (rank_ge_rows hbc hH rfl)
  have e1 := (ray_nullity (a 0) (a 1) (a 2) M hbc hpar).2 hab h1 h2
  have e8 : (rayMatrix (a 0) (a 1) (a 2) M).rank +
      finrank ℝ (LinearMap.ker (toLin' (rayMatrix (a 0) (a 1) (a 2) M))) =
      (raySite (a 0) (a 1) (a 2) M).card := by
    have h := (toLin' (rayMatrix (a 0) (a 1) (a 2) M)).finrank_range_add_finrank_ker
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe] at h
    exact h
  have e2 : (raySource (a 0) (a 1) (a 2) M).card + (rayTarget (a 0) (a 1) (a 2) M).card =
      (raySite (a 0) (a 1) (a 2) M).card := by
    rw [raySource, rayTarget, ← card_filter_add_card_filter_not (s := raySite (a 0) (a 1) (a 2) M)
      fun p => (p.1 + p.2) / 2 % 2 = 1]
    congr 2
    exact filter_congr fun p _ => by omega
  obtain ⟨e3, -⟩ := card_colour (M := M) hbc
  have e4 := card_src_le (M := M) hbc h2 hpar
  omega

end PForm

end ThreeSpin

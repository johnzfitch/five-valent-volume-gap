/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: the tuples that need no computation, and
the reduction of the claim to the tuples of the checker.
-/
import VolumeGap.Permute
import VolumeGap.StarkWindows
import VolumeGap.EqualWeightsBoundedMain
import VolumeGap.BoundedLegsKernel
import VolumeGap.HeronStarkSharp
import VolumeGap.SmallRangeCode
import Mathlib.Data.Fin.Tuple.Sort

namespace VolumeGap.SmallRange

/-- The gap of the grid. -/
def Gp (S a b c d : ℕ) : Prop := GapAtLeast (gridMatrix 2 2 S a b c d) 4.5579607

variable {S a b c d : ℕ}

/-! ### Permutations -/

lemma Gp.perm {f : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) (h : Gp S (f (σ 0)) (f (σ 1)) (f (σ 2)) (f (σ 3))) :
    Gp S (f 0) (f 1) (f 2) (f 3) := (gap_perm S f σ _).1 h

lemma Gp.swap (h : Gp S a b c d) : Gp S b a c d := by
  refine Gp.perm (f := ![b, a, c, d]) (Equiv.swap 0 1) ?_
  have e0 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by decide
  have e1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have e2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have e3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  rw [e0, e1, e2, e3]; exact h
lemma Gp.mid (h : Gp S a b c d) : Gp S a c b d := by
  refine Gp.perm (f := ![a, c, b, d]) (Equiv.swap 1 2) ?_
  have e0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have e1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have e2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have e3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  rw [e0, e1, e2, e3]; exact h
lemma Gp.last (h : Gp S a b c d) : Gp S a b d c := by
  refine Gp.perm (f := ![a, b, d, c]) (Equiv.swap 2 3) ?_
  have e0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have e1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have e2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have e3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  rw [e0, e1, e2, e3]; exact h

/-! ### Tuples without computation -/

lemma gp_empty (h : ∀ p, p ∉ gridSite S a b c d) : Gp S a b c d :=
  gapAtLeast_of_eq_zero (M := gridMatrix 2 2 S a b c d) (fun p _ => absurd p.2 (h p.1)) 4.5579607

lemma gp_one (hS : 2 ≤ S) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (h : d = 1) : Gp S a b c d := by
  have := ladder_gap hS (a := ![a, b, c, d]) (by intro i; fin_cases i <;> assumption) ⟨3, h⟩
  refine fun μ hμ h0 => le_trans ?_ (this μ hμ h0)
  split_ifs
  · have h1 : (1.4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  · norm_num

lemma gp_three (hS : 1 ≤ S) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (ha' : a ≤ 6) (hb' : b ≤ 6) (hc' : c ≤ 6) :
    Gp S a b c d :=
  (bounded_legs_gap_pos boundedLegsCheck (a := ![a, b, c, d]) hS (by intro i; fin_cases i <;> assumption) 3
    (by intro i hi; fin_cases i <;> [exact ha'; exact hb'; exact hc'; exact absurd rfl hi])).1

lemma gp_closed (hS : 6 ≤ S) {κ : Bool} (hκ : ColourClosed S a b c d κ) (h : (min a b + min c d) % 2 = 1 ∨ min a b = 1 ∨ min c d = 1) :
    Gp S a b c d := by
  refine fun μ hμ h0 => le_trans ?_ ((closed_region hκ h).2 μ hμ h0)
  have hS' : (6 : ℝ) ≤ S := by exact_mod_cast hS
  have hπ := Real.pi_lt_d2
  have hπ0 := Real.pi_pos
  have h1 : (2 : ℝ) ≤ √(2 * ((S : ℝ) / 2) * ((S : ℝ) / 2 + 1) / Real.pi) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hπ0]
    nlinarith
  linarith

/-- For even `S` the grids of mixed parity are closed. -/
lemma gp_mixed (hS : 6 ≤ S) (hE : S % 2 = 0) (h1 : (a + b) % 2 = 0) (h2 : (c + d) % 2 = 0) (h3 : (a + c) % 2 = 1) : Gp S a b c d := by
  have hs : Even (![a, b, c, d] 0 + ![a, b, c, d] 1 + ![a, b, c, d] 2 + ![a, b, c, d] 3) := by
    change Even (a + b + c + d); rw [Nat.even_iff]; omega
  obtain ⟨π, ⟨κ, hκ⟩, hπ⟩ := (closedCase_iff (Nat.even_iff.2 hE) hs).2 (by
    rintro (h | h)
    · have e0 : Even a := h 0
      have e2 : Even c := h 2
      rw [Nat.even_iff] at e0 e2; omega
    · have e0 : Odd a := (h 0).1
      have e2 : Odd c := (h 2).1
      rw [Nat.odd_iff] at e0 e2; omega)
  exact Gp.perm (f := ![a, b, c, d]) π (gp_closed hS hκ hπ)

lemma odd_iff {n : ℕ} : odd n = true ↔ n % 2 = 1 := by
  unfold odd; exact ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => by change Nat.beq (n % 2) 1 = true; rw [h]; rfl⟩

lemma dist_val (a b : ℕ) : dist a b = (a - b) + (b - a) := rfl

lemma clo_iff : clo S a b c d = true ↔ (min a b + min c d) % 2 = 1 ∧
    ((c + d ≤ dist a b + S ∧ ((a + b) % 2 = 1 ∨ S ≤ dist a b + dist c d)) ∨
      (a + b ≤ dist c d + S ∧ (¬(a + b) % 2 = 1 ∨ S ≤ dist a b + dist c d))) := by
  have hle : ∀ m n : ℕ, Nat.ble m n = true ↔ m ≤ n := fun m n => ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
  unfold clo
  have f : ∀ (n : ℕ) (k : ℕ → Bool), frc n k = k n := fun n k => rfl
  simp only [f, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hle, ← Bool.not_eq_true, odd_iff]
  exact Iff.rfl

/-- A colour class is closed if no neighbour of a site leaves the region. -/
lemma closed_of (hs : (a + b + c + d + S) % 2 = 0) (κ : Bool) (H : ∀ x y x' y' : ℤ, (x, y) ∈ gridSite S a b c d →
      ((x + y - S) / 2 % 2 = 0 ↔ κ = true) →
      ((a : ℤ) - b ≤ x' ∧ (b : ℤ) - a ≤ x' ∧ x' ≤ a + b ∧ (c : ℤ) - d ≤ y' ∧ (d : ℤ) - c ≤ y' ∧ y' ≤ c + d) →
      ((x' = x + 2 ∧ y' = y) ∨ (x' = x - 2 ∧ y' = y) ∨ (x' = x ∧ y' = y + 2) ∨ (x' = x ∧ y' = y - 2)) →
        x' - y' ≤ S ∧ y' - x' ≤ S ∧ (S : ℤ) ≤ x' + y') : ColourClosed S a b c d κ := by
  rintro ⟨x, y⟩ hp hc ⟨x', y'⟩ hq hn
  unfold pairRect at hq
  simp only [Set.mem_ofPred_eq, abs_le] at hq
  simp only [Prod.mk.injEq] at hn
  obtain ⟨⟨q1, q2⟩, q3, q4, ⟨q5, q6⟩, q7, q8⟩ := hq
  have r2 : (b : ℤ) - a ≤ x' := by linarith
  have r1 : (a : ℤ) - b ≤ x' := by linarith
  have r3 : (d : ℤ) - c ≤ y' := by linarith
  have r4 : (c : ℤ) - d ≤ y' := by linarith
  have h1 := H x y x' y' hp (by rw [← hc]; unfold gridColour; simp) ⟨r1, r2, q3, r4, r3, q7⟩ hn
  refine mem_gridSite.2 ⟨⟨r1, r2, q3, q4⟩, ⟨r4, r3, q7, q8⟩, h1.1, h1.2.1, h1.2.2, ?_⟩
  dsimp only
  clear H hp hc hn h1 q1 q2 q3 q5 q6 q7 r1 r2 r3 r4
  omega

/-- The corners: in terms of `m = |a - b|`, `n = |c - d|`. -/
lemma clo_pts {x y x' y' A B m n S : ℤ} (hS : S % 2 = 1) (hp1 : m ≤ x) (hp2 : x ≤ A) (hp3 : (x - A) % 2 = 0) (hp4 : n ≤ y)
    (hp5 : y ≤ B) (hp6 : (y - B) % 2 = 0) (hp7 : x - y ≤ S) (hp8 : y - x ≤ S) (hp9 : S ≤ x + y) (hAB : (A + B) % 2 = 1)
    (hq1 : m ≤ x') (hq2 : x' ≤ A) (hq3 : n ≤ y') (hq4 : y' ≤ B)
    (hn : (x' = x + 2 ∧ y' = y) ∨ (x' = x - 2 ∧ y' = y) ∨ (x' = x ∧ y' = y + 2) ∨ (x' = x ∧ y' = y - 2)) :
    (B ≤ m + S → A % 2 = 1 → (x + y - S) / 2 % 2 = 1 → x' - y' ≤ S ∧ y' - x' ≤ S ∧ S ≤ x' + y') ∧
    (B ≤ m + S → S ≤ m + n → A % 2 = 0 → (x + y - S) / 2 % 2 = 0 → x' - y' ≤ S ∧ y' - x' ≤ S ∧ S ≤ x' + y') ∧
    (A ≤ n + S → A % 2 = 0 → (x + y - S) / 2 % 2 = 1 → x' - y' ≤ S ∧ y' - x' ≤ S ∧ S ≤ x' + y') ∧
    (A ≤ n + S → S ≤ m + n → A % 2 = 1 → (x + y - S) / 2 % 2 = 0 → x' - y' ≤ S ∧ y' - x' ≤ S ∧ S ≤ x' + y') := by
  refine ⟨fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 => ?_⟩ <;>
    rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega

lemma gp_clo (hS : 6 ≤ S) (hO : S % 2 = 1) (hs : (a + b + c + d) % 2 = 1) (h : clo S a b c d = true) : Gp S a b c d := by
  obtain ⟨h0, h⟩ := clo_iff.1 h
  have hm : (dist a b : ℤ) = |(a : ℤ) - b| := by
    rw [dist_val]
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have hn' : (dist c d : ℤ) = |(c : ℤ) - d| := by
    rw [dist_val]
    rcases le_total c d with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have pts := fun (x y x' y' : ℤ) (hp : (x, y) ∈ gridSite S a b c d)
      (hq : (a : ℤ) - b ≤ x' ∧ (b : ℤ) - a ≤ x' ∧ x' ≤ a + b ∧ (c : ℤ) - d ≤ y' ∧ (d : ℤ) - c ≤ y' ∧ y' ≤ c + d)
      (hn : (x' = x + 2 ∧ y' = y) ∨ (x' = x - 2 ∧ y' = y) ∨ (x' = x ∧ y' = y + 2) ∨ (x' = x ∧ y' = y - 2)) => by
    obtain ⟨⟨m1, m2, m3, m4⟩, ⟨m5, m6, m7, m8⟩, m9, m10, m11, m12⟩ := mem_gridSite.1 hp
    exact clo_pts (S := S) (A := (a : ℤ) + b) (B := (c : ℤ) + d) (m := dist a b) (n := dist c d) (by omega)
      (by rw [hm]; exact abs_le.2 ⟨by linarith, m1⟩) m3 (by rw [← sub_sub]; exact m4) (by rw [hn']; exact abs_le.2 ⟨by linarith, m5⟩) m7
      (by rw [← sub_sub]; exact m8) m9 m10 m11 (by omega) (by rw [hm]; exact abs_le.2 ⟨by linarith, hq.1⟩) hq.2.2.1
      (by rw [hn']; exact abs_le.2 ⟨by linarith, hq.2.2.2.1⟩) hq.2.2.2.2.2 hn
  have hs' : (a + b + c + d + S) % 2 = 0 := by omega
  have key : ∃ κ, ColourClosed S a b c d κ := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : (c : ℤ) + d ≤ dist a b + S := by exact_mod_cast h1
      by_cases ho : (a + b) % 2 = 1
      · refine ⟨false, closed_of hs' _ fun x y x' y' hp hc hq hn => (pts x y x' y' hp hq hn).1 h1' (by omega) ?_⟩
        simp only [Bool.false_eq_true, iff_false] at hc; omega
      · refine ⟨true, closed_of hs' _ fun x y x' y' hp hc hq hn => (pts x y x' y' hp hq hn).2.1 h1'
          (by exact_mod_cast h2.resolve_left ho) (by omega) ?_⟩
        simpa using hc
    · have h1' : (a : ℤ) + b ≤ dist c d + S := by exact_mod_cast h1
      by_cases ho : (a + b) % 2 = 1
      · refine ⟨true, closed_of hs' _ fun x y x' y' hp hc hq hn => (pts x y x' y' hp hq hn).2.2.2 h1'
          (by exact_mod_cast h2.resolve_left (not_not.2 ho)) (by omega) ?_⟩
        simpa using hc
      · refine ⟨false, closed_of hs' _ fun x y x' y' hp hc hq hn => (pts x y x' y' hp hq hn).2.2.1 h1' (by omega) ?_⟩
        simp only [Bool.false_eq_true, iff_false] at hc; omega
  obtain ⟨κ, hκ⟩ := key
  exact gp_closed hS hκ (Or.inl h0)

/-! ### The reduction -/

/-- What the checker proves for `S`. -/
def Chk (S : ℕ) : Prop := ∀ a z u v : ℕ, 2 ≤ a → a ≤ z → z ≤ 38 → a ≤ u → u ≤ v → v ≤ 38 → (a + z + u + v + S) % 2 = 0 →
  ((z - a) % 2 = 0 ∨ S % 2 = 1) → need S a z u v = true → Gp S u v a z

lemma need_iff {S a z u v : ℕ} : need S a z u v = true ↔ a ≤ u ∧
    (((a + z) % 2 = 1 ∧ (a + u) % 2 = 1 ∧ v ≤ z) ∨ (¬(a + z) % 2 = 1 ∧ (a + u) % 2 = 1 ∧ S % 2 = 1 ∧ z ≤ v) ∨
      (¬(a + z) % 2 = 1 ∧ ¬(a + u) % 2 = 1 ∧ z ≤ u)) ∧ (7 ≤ v ∧ (7 ≤ u ∨ 7 ≤ z)) ∧
    (v ≤ a + z + (u + S) ∧ z ≤ a + v + (u + S) ∧ S ≤ a + z + (u + v)) ∧
    (¬S % 2 = 1 ∨ ¬(clo S u v a z = true ∨ clo S a u z v = true ∨ clo S a v z u = true)) := by
  have hle : ∀ m n : ℕ, Nat.ble m n = true ↔ m ≤ n := fun m n => ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
  have hc : ∀ b x y : Bool, cond b x y = true ↔ (b = true ∧ x = true) ∨ (¬b = true ∧ y = true) := by decide
  unfold need
  simp only [hc, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', hle, ← Bool.not_eq_true, odd_iff]
  have e1 : ∀ m n, Nat.add m n = m + n := fun _ _ => rfl
  simp only [e1]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, by rcases h2 with h | ⟨h, h' | h'⟩ <;> [exact Or.inl h; exact Or.inr (Or.inl ⟨h, h'⟩); exact Or.inr (Or.inr ⟨h, h'⟩)],
      h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, by rcases h2 with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> [exact Or.inl h; exact Or.inr ⟨h, Or.inl h'⟩; exact Or.inr ⟨h, Or.inr h'⟩],
      h3, h4, h5⟩

/-- The tuples in the order of the checker. -/
lemma gp_core {S a z u v : ℕ} (H : Chk S) (hS : 6 ≤ S) (ha : 1 ≤ a) (haz : a ≤ z) (hz : z ≤ 38) (hau : a ≤ u) (huv : u ≤ v)
    (hv : v ≤ 38) (hs : (a + z + u + v + S) % 2 = 0) (h0 : (z - a) % 2 = 0 ∨ S % 2 = 1)
    (hcase : ((a + z) % 2 = 1 ∧ (a + u) % 2 = 1 ∧ v ≤ z) ∨ (¬(a + z) % 2 = 1 ∧ (a + u) % 2 = 1 ∧ S % 2 = 1 ∧ z ≤ v) ∨
      (¬(a + z) % 2 = 1 ∧ ¬(a + u) % 2 = 1 ∧ z ≤ u)) : Gp S u v a z := by
  by_cases h1 : a = 1
  · exact (gp_one (by omega) (by omega) (by omega) (by omega) ha h1).last
  by_cases h7 : 7 ≤ v ∧ (7 ≤ u ∨ 7 ≤ z)
  swap
  · by_cases hv7 : v ≤ 6
    · exact gp_three (by omega) (by omega) (by omega) ha (by omega) (by omega) hv7 (by omega)
    · -- the legs `u`, `a`, `z` are small
      have h2 : Gp S u a z v := gp_three (by omega) (by omega) ha (by omega) (by omega) (by omega) (by omega) (by omega)
      exact h2.last.mid
  by_cases ht : v ≤ a + z + (u + S) ∧ z ≤ a + v + (u + S) ∧ S ≤ a + z + (u + v)
  swap
  · refine gp_empty fun p hp => ht ?_
    obtain ⟨⟨m1, m2, m3, m4⟩, ⟨m5, m6, m7, m8⟩, m9, m10, m11, m12⟩ := mem_gridSite.1 hp
    omega
  by_cases hcl : S % 2 = 1 ∧ (clo S u v a z = true ∨ clo S a u z v = true ∨ clo S a v z u = true)
  · obtain ⟨hO, h | h | h⟩ := hcl
    · exact gp_clo hS hO (by omega) h
    · exact (gp_clo hS hO (by omega) h).swap.last.mid
    · exact (gp_clo hS hO (by omega) h).last.mid.swap.mid
  · exact H a z u v (by omega) haz hz hau huv hv hs h0 (need_iff.2 ⟨hau, hcase, h7, ht, by
      by_cases hO : S % 2 = 1
      · exact Or.inr fun h => hcl ⟨hO, h⟩
      · exact Or.inl hO⟩)

/-- The sorted tuples. -/
lemma gp_sorted {S p q r s : ℕ} (H : Chk S) (hS : 6 ≤ S) (hp : 1 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) (hs : s ≤ 38) :
    Gp S p q r s := by
  by_cases hsum : (p + q + r + s + S) % 2 = 0
  swap
  · refine gp_empty fun x hx => hsum ?_
    obtain ⟨⟨m1, m2, m3, m4⟩, ⟨m5, m6, m7, m8⟩, m9, m10, m11, m12⟩ := mem_gridSite.1 hx
    omega
  by_cases hO : S % 2 = 1
  · by_cases h1 : (p + q) % 2 = 0
    · -- the pairs `r s`, `p q`
      have := gp_core (a := p) (z := q) (u := r) (v := s) H hS hp hpq (by omega) (by omega) hrs hs (by omega) (Or.inr hO) (by omega)
      exact this.mid.swap.last.mid
    · by_cases h2 : (p + r) % 2 = 0
      · -- the pairs `q s`, `p r`
        have := gp_core (a := p) (z := r) (u := q) (v := s) H hS hp (by omega) (by omega) hpq (by omega) hs (by omega) (Or.inr hO)
          (by omega)
        exact this.mid.swap.last
      · -- the pairs `q r`, `p s`
        have := gp_core (a := p) (z := s) (u := q) (v := r) H hS hp (by omega) hs hpq hqr (by omega) (by omega) (Or.inr hO) (by omega)
        exact this.mid.swap
  · by_cases h1 : (p + q) % 2 = 0
    · by_cases h2 : (p + r) % 2 = 0
      · have := gp_core (a := p) (z := q) (u := r) (v := s) H hS hp hpq (by omega) (by omega) hrs hs (by omega) (Or.inl (by omega))
          (by omega)
        exact this.mid.swap.last.mid
      · exact gp_mixed hS (by omega) h1 (by omega) (by omega)
    · by_cases h2 : (p + r) % 2 = 0
      · exact (gp_mixed (a := p) (b := r) (c := q) (d := s) hS (by omega) h2 (by omega) (by omega)).mid
      · exact (gp_mixed (a := p) (b := s) (c := q) (d := r) hS (by omega) (by omega) (by omega) (by omega)).mid.last

/-- Any order. -/
theorem gp_all {S a b c d : ℕ} (H : Chk S) (hS : 6 ≤ S) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : a ≤ 38 ∧ b ≤ 38 ∧ c ≤ 38 ∧ d ≤ 38) : Gp S a b c d := by
  let t : Fin 4 → ℕ := ![a, b, c, d]
  have h1 : ∀ i, 1 ≤ t i := by intro i; fin_cases i <;> assumption
  have h2 : ∀ i, t i ≤ 38 := by intro i; fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
  have hm : Monotone (t ∘ Tuple.sort t) := Tuple.monotone_sort t
  exact Gp.perm (f := t) (Tuple.sort t) (gp_sorted H hS (h1 _) (hm (by decide)) (hm (by decide)) (hm (by decide)) (h2 _))

end VolumeGap.SmallRange

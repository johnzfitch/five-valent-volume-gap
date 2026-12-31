/-
"The Volume Gap at Five-Valent Vertices", Appendix E (`appD_z32.tex`): the types of the zigzags at `j₁ = 3/2`, and
the eight regimes of Lemma E.2. The final statements are in `AppE.lean`.
-/
import VolumeGap.RemainingZigzag

namespace VolumeGap

open Matrix Finset

section Types

variable {a₂ a₃ a₄ a₅ : ℕ} {δ : ℤ}

/-- The type of a zigzag: its first and its last site, in the order of `u = b + c`, are columns (C) or rows (R). -/
inductive ZigType | CR | RC | RR | CC
  deriving DecidableEq

/-- The zigzag begins with a row. -/
def ZigType.rowFirst : ZigType → Bool
  | .CR => false | .RC => true | .RR => true | .CC => false

/-- The zigzag ends with a row. -/
def ZigType.rowLast : ZigType → Bool
  | .CR => true | .RC => false | .RR => true | .CC => false

/-- The imbalance of a type. -/
def ZigType.imbalance : ZigType → ℤ
  | .CR => 0 | .RC => 0 | .RR => 1 | .CC => -1

/-- The zigzag with the row diagonal `δ` and the column diagonal `δ + 2` has the type `t`. At `j₁ = 3/2` the zigzag `0`
has `δ = -3` and the zigzag `1` has `δ = 1`. An empty zigzag has no type. -/
def IsZigType (a₂ a₃ a₄ a₅ : ℕ) (δ : ℤ) (t : ZigType) : Prop :=
  (∃ p ∈ gridDiag 3 a₂ a₃ a₄ a₅ (if t.rowFirst then δ else δ + 2),
    ∀ q ∈ zigzagSites 3 a₂ a₃ a₄ a₅ δ, p.1 + p.2 ≤ q.1 + q.2) ∧
  ∃ p ∈ gridDiag 3 a₂ a₃ a₄ a₅ (if t.rowLast then δ else δ + 2),
    ∀ q ∈ zigzagSites 3 a₂ a₃ a₄ a₅ δ, q.1 + q.2 ≤ p.1 + p.2

/-- The imbalance `#rows - #columns` of the zigzag with the row diagonal `δ`. -/
def zigImbalance (a₂ a₃ a₄ a₅ : ℕ) (δ : ℤ) : ℤ :=
  ((gridDiag 3 a₂ a₃ a₄ a₅ δ).card : ℤ) - (gridDiag 3 a₂ a₃ a₄ a₅ (δ + 2)).card

lemma mem_gridDiag {S : ℕ} {p : ℤ × ℤ} :
    p ∈ gridDiag S a₂ a₃ a₄ a₅ δ ↔ p ∈ gridSite S a₂ a₃ a₄ a₅ ∧ p.1 - p.2 = δ := mem_filter

/-- The neighbours that a type prescribes: which end of the zigzag is a row, in terms of the neighbours of the sites. -/
def ZigNeighbours (a₂ a₃ a₄ a₅ : ℕ) (δ : ℤ) (t : ZigType) : Prop :=
  (∀ x y : ℤ, (x, y) ∈ gridSite 3 a₂ a₃ a₄ a₅ →
    if t.rowFirst then x - y = δ + 2 → (x - 2, y) ∈ gridSite 3 a₂ a₃ a₄ a₅
    else x - y = δ → (x, y - 2) ∈ gridSite 3 a₂ a₃ a₄ a₅) ∧
  ∀ x y : ℤ, (x, y) ∈ gridSite 3 a₂ a₃ a₄ a₅ →
    if t.rowLast then x - y = δ + 2 → (x, y + 2) ∈ gridSite 3 a₂ a₃ a₄ a₅
    else x - y = δ → (x + 2, y) ∈ gridSite 3 a₂ a₃ a₄ a₅

lemma ZigNeighbours.isZigType {t : ZigType} (h : ZigNeighbours a₂ a₃ a₄ a₅ δ t)
    (hne : (zigzagSites 3 a₂ a₃ a₄ a₅ δ).Nonempty) : IsZigType a₂ a₃ a₄ a₅ δ t := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · obtain ⟨⟨x, y⟩, hp, hpm⟩ := exists_min_image _ (fun p : ℤ × ℤ => p.1 + p.2) hne
    refine ⟨(x, y), ?_, hpm⟩
    obtain ⟨m1, m2⟩ := mem_zigzagSites.1 hp
    have h3 := h1 x y m1
    dsimp only at m2 hpm
    rw [mem_gridDiag]
    refine ⟨m1, ?_⟩
    cases ht : t.rowFirst <;> simp only [ht, Bool.false_eq_true, ite_true, ite_false] at h3 ⊢ <;> by_contra h4
    · have h5 := hpm _ (mem_zigzagSites.2 ⟨h3 (by omega), by dsimp only; omega⟩)
      dsimp only at h5; omega
    · have h5 := hpm _ (mem_zigzagSites.2 ⟨h3 (by omega), by dsimp only; omega⟩)
      dsimp only at h5; omega
  · obtain ⟨⟨x, y⟩, hp, hpm⟩ := exists_max_image _ (fun p : ℤ × ℤ => p.1 + p.2) hne
    refine ⟨(x, y), ?_, hpm⟩
    obtain ⟨m1, m2⟩ := mem_zigzagSites.1 hp
    have h3 := h2 x y m1
    dsimp only at m2 hpm
    rw [mem_gridDiag]
    refine ⟨m1, ?_⟩
    cases ht : t.rowLast <;> simp only [ht, Bool.false_eq_true, ite_true, ite_false] at h3 ⊢ <;> by_contra h4
    · have h5 := hpm _ (mem_zigzagSites.2 ⟨h3 (by omega), by dsimp only; omega⟩)
      dsimp only at h5; omega
    · have h5 := hpm _ (mem_zigzagSites.2 ⟨h3 (by omega), by dsimp only; omega⟩)
      dsimp only at h5; omega

/-- The rows and the columns move by `(k, l)` into each other. -/
lemma card_gridDiag_le {δ δ' k l : ℤ} (h : ∀ x y : ℤ, (x, y) ∈ gridSite 3 a₂ a₃ a₄ a₅ → x - y = δ →
    (x + k, y + l) ∈ gridSite 3 a₂ a₃ a₄ a₅) (hδ : δ' = δ + k - l) :
    (gridDiag 3 a₂ a₃ a₄ a₅ δ).card ≤ (gridDiag 3 a₂ a₃ a₄ a₅ δ').card := by
  refine card_le_card_of_injOn (fun p => (p.1 + k, p.2 + l)) (fun p hp => ?_) fun p _ q _ hpq => ?_
  · obtain ⟨h1, h2⟩ := mem_gridDiag.1 hp
    exact mem_gridDiag.2 ⟨h _ _ h1 h2, by dsimp only; omega⟩
  · simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (by omega) (by omega)

lemma imbalance_CR (h : ZigNeighbours a₂ a₃ a₄ a₅ δ .CR) : zigImbalance a₂ a₃ a₄ a₅ δ = 0 := by
  obtain ⟨h1, h2⟩ := h
  simp only [ZigType.rowFirst, ZigType.rowLast, Bool.false_eq_true, ite_true, ite_false] at h1 h2
  have e1 := card_gridDiag_le (δ' := δ + 2) (k := 0) (l := -2) (δ := δ) (fun x y h3 h4 => by
    simpa [sub_eq_add_neg] using h1 x y h3 h4) (by ring)
  have e2 := card_gridDiag_le (δ' := δ) (k := 0) (l := 2) (δ := δ + 2) (fun x y h3 h4 => by
    simpa using h2 x y h3 h4) (by ring)
  unfold zigImbalance; omega

lemma imbalance_RC (h : ZigNeighbours a₂ a₃ a₄ a₅ δ .RC) : zigImbalance a₂ a₃ a₄ a₅ δ = 0 := by
  obtain ⟨h1, h2⟩ := h
  simp only [ZigType.rowFirst, ZigType.rowLast, Bool.false_eq_true, ite_true, ite_false] at h1 h2
  have e1 := card_gridDiag_le (δ' := δ + 2) (k := 2) (l := 0) (δ := δ) (fun x y h3 h4 => by
    simpa using h2 x y h3 h4) (by ring)
  have e2 := card_gridDiag_le (δ' := δ) (k := -2) (l := 0) (δ := δ + 2) (fun x y h3 h4 => by
    simpa [sub_eq_add_neg] using h1 x y h3 h4) (by ring)
  unfold zigImbalance; omega

lemma imbalance_RR (h1 : -3 ≤ δ) (h2 : δ + 2 ≤ 3) (h : ZigNeighbours a₂ a₃ a₄ a₅ δ .RR)
    (hne : (zigzagSites 3 a₂ a₃ a₄ a₅ δ).Nonempty) : zigImbalance a₂ a₃ a₄ a₅ δ = 1 := by
  have e1 := zigzag_imbalance (S := 3) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅) h1 h2
  obtain ⟨p, hp, hpm⟩ := (h.isZigType hne).2
  simp only [ZigType.rowLast, ite_true] at hp
  obtain ⟨h3, -⟩ := h
  simp only [ZigType.rowFirst, ite_true] at h3
  have e2 : (gridDiag 3 a₂ a₃ a₄ a₅ (δ + 2)).card ≤ ((gridDiag 3 a₂ a₃ a₄ a₅ δ).erase p).card := by
    refine card_le_card_of_injOn (fun p => (p.1 - 2, p.2)) (fun q hq => ?_) fun p _ q _ hpq => ?_
    · obtain ⟨h4, h5⟩ := mem_gridDiag.1 hq
      refine mem_erase.2 ⟨fun h6 => ?_, mem_gridDiag.2 ⟨h3 _ _ h4 h5, by dsimp only; omega⟩⟩
      have := hpm q (mem_zigzagSites.2 ⟨h4, Or.inr h5⟩)
      rw [← h6] at this
      dsimp only at this; omega
    · simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (by omega) (by omega)
  rw [card_erase_of_mem hp] at e2
  have e3 : 0 < (gridDiag 3 a₂ a₃ a₄ a₅ δ).card := card_pos.2 ⟨p, hp⟩
  rw [abs_le] at e1
  unfold zigImbalance; omega

lemma imbalance_empty (h : ¬(zigzagSites 3 a₂ a₃ a₄ a₅ δ).Nonempty) : zigImbalance a₂ a₃ a₄ a₅ δ = 0 := by
  rw [not_nonempty_iff_eq_empty, zigzagSites, union_eq_empty] at h
  rw [zigImbalance, h.1, h.2]; rfl

end Types

/-! ### The regimes -/

/-- The eight regimes of Lemma E.2; `R2m` is R2⁻ and `R2p` is R2⁺. -/
inductive Regime | R1 | R2m | R1c | Tm | R4 | R2p | R4c | Tp
  deriving DecidableEq

/-- The second column of the table of Lemma E.2: the conditions on the gaps. The arguments are the doubled gaps
`2g₁`, `2g₂`, `2g₃`. -/
def Regime.Gaps : Regime → ℤ → ℤ → ℤ → Prop
  | .R1, g₁, _, g₃ => g₁ - g₃ ≥ 3
  | .R2m, g₁, _, g₃ => g₁ - g₃ = 1 ∧ g₃ ≥ 1
  | .R1c, g₁, g₂, g₃ => g₁ = 1 ∧ g₃ = 0 ∧ g₂ ≥ 1
  | .Tm, g₁, g₂, g₃ => g₁ = 1 ∧ g₂ = 0 ∧ g₃ = 0
  | .R4, g₁, _, g₃ => g₃ - g₁ ≥ 3
  | .R2p, g₁, _, g₃ => g₃ - g₁ = 1 ∧ g₁ ≥ 1
  | .R4c, g₁, g₂, g₃ => g₁ = 0 ∧ g₃ = 1 ∧ g₂ ≥ 1
  | .Tp, g₁, g₂, g₃ => g₁ = 0 ∧ g₃ = 1 ∧ g₂ = 0

/-- The third column: the ordered pairing, as the order of the four spins; `![x, y, z, w]` is `(x y | z w)`. -/
def Regime.pairing (a : Fin 4 → ℕ) : Regime → Fin 4 → ℕ
  | .R1 | .R2m | .R4 | .R2p => ![a 0, a 2, a 1, a 3]
  | .R1c | .R4c | .Tp => ![a 0, a 1, a 2, a 3]
  | .Tm => ![a 1, a 2, a 0, a 3]

/-- The fourth column: the type of zigzag `0`. -/
def Regime.type₀ : Regime → ZigType
  | .R1 | .R2m | .R1c | .R2p => .CR
  | .Tm | .Tp => .RC
  | .R4 | .R4c => .RR

/-- The fourth column: the type of zigzag `1`. -/
def Regime.type₁ : Regime → ZigType
  | .R1 | .R1c => .CR
  | .R2m | .Tm | .R4 | .R2p | .R4c | .Tp => .RR

/-- The regimes are disjoint and exhaustive. -/
theorem regime_existsUnique {g₁ g₂ g₃ : ℤ} (h1 : 0 ≤ g₁) (h2 : 0 ≤ g₂) (h3 : 0 ≤ g₃) (h : (g₁ + g₃) % 2 = 1) :
    ∃! r : Regime, r.Gaps g₁ g₂ g₃ := by
  have hex : ∃ r : Regime, r.Gaps g₁ g₂ g₃ := by
    by_contra hcon
    have c := fun r => not_exists.1 hcon r
    have := c .R1; have := c .R2m; have := c .R1c; have := c .Tm
    have := c .R4; have := c .R2p; have := c .R4c; have := c .Tp
    simp only [Regime.Gaps] at *
    omega
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, hr, fun r' hr' => ?_⟩
  cases r <;> cases r' <;> first | rfl | (exfalso; simp only [Regime.Gaps] at hr hr'; omega)

section Table

variable {x y z w : ℕ}

set_option maxHeartbeats 800000 in
/-- Both zigzags have the neighbours of their types. -/
theorem regime_neighbours (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) (hpar : (3 + x + y + z + w) % 2 = 0) (r : Regime)
    (hr : r.Gaps ((y : ℤ) - x) ((z : ℤ) - y) ((w : ℤ) - z)) (b : Fin 4 → ℕ) (hb : b = r.pairing ![x, y, z, w]) :
    ZigNeighbours (b 0) (b 1) (b 2) (b 3) (-3) r.type₀ ∧ ZigNeighbours (b 0) (b 1) (b 2) (b 3) 1 r.type₁ := by
  subst hb
  cases r <;>
    simp only [Regime.Gaps, Regime.pairing, Regime.type₀, Regime.type₁, ZigNeighbours, ZigType.rowFirst, ZigType.rowLast,
      Matrix.cons_val, Bool.false_eq_true, ite_true, ite_false, mem_gridSite] at hr ⊢ <;>
    refine ⟨⟨fun B C h h' => ?_, fun B C h h' => ?_⟩, fun B C h h' => ?_, fun B C h h' => ?_⟩ <;>
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨a5, a6, a7, a8⟩, a9, a10, a11, a12⟩ := h <;>
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    omega

/-- A site of each of the two zigzags, the first one in the regime. -/
def Regime.firstSites (x y z w : ℤ) : Regime → (ℤ × ℤ) × (ℤ × ℤ)
  | .R1 => ((z - x, z - x + 1), (z - x, z - x - 3))
  | .R2m => ((z - x, z - x + 1), (z - x, z - x - 1))
  | .R1c => ((1, 2), (3, 0))
  | .Tm | .R4c | .Tp => ((0, 3), (2, 1))
  | .R4 => ((w - y - 3, w - y), (w - y + 1, w - y))
  | .R2p => ((z - x, z - x + 1), (z - x + 2, z - x + 1))

/-- Zigzag `0` has a site exactly when the largest spin obeys `j₅ ≤ j₁ + j₂ + j₃ + j₄`, and zigzag `1` exactly when
`j₅ ≤ j₂ + j₃ + j₄`. The spins are positive. -/
theorem regime_nonempty (hx : 0 < x) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) (hpar : (3 + x + y + z + w) % 2 = 0)
    (r : Regime) (hr : r.Gaps ((y : ℤ) - x) ((z : ℤ) - y) ((w : ℤ) - z)) (b : Fin 4 → ℕ)
    (hb : b = r.pairing ![x, y, z, w]) :
    ((zigzagSites 3 (b 0) (b 1) (b 2) (b 3) (-3)).Nonempty ↔ w ≤ 3 + x + y + z) ∧
      ((zigzagSites 3 (b 0) (b 1) (b 2) (b 3) 1).Nonempty ↔ w ≤ x + y + z) := by
  subst hb
  refine ⟨⟨?_, fun h => ⟨(r.firstSites x y z w).1, ?_⟩⟩, ⟨?_, fun h => ⟨(r.firstSites x y z w).2, ?_⟩⟩⟩
  · rintro ⟨p, hp⟩
    rw [mem_zigzagSites, mem_gridSite] at hp
    cases r <;> simp only [Regime.Gaps, Regime.pairing, Matrix.cons_val] at hr hp <;> omega
  · rw [mem_zigzagSites, mem_gridSite]
    cases r <;> simp only [Regime.Gaps, Regime.pairing, Regime.firstSites, Matrix.cons_val] at hr ⊢ <;> omega
  · rintro ⟨p, hp⟩
    rw [mem_zigzagSites, mem_gridSite] at hp
    cases r <;> simp only [Regime.Gaps, Regime.pairing, Matrix.cons_val] at hr hp <;> omega
  · rw [mem_zigzagSites, mem_gridSite]
    cases r <;> simp only [Regime.Gaps, Regime.pairing, Regime.firstSites, Matrix.cons_val] at hr ⊢ <;> omega

end Table

end VolumeGap

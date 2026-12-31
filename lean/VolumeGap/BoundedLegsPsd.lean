/-
"The Volume Gap at Five-Valent Vertices", Appendix G, three bounded legs: the rounded elimination `blkPsd` of
`BoundedLegsCode` is sound (`blkPsd_sound`).
-/
import VolumeGap.BoundedLegsCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Cast.Order.Field

namespace VolumeGap

lemma blkF_eq {α : Type} (n : ℕ) (k : ℕ → α) : blkF n k = k n := by cases n <;> rfl

lemma blkFI_eq {α : Type} (z : ℤ) (k : ℤ → α) : blkFI z k = k z := by
  cases z <;> simp only [blkFI, blkF_eq]

lemma blkSub_eq (a : ℤ) (b : ℕ) : blkSub a b = a - b := by
  cases a with
  | ofNat a => exact Int.subNatNat_eq_coe
  | negSucc a => change Int.negSucc (a + b) = _; simp only [Int.negSucc_eq]; push_cast; ring

lemma blkAdd_eq (a : ℤ) (b : ℕ) : blkAdd a b = a + b := by
  cases a with
  | ofNat a => exact Int.natCast_add a b
  | negSucc a =>
    change Int.subNatNat b (a + 1) = _
    rw [Int.subNatNat_eq_coe, Int.negSucc_eq]; push_cast; ring

lemma blkDiv_real {d : ℕ} (hd : 0 < d) (m : ℕ) :
    ((m / d : ℕ) : ℝ) ≤ (m : ℝ) / d ∧ (m : ℝ) / d ≤ (m / d : ℕ) + 1 :=
  ⟨Nat.cast_div_le, by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [div_le_iff₀ hd']
    have := Nat.lt_div_mul_add (a := m) hd
    have h : (m : ℝ) ≤ (m / d : ℕ) * d + d := by exact_mod_cast this.le
    linarith⟩

lemma blkStep_real {d : ℕ} (hd : 0 < d) (a p q : ℤ) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧ (blkStep d a p q : ℝ) = a - p * q / d + θ := by
  cases p with
  | ofNat p => cases q with
    | ofNat q =>
      obtain ⟨h1, h2⟩ := blkDiv_real hd (p * q)
      have e : blkStep d a (Int.ofNat p) (Int.ofNat q) = a - (p * q / d : ℕ) := blkSub_eq _ _
      refine ⟨((p * q : ℕ) : ℝ) / d - (p * q / d : ℕ), abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      rw [e]; generalize p * q / d = k; push_cast; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
    | negSucc q =>
      obtain ⟨h1, h2⟩ := blkDiv_real hd (p * (q + 1))
      have e : blkStep d a (Int.ofNat p) (Int.negSucc q) = a + (p * (q + 1) / d : ℕ) := blkAdd_eq _ _
      refine ⟨(p * (q + 1) / d : ℕ) - ((p * (q + 1) : ℕ) : ℝ) / d, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      rw [e, Int.negSucc_eq]; generalize p * (q + 1) / d = k; push_cast; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
  | negSucc p => cases q with
    | ofNat q =>
      obtain ⟨h1, h2⟩ := blkDiv_real hd ((p + 1) * q)
      have e : blkStep d a (Int.negSucc p) (Int.ofNat q) = a + ((p + 1) * q / d : ℕ) := blkAdd_eq _ _
      refine ⟨((p + 1) * q / d : ℕ) - (((p + 1) * q : ℕ) : ℝ) / d, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      rw [e, Int.negSucc_eq]; generalize (p + 1) * q / d = k; push_cast; simp only [Int.ofNat_eq_natCast, Int.cast_natCast]; ring
    | negSucc q =>
      obtain ⟨h1, h2⟩ := blkDiv_real hd ((p + 1) * (q + 1))
      have e : blkStep d a (Int.negSucc p) (Int.negSucc q) = a - ((p + 1) * (q + 1) / d : ℕ) := blkSub_eq _ _
      refine ⟨(((p + 1) * (q + 1) : ℕ) : ℝ) / d - ((p + 1) * (q + 1) / d : ℕ),
        abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      rw [e, Int.negSucc_eq, Int.negSucc_eq]; generalize (p + 1) * (q + 1) / d = k; push_cast; ring

/-! ### The quadratic form of a list of rows -/

/-- `∑ t, r t * y t` -/
def blkDot : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | r :: rs, y => r * y 0 + blkDot rs fun t => y (t + 1)

/-- The quadratic form with the upper rows `rows`; each row starts at the diagonal. -/
def blkQ : List (List ℤ) → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | [] :: rows, y => blkQ rows fun t => y (t + 1)
  | (d :: r) :: rows, y => y 0 * (d * y 0 + 2 * blkDot r fun t => y (t + 1)) + blkQ rows fun t => y (t + 1)

/-- `∑ t < n, |y t|` and `∑ t < n, y t ^ 2` -/
def blkAbs : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, y => |y 0| + blkAbs n fun t => y (t + 1)
def blkSq : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, y => y 0 ^ 2 + blkSq n fun t => y (t + 1)

lemma blkAbs_nonneg : ∀ (n : ℕ) (y : ℕ → ℝ), 0 ≤ blkAbs n y
  | 0, _ => le_rfl
  | n + 1, _ => add_nonneg (abs_nonneg _) (blkAbs_nonneg n _)

lemma blkAbs_sq_le : ∀ (n : ℕ) (y : ℕ → ℝ), blkAbs n y ^ 2 ≤ n * blkSq n y
  | 0, _ => by simp [blkAbs]
  | n + 1, y => by
    have ih := blkAbs_sq_le n fun t => y (t + 1)
    have h0 := sq_abs (y 0)
    simp only [blkAbs, blkSq]
    set A := blkAbs n fun t => y (t + 1)
    set B := blkSq n fun t => y (t + 1)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : A = 0 := rfl
      have hB : B = 0 := rfl
      rw [this, hB]; push_cast; nlinarith
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      push_cast
      have h1 : 2 * |y 0| * A ≤ n * |y 0| ^ 2 + A ^ 2 / n := by
        have : 0 ≤ (n * |y 0| - A) ^ 2 / n := by positivity
        have e : (n * |y 0| - A) ^ 2 / n = n * |y 0| ^ 2 - 2 * |y 0| * A + A ^ 2 / n := by
          field_simp; ring
        linarith
      have h2 : A ^ 2 / n ≤ B := by rw [div_le_iff₀ hn']; linarith
      nlinarith

lemma blkZip_cons_nil (d : ℕ) (p r : ℤ) (rs : List ℤ) :
    blkZip d p (r :: rs) [] = blkStep d 0 p r :: blkZip d p rs [] := by
  change blkFI (blkStep d 0 p r) (fun x => List.cons x (blkZip d p rs [])) = _; rw [blkFI_eq]

lemma blkZip_cons_cons (d : ℕ) (p r a : ℤ) (rs as : List ℤ) :
    blkZip d p (r :: rs) (a :: as) = blkStep d a p r :: blkZip d p rs as := by
  change blkFI (blkStep d a p r) (fun x => List.cons x (blkZip d p rs as)) = _; rw [blkFI_eq]

/-- The error of a row. -/
lemma blkZip_real {d : ℕ} (hd : 0 < d) (p : ℤ) : ∀ (rs as : List ℤ) (y : ℕ → ℝ),
    |blkDot (blkZip d p rs as) y - (blkDot as y - p * blkDot rs y / d)| ≤ blkAbs rs.length y
  | [], as, y => by
    have : blkZip d p [] as = as := rfl
    simp [this, blkDot, blkAbs]
  | r :: rs, as, y => by
    have key : ∀ (a : ℤ) (as : List ℤ),
        |blkDot (blkStep d a p r :: blkZip d p rs as) y - ((a * y 0 + blkDot as fun t => y (t + 1)) -
          p * blkDot (r :: rs) y / d)| ≤ blkAbs (r :: rs).length y := fun a as => by
      have ih := blkZip_real hd p rs as fun t => y (t + 1)
      obtain ⟨θ, h1, h2⟩ := blkStep_real hd a p r
      simp only [blkDot, List.length_cons, blkAbs]
      rw [h2]
      set A := blkDot (blkZip d p rs as) fun t => y (t + 1)
      set B := blkDot as fun t => y (t + 1)
      set C := blkDot rs fun t => y (t + 1)
      have e : (a - p * r / d + θ) * y 0 + A - (a * y 0 + B - p * (r * y 0 + C) / d) =
          θ * y 0 + (A - (B - p * C / d)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ih)
      rw [abs_mul]
      nlinarith [abs_nonneg (y 0)]
    cases as with
    | nil =>
      rw [blkZip_cons_nil]
      have := key 0 []
      simpa [blkDot] using this
    | cons a as =>
      rw [blkZip_cons_cons]
      exact key a as

lemma blkUpd_cons (w d : ℕ) (r : ℤ) (rs row : List ℤ) (rows : List (List ℤ)) :
    ∃ a as, (∀ y, (blkQ (row :: rows) y : ℝ) =
        y 0 * (((a : ℤ) : ℝ) * y 0 + 2 * blkDot as fun t => y (t + 1)) + blkQ rows fun t => y (t + 1)) ∧
      blkUpd w d (r :: rs) (row :: rows) = ((blkStep d a r r - (w : ℤ)) :: blkZip d r rs as) :: blkUpd w d rs rows := by
  cases row with
  | nil =>
    refine ⟨0, [], fun y => by simp [blkQ, blkDot], ?_⟩
    change blkFI _ _ :: _ = _
    rw [blkFI_eq, blkSub_eq]; rfl
  | cons a as =>
    refine ⟨a, as, fun y => rfl, ?_⟩
    change blkFI _ _ :: _ = _
    rw [blkFI_eq, blkSub_eq]; rfl

lemma blkDot_zero : ∀ (rs : List ℤ) {y : ℕ → ℝ}, (∀ t, y t = 0) → blkDot rs y = 0
  | [], _, _ => rfl
  | r :: rs, y, h => by rw [blkDot, h, blkDot_zero rs fun t => h (t + 1)]; ring

lemma blkAbs_zero : ∀ (n : ℕ) {y : ℕ → ℝ}, (∀ t, y t = 0) → blkAbs n y = 0
  | 0, _, _ => rfl
  | n + 1, y, h => by rw [blkAbs, h, blkAbs_zero n fun t => h (t + 1)]; simp

lemma blkSq_zero : ∀ (n : ℕ) {y : ℕ → ℝ}, (∀ t, y t = 0) → blkSq n y = 0
  | 0, _, _ => rfl
  | n + 1, y, h => by rw [blkSq, h, blkSq_zero n fun t => h (t + 1)]; simp

/-- The elimination step up to the rounding. -/
lemma blkUpd_real {d : ℕ} (hd : 0 < d) (w : ℕ) : ∀ (rs : List ℤ) (rows : List (List ℤ)) (y : ℕ → ℝ),
    (∀ t, rows.length ≤ t → y t = 0) →
    blkQ (blkUpd w d rs rows) y ≤ blkQ rows y - blkDot rs y ^ 2 / d -
      (w * blkSq rs.length y - blkAbs rs.length y ^ 2)
  | [], rows, y, _ => by
    have : blkUpd w d [] rows = rows := rfl
    simp [this, blkDot, blkAbs, blkSq]
  | r :: rs, [], y, h => by
    have h' : ∀ t, y t = 0 := fun t => h t (Nat.zero_le _)
    have : blkUpd w d (r :: rs) [] = [] := rfl
    rw [this, blkDot_zero _ h', blkAbs_zero _ h', blkSq_zero _ h']
    simp
  | r :: rs, row :: rows, y, h => by
    have ih := blkUpd_real hd w rs rows (fun t => y (t + 1)) fun t ht => h (t + 1) (Nat.succ_le_succ ht)
    obtain ⟨a, as, e1, e2⟩ := blkUpd_cons w d r rs row rows
    rw [e1, e2]
    have hz := blkZip_real hd r rs as fun t => y (t + 1)
    obtain ⟨θ, h1, h2⟩ := blkStep_real hd a r r
    simp only [blkQ, blkDot, List.length_cons, blkAbs, blkSq]
    push_cast
    rw [h2]
    set Q' := blkQ (blkUpd w d rs rows) fun t => y (t + 1)
    set Q := blkQ rows fun t => y (t + 1)
    set A := blkDot (blkZip d r rs as) fun t => y (t + 1)
    set B := blkDot as fun t => y (t + 1)
    set C := blkDot rs fun t => y (t + 1)
    set E := blkAbs rs.length fun t => y (t + 1)
    set F := blkSq rs.length fun t => y (t + 1)
    have hy : y 0 * (A - (B - r * C / d)) ≤ |y 0| * E := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    have hθ : θ * y 0 ^ 2 ≤ |y 0| ^ 2 := by
      rw [sq_abs]
      nlinarith [(abs_le.1 h1).2, sq_nonneg (y 0)]
    have e : (r * y 0 + C) ^ 2 / d = r * r / d * y 0 ^ 2 + 2 * (y 0 * (r * C / d)) + C ^ 2 / d := by ring
    rw [e]
    nlinarith

theorem blkPsd_sound : ∀ (n : ℕ) (rows : List (List ℤ)) (y : ℕ → ℝ), blkPsd n rows = true →
    (∀ t, rows.length ≤ t → y t = 0) → 0 ≤ blkQ rows y
  | _, [], y, _, _ => le_rfl
  | 0, _ :: _, _, h, _ => absurd h (by change ¬(false = true); simp)
  | n + 1, [] :: rows, y, h, _ => absurd h (by change ¬(false = true); simp)
  | n + 1, (Int.negSucc d :: rs) :: rows, y, h, _ => absurd h (by change ¬(false = true); simp)
  | n + 1, (Int.ofNat d :: rs) :: rows, y, h, hy => by
    change Bool.rec false (blkPsd n (blkUpd rs.length d rs rows)) (Nat.ble 1 d) = true at h
    cases hb : Nat.ble 1 d with
    | false => rw [hb] at h; exact absurd h (by simp)
    | true =>
      rw [hb] at h
      have hd : 0 < d := Nat.le_of_ble_eq_true hb
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hy' : ∀ t, rows.length ≤ t → y (t + 1) = 0 := fun t ht => hy (t + 1) (Nat.succ_le_succ ht)
      have hlen' : (blkUpd rs.length d rs rows).length = rows.length := by
        have : ∀ w (rs : List ℤ) (rows : List (List ℤ)), (blkUpd w d rs rows).length = rows.length := by
          intro w rs
          induction rs with
          | nil => intro rows; rfl
          | cons r rs ih => intro rows; cases rows with
            | nil => rfl
            | cons row rows => exact congrArg (· + 1) (ih rows)
        exact this _ rs rows
      have h1 := blkPsd_sound n _ (fun t => y (t + 1)) h fun t ht => hy' t (hlen' ▸ ht)
      have h2 := blkUpd_real hd rs.length rs rows (fun t => y (t + 1)) hy'
      have h3 := blkAbs_sq_le rs.length fun t => y (t + 1)
      simp only [blkQ]
      set C := blkDot rs fun t => y (t + 1)
      have e : y 0 * (((Int.ofNat d : ℤ) : ℝ) * y 0 + 2 * C) + C ^ 2 / d = (d * y 0 + C) ^ 2 / d := by
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
        field_simp; ring
      have : 0 ≤ (d * y 0 + C) ^ 2 / d := by positivity
      linarith

end VolumeGap

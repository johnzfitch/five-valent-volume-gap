/-
The slice `j₁ = 5/2`, small legs: the sweep over blocks of sorted legs `a₀ ≤ a₁ ≤ a₂ ≤ a₃ ≤ 70`.
-/
import VolumeGap.EqualWeightsFiveTri

namespace VolumeGap

noncomputable section

/-- Some pair of coefficients of the list passes the test. -/
def tryT (ex : Bool) (V m M : ℕ) (t : List (ℕ × ℕ)) (lo hi : ℕ) : Bool :=
  List.rec false (fun p _ ih => or (tri ex V m lo hi M p.1 p.2) ih) t

/-- The block `lo ≤ n ≤ hi`, cut in halves where no pair of coefficients passes. -/
def covT (ex : Bool) (V m M : ℕ) (t : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) fun _ ih lo hi =>
    or (Nat.blt hi lo) (or (tryT ex V m M t lo hi) (and (Nat.blt lo hi)
      (fN (Nat.add lo (Nat.mul 2 (Nat.div (Nat.sub hi lo) 4))) fun q => and (ih lo q) (fN (Nat.add q 2) fun q' => ih q' hi))))

/-- All values `lo, …, lo + n - 1`. -/
def allT (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool := Nat.rec true fun i ih => and ih (fN (Nat.add lo i) f)

def tB : List (ℕ × ℕ) := [(612, 68), (1215, 1006), (391, 105), (1093, 1105), (104, 109)]
def tX : List (ℕ × ℕ) := [(6, 5)]
def tC : List (ℕ × ℕ) := [(20, 12)]
def tR : List (ℕ × ℕ) := [(89, 31)]

/-- `hi` made even with `lo`, not smaller than the numbers of the parity of `lo` below `hi`. -/
def evT (lo hi : ℕ) : ℕ := Nat.add lo (Nat.mul 2 (Nat.div (Nat.sub hi lo) 2))

/-- The pair `(a₁, a₂)`, the difference of the other pair is larger by at least `5`, and its sum is at most `a₁ + a₂ - 1`. -/
def sweepB1 (a2 a1 : ℕ) : Bool :=
  fN (Nat.add (Nat.add a1 a2) 2) fun V => fN (Nat.sub a2 a1) fun m => fN (Nat.add m 5) fun M =>
  fN (cond (Nat.ble a1 6) (Nat.add M 4) (Nat.add (Nat.add a2 3) (Nat.mod a1 2))) fun lo =>
  or (Nat.blt (Nat.succ V) lo) (fN (evT lo (mnB (Nat.succ V) (Nat.add a1 72))) (covT false V m M tB 8 lo))
def sweepB (a2 : ℕ) : Bool := allT (sweepB1 a2) 1 a2

/-- The same pair, the other sum is at least `a₁ + a₂ + 3`, the difference larger by `e`. -/
def sweepX2 (a1 V m Z e : ℕ) : Bool :=
  or (Nat.blt (Nat.mul 2 Z) (Nat.add e 3)) (or (Nat.blt (Nat.add V 3) (Nat.add m e))
    (fN (mxB (Nat.add V 3) (Nat.sub (Nat.add (Nat.add V e) 2) (Nat.mul 2 a1))) fun lo =>
      fN (Nat.add V (mnB e (Nat.sub (Nat.mul 2 Z) e))) (covT true V m (Nat.add m e) tX 8 lo)))
def sweepX1 (a2 a1 : ℕ) : Bool :=
  fN (Nat.add (Nat.add a1 a2) 2) fun V => fN (Nat.sub a2 a1) fun m => fN (Nat.sub 70 a2) fun Z =>
  allT (fun j => sweepX2 a1 V m Z (Nat.add 5 (Nat.mul 2 j))) 0 (Nat.sub Z 3)
def sweepX (a2 : ℕ) : Bool := allT (sweepX1 a2) 1 a2

/-- The pair `(a₀, a₀ + x)`, the other pair has the difference `z`. -/
def sweepC1 (a0 x z y0 : ℕ) : Bool :=
  fN (Nat.add (Nat.add (Nat.mul 2 (Nat.add (Nat.add a0 x) y0)) z) 2) fun lo => fN (Nat.sub 142 z) fun hi =>
    covT true (Nat.add (Nat.add (Nat.mul 2 a0) x) 2) x z tC 8 lo hi
/-- One set of legs by one of three pairings. -/
def sweepR (a0 a1 a2 a3 : ℕ) : Bool :=
  or (tryT true (Nat.add (Nat.add a1 a2) 2) (Nat.sub a2 a1) (Nat.sub a3 a0) tR (Nat.add (Nat.add a0 a3) 2) (Nat.add (Nat.add a0 a3) 2))
    (or (tryT true (Nat.add (Nat.add a0 a1) 2) (Nat.sub a1 a0) (Nat.sub a3 a2) tR (Nat.add (Nat.add a2 a3) 2) (Nat.add (Nat.add a2 a3) 2))
      (tryT true (Nat.add (Nat.add a2 a3) 2) (Nat.sub a3 a2) (Nat.sub a1 a0) tR (Nat.add (Nat.add a0 a1) 2) (Nat.add (Nat.add a0 a1) 2)))
def sweepC (a : ℕ) : Bool :=
  and (and (and (sweepC1 a 0 1 0) (sweepC1 a 0 3 0)) (and (sweepC1 a 1 0 2) (sweepC1 a 1 2 1)))
    (and (and (sweepC1 a 2 1 1) (sweepC1 a 3 0 1))
      (and (and (sweepR a (a + 1) (a + 1) (a + 1)) (sweepR a (a + 1) (a + 2) (a + 2)))
        (and (sweepR a (a + 1) (a + 1) (a + 3)) (and (sweepR a (a + 2) (a + 2) (a + 3)) (sweepR a (a + 3) (a + 3) (a + 3))))))

end

lemma allT_iff {f : ℕ → Bool} {lo n : ℕ} (h : allT f lo n = true) : ∀ i, lo ≤ i → i < lo + n → f i = true := by
  induction n with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    have e : allT f lo (n + 1) = and (allT f lo n) (fN (lo + n) f) := rfl
    rw [e, fN_eq, Bool.and_eq_true] at h
    intro i h1 h2
    rcases Nat.lt_or_ge i (lo + n) with h3 | h3
    · exact ih h.1 i h1 h3
    · obtain rfl : i = lo + n := by omega
      exact h.2

/-- The coefficients are positive. -/
def PosL (t : List (ℕ × ℕ)) : Prop := ∀ p ∈ t, 0 < p.1 ∧ 0 < p.2

lemma tryT_sound {ex : Bool} {V m M lo hi : ℕ} : ∀ {t : List (ℕ × ℕ)}, PosL t → tryT ex V m M t lo hi = true →
    ∃ x y, 0 < x ∧ 0 < y ∧ tri ex V m lo hi M x y = true := by
  intro t
  induction t with
  | nil => intro _ h; cases h
  | cons p t ih =>
    intro hp h
    have h' : or (tri ex V m lo hi M p.1 p.2) (tryT ex V m M t lo hi) = true := h
    rcases (Bool.or_eq_true _ _).mp h' with h1 | h1
    · exact ⟨p.1, p.2, (hp p (by simp)).1, (hp p (by simp)).2, h1⟩
    · exact ih (fun q hq => hp q (by simp [hq])) h1

lemma blt_lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

lemma covT_sound {ex : Bool} {V m M : ℕ} {t : List (ℕ × ℕ)} (ht : PosL t) : ∀ (f lo hi : ℕ), covT ex V m M t f lo hi = true →
    ∀ N, lo ≤ N → N ≤ hi → (N + lo) % 2 = 0 →
      ∃ N0 N1 x y, N0 ≤ N ∧ N ≤ N1 ∧ 0 < x ∧ 0 < y ∧ tri ex V m N0 N1 M x y = true := by
  intro f
  induction f with
  | zero => intro lo hi h; cases h
  | succ f ih =>
    intro lo hi h N h1 h2 h3
    have e : covT ex V m M t (f + 1) lo hi = or (Nat.blt hi lo) (or (tryT ex V m M t lo hi) (and (Nat.blt lo hi)
      (fN (lo + 2 * ((hi - lo) / 4)) fun q => and (covT ex V m M t f lo q) (fN (q + 2) fun q' => covT ex V m M t f q' hi)))) := rfl
    rw [e] at h
    simp only [fN_eq, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | h | ⟨-, h4, h5⟩
    · have := blt_lt h; omega
    · obtain ⟨x, y, hx, hy, h⟩ := tryT_sound ht h
      exact ⟨lo, hi, x, y, h1, h2, hx, hy, h⟩
    · rcases Nat.lt_or_ge (lo + 2 * ((hi - lo) / 4)) N with h6 | h6
      · exact ih _ _ h5 N (by omega) h2 (by omega)
      · exact ih _ _ h4 N h1 h6 h3

end VolumeGap

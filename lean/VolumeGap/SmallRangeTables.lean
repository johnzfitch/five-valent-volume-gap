/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: what the tables of the checker contain.
-/
import VolumeGap.SmallRangeStart

namespace VolumeGap.SmallRange

/-! ### Square roots -/

lemma sqk_eq (n r : ℕ) (k : ℕ → Bool) : sq.sqk n r k = k (Nat.sqrt n) := by
  unfold sq.sqk
  rcases h : and (Nat.ble (Nat.mul r r) n) (Nat.ble (Nat.succ n) (Nat.mul (Nat.succ r) (Nat.succ r))) with _ | _
  · rfl
  · rw [Bool.and_eq_true] at h
    have h1 := Nat.le_of_ble_eq_true h.1
    have h2 := Nat.le_of_ble_eq_true h.2
    have : r = Nat.sqrt n := Nat.eq_sqrt.2 ⟨h1, h2⟩
    rw [← this]; rfl

lemma sq_eq (r n : ℕ) (k : ℕ → Bool) : sq r n k = k (Nat.sqrt n) := by
  unfold sq
  refine (frc_eq _ _).trans ?_
  refine (frc_eq _ _).trans ?_
  refine (frc_eq _ _).trans ?_
  generalize Nat.ble _ _ = b
  rcases b with _ | _
  · exact (frc_eq _ _).trans (sqk_eq _ _ _)
  · exact sqk_eq _ _ _

/-- `√(p q) 2 ^ 30`, rounded down. -/
def sqv (p q : ℕ) : ℕ := Nat.sqrt ((p * q) <<< 60)

lemma sqs_eq (p q : ℕ) (k : ℕ → Bool) : sqs p q k = k (sqv p q) := sq_eq _ _ _

/-! ### The table of a pair -/

/-- Five numbers. -/
abbrev T5 := ℕ × ℕ × ℕ × ℕ × ℕ

def XL.at : XL → ℕ → Option T5
  | .nil, _ => none
  | .no _, 0 => none
  | .no l, k + 1 => l.at k
  | .yes a b c d e _, 0 => some (a, b, c, d, e)
  | .yes _ _ _ _ _ l, k + 1 => l.at k

/-- `√h (x) 2 ^ 30`, rounded down. -/
def rv (a b x : ℕ) : ℕ := Nat.sqrt (hN 60 a b x)

/-- The entry of the table of a pair at `x`. -/
def xe (a b x : ℕ) : T5 := (hN 36 a b x, hN 36 a b (x + 2), (rv a b (x + 2) * rv a b (x + 4)) >>> 40, rv a b (x + 2), rv a b x)

lemma inR_iff {a b x : ℕ} : inR a b x = true ↔ x ≤ a + b ∧ a ≤ x + b ∧ b ≤ x + a := by
  unfold inR
  rw [Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨fun h => ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2.1, Nat.le_of_ble_eq_true h.2.2⟩,
    fun h => ⟨Nat.ble_eq_true_of_le h.1, Nat.ble_eq_true_of_le h.2.1, Nat.ble_eq_true_of_le h.2.2⟩⟩

lemma hN_zero {g a b x : ℕ} (h : a + b + 2 ≤ x) : hN g a b x = 0 := by
  unfold hN
  have h1 : Nat.sub (Nat.mul (Nat.add (Nat.add a b) 2) (Nat.add (Nat.add a b) 2)) (Nat.mul x x) = 0 :=
    Nat.sub_eq_zero_of_le (Nat.mul_le_mul h h)
  rw [h1]
  have h2 : ∀ y, Nat.shiftLeft (Nat.mul 0 y) g = 0 := fun y => by
    change (0 * y) <<< g = 0
    rw [Nat.zero_mul, Nat.zero_shiftLeft]
  rw [h2]; exact Nat.zero_div _

lemma rv_zero {a b x : ℕ} (h : a + b + 2 ≤ x) : rv a b x = 0 := by
  unfold rv; rw [hN_zero h]; rfl

lemma len_eq (a b x0 : ℕ) : len a b x0 = (a + b + 2 - x0) / 2 := rfl

/-- The table of a pair, with any number `z0` for the start of the square root. -/
lemma xtab_aux {a b x0 : ℕ} (hp : (a + b + x0) % 2 = 0) (z0 : ℕ) : ∃ X : XL, (∀ k : XL → Bool,
      (Nat.rec (fun _ _ _ l => k l) (fun i ih h2 r2 r4 l => frc (Nat.add x0 (Nat.mul 2 i)) fun x =>
          cond (inR a b x)
          (frc (hN 36 a b x) fun h => sq (Nat.add r2 z0) (hN 60 a b x) fun r =>
            frc (Nat.shiftRight (Nat.mul r2 r4) 40) fun rr => ih h r r2 (XL.yes h h2 rr r2 r l))
          (ih 0 0 0 (XL.no l))) (len a b x0) : ℕ → ℕ → ℕ → XL → Bool) 0 0 0 XL.nil = k X) ∧
    ∀ j, X.at j = if inR a b (x0 + 2 * j) then some (xe a b (x0 + 2 * j)) else none := by
  have key : ∀ i ≤ len a b x0, ∀ (h2 r2 r4 : ℕ) (l : XL),
      ((h2 = hN 36 a b (x0 + 2 * i) ∧ r2 = rv a b (x0 + 2 * i) ∧ r4 = rv a b (x0 + 2 * i + 2)) ∨
        ∀ j < i, ¬inR a b (x0 + 2 * j)) →
      (∀ j, l.at j = if inR a b (x0 + 2 * (i + j)) then some (xe a b (x0 + 2 * (i + j))) else none) →
      ∃ X : XL, (∀ k : XL → Bool, (Nat.rec (fun _ _ _ l => k l) (fun i ih h2 r2 r4 l => frc (Nat.add x0 (Nat.mul 2 i)) fun x =>
          cond (inR a b x)
          (frc (hN 36 a b x) fun h => sq (Nat.add r2 z0) (hN 60 a b x) fun r =>
            frc (Nat.shiftRight (Nat.mul r2 r4) 40) fun rr => ih h r r2 (XL.yes h h2 rr r2 r l))
          (ih 0 0 0 (XL.no l))) i : ℕ → ℕ → ℕ → XL → Bool) h2 r2 r4 l = k X) ∧
        ∀ j, X.at j = if inR a b (x0 + 2 * j) then some (xe a b (x0 + 2 * j)) else none := by
    intro i
    induction i with
    | zero =>
      intro _ h2 r2 r4 l _ hl
      exact ⟨l, fun k => rfl, fun j => by rw [hl j, zero_add]⟩
    | succ i ih =>
      intro hi h2 r2 r4 l hs hl
      have hx : ∀ j, x0 + 2 * (i + (j + 1)) = x0 + 2 * (i + 1 + j) := fun j => by ring
      by_cases hr : inR a b (x0 + 2 * i) = true
      · rcases hs with ⟨e1, e2, e3⟩ | hs
        swap
        · exact absurd hr (hs i (Nat.lt_succ_self i))
        obtain ⟨X, hX, hX'⟩ := ih (by omega) (hN 36 a b (x0 + 2 * i)) (rv a b (x0 + 2 * i)) r2
          (XL.yes (hN 36 a b (x0 + 2 * i)) h2 ((r2 * r4) >>> 40) r2 (rv a b (x0 + 2 * i)) l)
          (Or.inl ⟨rfl, rfl, e2⟩) fun j => by
            rcases j with _ | j
            · rw [add_zero, ite_eq_left hr, e1, e2, e3]; rfl
            · rw [hx]; exact hl j
        refine ⟨X, fun k => ?_, hX'⟩
        rw [← hX k]
        refine (frc_eq _ _).trans ?_
        change cond (inR a b (x0 + 2 * i)) _ _ = _
        rw [hr]
        refine (frc_eq _ _).trans ?_
        refine (sq_eq _ _ _).trans ?_
        exact frc_eq _ _
      · have hr' : inR a b (x0 + 2 * i) = false := by simpa using hr
        have hlow : ∀ j < i, ¬inR a b (x0 + 2 * j) = true := fun j hj h => hr <| by
          rw [inR_iff] at h ⊢
          rw [len_eq] at hi
          omega
        obtain ⟨X, hX, hX'⟩ := ih (by omega) 0 0 0 (XL.no l) (Or.inr hlow) fun j => by
            rcases j with _ | j
            · rw [add_zero, ite_eq_right hr]; rfl
            · rw [hx]; exact hl j
        refine ⟨X, fun k => ?_, hX'⟩
        rw [← hX k]
        refine (frc_eq _ _).trans ?_
        change cond (inR a b (x0 + 2 * i)) _ _ = _
        rw [hr', Bool.cond_false]
  have hn : ∀ j, ¬inR a b (x0 + 2 * (len a b x0 + j)) = true := fun j h => by
    rw [inR_iff, len_eq] at h; omega
  refine key _ le_rfl 0 0 0 XL.nil ?_ fun j => by rw [ite_eq_right (hn j)]; rfl
  by_cases h0 : x0 ≤ a + b + 2
  · refine Or.inl ⟨(hN_zero ?_).symm, (rv_zero ?_).symm, (rv_zero ?_).symm⟩ <;> rw [len_eq] <;> omega
  · refine Or.inr fun j hj => ?_
    rw [len_eq] at hj; omega

/-- The table of a pair. -/
lemma xtab_spec {a b x0 : ℕ} (hp : (a + b + x0) % 2 = 0) : ∃ X : XL, (∀ k, xtab a b x0 (len a b x0) k = k X) ∧
    ∀ j, X.at j = if inR a b (x0 + 2 * j) then some (xe a b (x0 + 2 * j)) else none := xtab_aux hp 8589934592

/-! ### The lists of sites -/

/-- The list `f 0, …, f (n - 1)`. -/
def SL.of (f : ℕ → T5) : ℕ → SL → SL
  | 0, l => l
  | n + 1, l => SL.of f n (.cons (f n).1 (f n).2.1 (f n).2.2.1 (f n).2.2.2.1 (f n).2.2.2.2 l)

def LL.of (f : ℕ → SL) : ℕ → LL → LL
  | 0, l => l
  | n + 1, l => LL.of f n (.cons (f n) l)

lemma SL.of_succ (f : ℕ → T5) (n : ℕ) (l : SL) : SL.of f (n + 1) l =
    .cons (f 0).1 (f 0).2.1 (f 0).2.2.1 (f 0).2.2.2.1 (f 0).2.2.2.2 (SL.of (fun d => f (d + 1)) n l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [SL.of, ih]; rfl

lemma LL.of_succ (f : ℕ → SL) (n : ℕ) (l : LL) : LL.of f (n + 1) l = .cons (f 0) (LL.of (fun d => f (d + 1)) n l) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih => rw [LL.of, ih]; rfl

/-- The numbers of a site for the first pair. -/
def pa (S D i c : ℕ) : T5 := ((fN S i * gN S c) <<< D, (fN S (i + 1) * gN S (c + 1)) <<< D,
  (sqv (fN S (i + 1)) (fN S (i + 2)) * sqv (gN S (c + 1)) (gN S (c + 2))) >>> 44, 0, 0)

/-- The numbers of a site for the second pair. -/
def qa (S D V i c : ℕ) : T5 := ((fN S (i + 1) * gN S c) <<< D + (64 * c + i), (fN S i * gN S (c + 1)) <<< D + (64 * c + i),
  ((sqv (fN S (i - 1)) (fN S i) * sqv (gN S (c + 1)) (gN S (c + 2))) >>> 44) <<< 162 + (64 * c + i),
  (((fN S i + fN S (i + 1)) * sqv (gN S (c + 1)) (gN S (c + 2))) >>> 10) <<< 81 + (64 * c + i),
  (((gN S c + gN S (c + 1)) * sqv (fN S (i + 1)) (fN S (i + 2))) >>> 10) <<< V + (64 * c + i))

lemma siteP_eq (S D i c : ℕ) (l : SL) (k : SL → Bool) : siteP S D i c (sqv (gN S (c + 1)) (gN S (c + 2))) l k =
    k (.cons (pa S D i c).1 (pa S D i c).2.1 (pa S D i c).2.2.1 (pa S D i c).2.2.2.1 (pa S D i c).2.2.2.2 l) := by
  unfold siteP
  refine (sqs_eq _ _ _).trans ?_
  iterate 3 refine (frc_eq _ _).trans ?_
  rfl

lemma siteQ_eq (S D V i c : ℕ) (l : SL) (k : SL → Bool) : siteQ S D V i c (sqv (gN S (c + 1)) (gN S (c + 2))) l k =
    k (.cons (qa S D V i c).1 (qa S D V i c).2.1 (qa S D V i c).2.2.1 (qa S D V i c).2.2.2.1 (qa S D V i c).2.2.2.2 l) := by
  unfold siteQ
  refine (frc_eq _ _).trans ?_
  iterate 2 refine (sqs_eq _ _ _).trans ?_
  iterate 5 refine (frc_eq _ _).trans ?_
  rfl

lemma rec_LL {F : ℕ → SL} {st : ℕ → (LL → Bool) → LL → Bool} (k : LL → Bool)
    (h : ∀ r ih L, st r ih L = ih (.cons (F r) L)) (n : ℕ) (L : LL) :
    (Nat.rec (fun L => k L) (fun r ih L => st r ih L) n : LL → Bool) L = k (LL.of F n L) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih => exact (h n _ L).trans (ih _)

lemma rec_SL {F : ℕ → T5} {st : ℕ → (SL → Bool) → SL → Bool} (k : SL → Bool)
    (h : ∀ r ih L, st r ih L = ih (.cons (F r).1 (F r).2.1 (F r).2.2.1 (F r).2.2.2.1 (F r).2.2.2.2 L)) (n : ℕ) (L : SL) :
    (Nat.rec (fun L => k L) (fun r ih L => st r ih L) n : SL → Bool) L = k (SL.of F n L) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih => exact (h n _ L).trans (ih _)

lemma linesP_eq (S D κ w n : ℕ) (k : LL → Bool) :
    linesP S D κ w n k = k (LL.of (fun r => SL.of (fun d => pa S D (2 * d + κ) (2 * r + 1)) w .nil) n .nil) := by
  unfold linesP
  refine rec_LL k (fun r ih L => ?_) n _
  refine (frc_eq _ _).trans ?_
  refine (sqs_eq _ _ _).trans ?_
  refine rec_SL (fun l => ih (.cons l L)) (fun d ih' l => ?_) w _
  refine (frc_eq _ _).trans ?_
  exact siteP_eq _ _ _ _ _ _

lemma linesQ_eq (S D V κ w n : ℕ) (k : LL → Bool) :
    linesQ S D V κ w n k = k (LL.of (fun r => SL.of (fun d => qa S D V (2 * (w - 1 - d) + κ) (2 * r + 1)) w .nil) n .nil) := by
  unfold linesQ
  refine rec_LL k (fun r ih L => ?_) n _
  refine (frc_eq _ _).trans ?_
  refine (sqs_eq _ _ _).trans ?_
  refine rec_SL (fun l => ih (.cons l L)) (fun d ih' l => ?_) w _
  refine (frc_eq _ _).trans ?_
  exact siteQ_eq _ _ _ _ _ _ _

/-! ### The tables of the rows -/

lemma consNo_eq (l : PL) : ∃ l' : PL, (∀ k, consNo l k = k l') ∧ ∀ j, l'.at j = (PL.no l).at j := by
  rcases l with _ | l | ⟨p, t, l⟩
  · exact ⟨.nil, fun _ => rfl, fun j => by rcases j with _ | j <;> rfl⟩
  · exact ⟨_, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨_, fun _ => rfl, fun _ => rfl⟩

/-- The entry of the first pair. -/
def pe (phi m1 : ℕ) (s x : T5) : ℕ × ℕ :=
  (Nat.land ((x.1 * s.1 + (x.2.1 * s.2.1 + x.2.2.1 * s.2.2.1)) >>> phi) m1, x.2.2.2.1)

/-- The entry of the second pair. -/
def qe (phi m2 m3 : ℕ) (s x : T5) : ℕ × ℕ :=
  (Nat.land ((x.1 * s.1 + (x.2.1 * s.2.1 + x.2.2.1 * s.2.2.1)) >>> phi) m2,
    Nat.land ((x.2.2.2.1 * s.2.2.2.1 + x.2.2.2.2 * s.2.2.2.2) >>> 44) m3 +
      Nat.land (x.1 * s.1 + (x.2.1 * s.2.1 + x.2.2.1 * s.2.2.1)) 4294967295)

lemma lineP_spec (phi m1 : ℕ) (n : ℕ) : ∀ (f : ℕ → T5) (X : XL) (l : PL), ∃ l' : PL,
    (∀ k, lineP phi m1 (SL.of f n .nil) X l k = k l') ∧
      ∀ j, l'.at j = if j < n then (X.at j).map (pe phi m1 (f j)) else l.at (j - n) := by
  induction n with
  | zero => intro f X l; exact ⟨l, fun _ => rfl, fun j => by simp⟩
  | succ n ih =>
    intro f X l
    rw [SL.of_succ]
    have aux : ∀ Y : XL, (∀ j, X.at (j + 1) = Y.at j) → X.at 0 = none →
        (∀ k, lineP phi m1 (.cons (f 0).1 (f 0).2.1 (f 0).2.2.1 (f 0).2.2.2.1 (f 0).2.2.2.2 (SL.of (fun d => f (d + 1)) n .nil)) X l k =
          lineP phi m1 (SL.of (fun d => f (d + 1)) n .nil) Y l fun l => consNo l k) → ∃ l' : PL,
        (∀ k, lineP phi m1 (.cons (f 0).1 (f 0).2.1 (f 0).2.2.1 (f 0).2.2.2.1 (f 0).2.2.2.2 (SL.of (fun d => f (d + 1)) n .nil)) X l k =
          k l') ∧ ∀ j, l'.at j = if j < n + 1 then (X.at j).map (pe phi m1 (f j)) else l.at (j - (n + 1)) := by
      intro Y hY h0 hk
      obtain ⟨l1, h1, h2⟩ := ih (fun d => f (d + 1)) Y l
      obtain ⟨l2, h3, h4⟩ := consNo_eq l1
      refine ⟨l2, fun k => by rw [hk, h1, h3], fun j => ?_⟩
      rw [h4]
      rcases j with _ | j
      · rw [h0]; rfl
      · change l1.at j = _
        rw [h2, hY]
        simp only [Nat.succ_lt_succ_iff, Nat.add_sub_add_right]
    rcases X with _ | X | ⟨a, b, c, d, e, X⟩
    · exact aux .nil (fun _ => rfl) rfl fun _ => rfl
    · exact aux X (fun _ => rfl) rfl fun _ => rfl
    · obtain ⟨l1, h1, h2⟩ := ih (fun d => f (d + 1)) X l
      refine ⟨.yes (pe phi m1 (f 0) (a, b, c, d, e)).1 d l1, fun k => ?_, fun j => ?_⟩
      · exact (h1 _).trans (frc_eq _ _)
      · rcases j with _ | j
        · rfl
        · change l1.at j = _
          rw [h2]
          simp only [Nat.succ_lt_succ_iff, Nat.add_sub_add_right]; rfl

/-- The table of the first pair. -/
lemma tabP_spec (phi m1 w : ℕ) (n : ℕ) : ∀ (f : ℕ → ℕ → T5) (X : XL), ∃ l' : PL,
    (∀ k, tabP phi m1 (LL.of (fun r => SL.of (f r) w .nil) n .nil) X k = k l') ∧
      ∀ r d, d < w → l'.at (d + w * r) = if r < n then (X.at (d + r)).map (pe phi m1 (f r d)) else none := by
  have nil : ∀ j, PL.nil.at j = none := fun j => by rcases j with _ | j <;> rfl
  have xnil : ∀ j, XL.nil.at j = none := fun j => by rcases j with _ | j <;> rfl
  induction n with
  | zero => intro f X; exact ⟨.nil, fun _ => rfl, fun r d _ => by rw [nil]; simp⟩
  | succ n ih =>
    intro f X
    rw [LL.of_succ]
    have aux : ∀ Y : XL, (∀ j, X.at (j + 1) = Y.at j) →
        (∀ k, tabP phi m1 (.cons (SL.of (f 0) w .nil) (LL.of (fun r => SL.of (f (r + 1)) w .nil) n .nil)) X k =
          tabP phi m1 (LL.of (fun r => SL.of (f (r + 1)) w .nil) n .nil) Y fun l => lineP phi m1 (SL.of (f 0) w .nil) X l k) →
        ∃ l' : PL, (∀ k, tabP phi m1 (.cons (SL.of (f 0) w .nil) (LL.of (fun r => SL.of (f (r + 1)) w .nil) n .nil)) X k = k l') ∧
          ∀ r d, d < w → l'.at (d + w * r) = if r < n + 1 then (X.at (d + r)).map (pe phi m1 (f r d)) else none := by
      intro Y hY hk
      obtain ⟨l1, h1, h2⟩ := ih (fun r => f (r + 1)) Y
      obtain ⟨l2, h3, h4⟩ := lineP_spec phi m1 w (f 0) X l1
      refine ⟨l2, fun k => by rw [hk, h1, h3], fun r d hd => ?_⟩
      rw [h4]
      rcases r with _ | r
      · simp [hd]
      · rw [ite_eq_right (by rw [Nat.mul_succ]; omega), show d + w * (r + 1) - w = d + w * r by rw [Nat.mul_succ]; omega, h2 r d hd,
          ← hY, add_assoc]
        simp only [Nat.succ_lt_succ_iff]
    rcases X with _ | X | ⟨a, b, c, d, e, X⟩
    · exact ⟨.nil, fun _ => rfl, fun r d _ => by rw [nil, xnil]; simp⟩
    · exact aux X (fun _ => rfl) fun _ => rfl
    · exact aux X (fun _ => rfl) fun _ => rfl

lemma lineQ_spec (phi m2 m3 : ℕ) (n : ℕ) : ∀ (f : ℕ → T5) (X : XL) (l : PL), ∃ l' : PL,
    (∀ k, lineQ phi m2 m3 (SL.of f n .nil) X l k = k l') ∧
      ∀ j, l'.at j = if j < n then (X.at (n - 1 - j)).map (qe phi m2 m3 (f (n - 1 - j))) else l.at (j - n) := by
  induction n with
  | zero => intro f X l; exact ⟨l, fun _ => rfl, fun j => by simp⟩
  | succ n ih =>
    intro f X l
    rw [SL.of_succ]
    have aux : ∀ (Y : XL) (l1 : PL), (∀ j, X.at (j + 1) = Y.at j) → l1.at 0 = (X.at 0).map (qe phi m2 m3 (f 0)) →
        (∀ j, l1.at (j + 1) = l.at j) →
        (∀ k, lineQ phi m2 m3 (.cons (f 0).1 (f 0).2.1 (f 0).2.2.1 (f 0).2.2.2.1 (f 0).2.2.2.2 (SL.of (fun d => f (d + 1)) n .nil)) X l k =
          lineQ phi m2 m3 (SL.of (fun d => f (d + 1)) n .nil) Y l1 k) → ∃ l' : PL,
        (∀ k, lineQ phi m2 m3 (.cons (f 0).1 (f 0).2.1 (f 0).2.2.1 (f 0).2.2.2.1 (f 0).2.2.2.2 (SL.of (fun d => f (d + 1)) n .nil)) X l k =
          k l') ∧ ∀ j, l'.at j = if j < n + 1 then (X.at (n + 1 - 1 - j)).map (qe phi m2 m3 (f (n + 1 - 1 - j))) else l.at (j - (n + 1)) := by
      intro Y l1 hY h0 hl hk
      obtain ⟨l2, h1, h2⟩ := ih (fun d => f (d + 1)) Y l1
      refine ⟨l2, fun k => by rw [hk, h1], fun j => ?_⟩
      rw [h2]
      rcases lt_trichotomy j n with h | h | h
      · rw [ite_eq_left h, ite_eq_left (by omega), ← hY, show n - 1 - j + 1 = n + 1 - 1 - j by omega]
      · subst h
        rw [ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _), Nat.sub_self, Nat.add_sub_cancel, Nat.sub_self, h0]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), show j - n = j - (n + 1) + 1 by omega, hl]
    rcases X with _ | X | ⟨a, b, c, d, e, X⟩
    · obtain ⟨l1, h1, h2⟩ := consNo_eq l
      exact aux .nil l1 (fun _ => rfl) (h2 0) (fun j => h2 (j + 1)) fun k =>
        h1 fun l => lineQ phi m2 m3 (SL.of (fun d => f (d + 1)) n .nil) .nil l k
    · obtain ⟨l1, h1, h2⟩ := consNo_eq l
      exact aux X l1 (fun _ => rfl) (h2 0) (fun j => h2 (j + 1)) fun k =>
        h1 fun l => lineQ phi m2 m3 (SL.of (fun d => f (d + 1)) n .nil) X l k
    · refine aux X (.yes (qe phi m2 m3 (f 0) (a, b, c, d, e)).1 (qe phi m2 m3 (f 0) (a, b, c, d, e)).2 l) (fun _ => rfl) rfl
        (fun _ => rfl) fun k => ?_
      refine (frc_eq _ _).trans ?_
      refine (frc_eq _ _).trans ?_
      exact frc_eq _ _

/-- The table of the second pair. -/
lemma tabQ_spec (phi m2 m3 w : ℕ) (n : ℕ) : ∀ (f : ℕ → ℕ → T5) (X : XL), ∃ l' : PL,
    (∀ k, tabQ phi m2 m3 (LL.of (fun r => SL.of (f r) w .nil) n .nil) X k = k l') ∧
      ∀ r d, d < w → l'.at (d + w * r) =
        if r < n then (X.at (w - 1 - d + r)).map (qe phi m2 m3 (f r (w - 1 - d))) else none := by
  have nil : ∀ j, PL.nil.at j = none := fun j => by rcases j with _ | j <;> rfl
  have xnil : ∀ j, XL.nil.at j = none := fun j => by rcases j with _ | j <;> rfl
  induction n with
  | zero => intro f X; exact ⟨.nil, fun _ => rfl, fun r d _ => by rw [nil]; simp⟩
  | succ n ih =>
    intro f X
    rw [LL.of_succ]
    have aux : ∀ Y : XL, (∀ j, X.at (j + 1) = Y.at j) →
        (∀ k, tabQ phi m2 m3 (.cons (SL.of (f 0) w .nil) (LL.of (fun r => SL.of (f (r + 1)) w .nil) n .nil)) X k =
          tabQ phi m2 m3 (LL.of (fun r => SL.of (f (r + 1)) w .nil) n .nil) Y fun l => lineQ phi m2 m3 (SL.of (f 0) w .nil) X l k) →
        ∃ l' : PL, (∀ k, tabQ phi m2 m3 (.cons (SL.of (f 0) w .nil) (LL.of (fun r => SL.of (f (r + 1)) w .nil) n .nil)) X k = k l') ∧
          ∀ r d, d < w → l'.at (d + w * r) =
            if r < n + 1 then (X.at (w - 1 - d + r)).map (qe phi m2 m3 (f r (w - 1 - d))) else none := by
      intro Y hY hk
      obtain ⟨l1, h1, h2⟩ := ih (fun r => f (r + 1)) Y
      obtain ⟨l2, h3, h4⟩ := lineQ_spec phi m2 m3 w (f 0) X l1
      refine ⟨l2, fun k => by rw [hk, h1, h3], fun r d hd => ?_⟩
      rw [h4]
      rcases r with _ | r
      · simp [hd]
      · rw [ite_eq_right (by rw [Nat.mul_succ]; omega), show d + w * (r + 1) - w = d + w * r by rw [Nat.mul_succ]; omega, h2 r d hd,
          ← hY, add_assoc]
        simp only [Nat.succ_lt_succ_iff]
    rcases X with _ | X | ⟨a, b, c, d, e, X⟩
    · exact ⟨.nil, fun _ => rfl, fun r d _ => by rw [nil, xnil]; simp⟩
    · exact aux X (fun _ => rfl) fun _ => rfl
    · exact aux X (fun _ => rfl) fun _ => rfl

end VolumeGap.SmallRange

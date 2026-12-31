/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: a block of the checker that succeeds
gives the gap for its tuples.
-/
import VolumeGap.SmallRangePair

namespace VolumeGap.SmallRange

/-- The sites of the lines. -/
def LP (S w κ : ℕ) : LL := LL.of (fun r => SL.of (fun d => pa S (81 * (w + 1)) (2 * d + κ) (2 * r + 1)) w .nil) 38 .nil
def LQ (S w κ : ℕ) : LL :=
  LL.of (fun r => SL.of (fun d => qa S (81 * (w + 1)) (81 * w) (2 * (w - 1 - d) + κ) (2 * r + 1)) w .nil) 38 .nil

/-- The table of the first pair exists. -/
lemma isP_ex {S e w κ u v : ℕ} (hp : (u + v + (κ + 1)) % 2 = 0) : ∃ P, IsP S e w κ u v P ∧
    ∀ k : PL → Bool, (xtab u v (κ + 1) (len u v (κ + 1)) fun X => tabP (36 + e) (m1N w) (LP S w κ) X k) = k P := by
  obtain ⟨X, h1, h2⟩ := xtab_spec hp
  obtain ⟨P, h3, h4⟩ := tabP_spec (36 + e) (m1N w) w 38 (fun r d => pa S (81 * (w + 1)) (2 * d + κ) (2 * r + 1)) X
  refine ⟨P, fun r d hd => ?_, fun k => by rw [h1]; exact h3 k⟩
  rw [h4 r d hd, h2]

lemma isQ_ex {S e w κ a z : ℕ} (hp : (a + z + (S + 3 - (κ + 2 * w))) % 2 = 0) : ∃ Q, IsQ S e w κ a z Q ∧
    ∀ k : PL → Bool, (xtab a z (S + 3 - (κ + 2 * w)) (len a z (S + 3 - (κ + 2 * w))) fun X =>
      tabQ (36 + e) (m2N w) (m3N w) (LQ S w κ) X k) = k Q := by
  obtain ⟨X, h1, h2⟩ := xtab_spec hp
  obtain ⟨Q, h3, h4⟩ := tabQ_spec (36 + e) (m2N w) (m3N w) w 38
    (fun r d => qa S (81 * (w + 1)) (81 * w) (2 * (w - 1 - d) + κ) (2 * r + 1)) X
  refine ⟨Q, fun r d hd => ?_, fun k => by rw [h1]; exact h3 k⟩
  rw [h4 r d hd, h2]

/-! ### The lists of tables -/

def QT.Mem (a z : ℕ) (Q : PL) : QT → Prop
  | .nil => False
  | .cons a' z' Q' T => (a' = a ∧ z' = z ∧ Q' = Q) ∨ T.Mem a z Q

lemma mem_sel {S u v a z : ℕ} {Q : PL} {T : QT} (h : T.Mem a z Q) (hn : need S a z u v = true) : (sel S u v T).Mem a z Q := by
  induction T with
  | nil => exact h
  | cons a' z' Q' T ih =>
    change QT.Mem a z Q (cond (need S a' z' u v) (QT.cons a' z' Q' (sel S u v T)) (sel S u v T))
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · rw [hn]; exact Or.inl ⟨rfl, rfl, rfl⟩
    · cases need S a' z' u v
      · exact ih h
      · exact Or.inr (ih h)

lemma all_mem {f : PL → Bool} {a z : ℕ} {Q : PL} {T : QT} (h : T.Mem a z Q)
    (hT : (QT.rec true (fun _ _ Q _ ih => and (f Q) ih) T : Bool) = true) : f Q = true := by
  induction T with
  | nil => exact h.elim
  | cons a' z' Q' T ih =>
    have h1 := (Bool.and_eq_true _ _).mp hT
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact h1.1
    · exact ih h h1.2

lemma runs_sound {S e w κ u v a z : ℕ} {K : PL → PL → ℕ → Bool} {E : ℕ} {T : QT} {Q : PL} (hp : (u + v + (κ + 1)) % 2 = 0)
    (h : runs K (36 + e) E (m1N w) (κ + 1) u v (LP S w κ) T = true) (hQ : T.Mem a z Q) :
    ∃ P, IsP S e w κ u v P ∧ start K E P Q = true := by
  obtain ⟨P, hP, hP'⟩ := isP_ex (S := S) (e := e) (w := w) hp
  rcases T with _ | ⟨a', z', Q', T⟩
  · exact hQ.elim
  · have h' : (xtab u v (κ + 1) (len u v (κ + 1)) fun X => tabP (36 + e) (m1N w) (LP S w κ) X fun P =>
        (QT.rec true (fun _ _ Q _ ih => and (start K E P Q) ih) (QT.cons a' z' Q' T) : Bool)) = true := h
    rw [hP'] at h'
    exact ⟨P, hP, all_mem (f := fun Q => start K E P Q) hQ h'⟩

lemma beq_tt {a b : ℕ} (h : a = b) : Nat.beq a b = true := by subst h; exact Nat.beq_refl a

/-- The list of the second pairs. -/
lemma buildQ_spec {S e w κ t a0 : ℕ} (hpar : ∀ a j, j % 2 = t → (a + (a + j) + (S + 3 - (κ + 2 * w))) % 2 = 0) (n : ℕ) :
    ∃ T : QT, (∀ k, buildQ (36 + e) (m2N w) (m3N w) (S + 3 - (κ + 2 * w)) t (LQ S w κ) a0 n k = k T) ∧
      ∀ i < n, ∀ j < 39 - (a0 + i), j % 2 = t → ∃ Q, IsQ S e w κ (a0 + i) (a0 + i + j) Q ∧ T.Mem (a0 + i) (a0 + i + j) Q := by
  -- the inner loop
  have inner : ∀ (a m : ℕ) (T : QT), ∃ T' : QT, (∀ k : QT → Bool, (Nat.rec (fun T => k T) (fun j ih' T => frc (Nat.add a j) fun z =>
      cond (Nat.beq (Nat.mod j 2) t) (xtab a z (S + 3 - (κ + 2 * w)) (len a z (S + 3 - (κ + 2 * w))) fun X =>
        tabQ (36 + e) (m2N w) (m3N w) (LQ S w κ) X fun Q => ih' (QT.cons a z Q T)) (ih' T)) m : QT → Bool) T = k T') ∧
      (∀ a' z' Q, T.Mem a' z' Q → T'.Mem a' z' Q) ∧
      ∀ j < m, j % 2 = t → ∃ Q, IsQ S e w κ a (a + j) Q ∧ T'.Mem a (a + j) Q := by
    intro a m
    induction m with
    | zero => intro T; exact ⟨T, fun _ => rfl, fun _ _ _ h => h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ m ih =>
      intro T
      by_cases ht : m % 2 = t
      · obtain ⟨Q, hQ, hQ'⟩ := isQ_ex (S := S) (e := e) (w := w) (κ := κ) (hpar a m ht)
        obtain ⟨T', h1, h2, h3⟩ := ih (QT.cons a (a + m) Q T)
        refine ⟨T', fun k => ?_, fun a' z' Q' h => h2 _ _ _ (Or.inr h), fun j hj hjt => ?_⟩
        · refine (frc_eq _ _).trans ?_
          have : Nat.beq (Nat.mod m 2) t = true := beq_tt ht
          rw [this, Bool.cond_true]
          exact (hQ' _).trans (h1 k)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
          · exact h3 j h hjt
          · exact ⟨Q, hQ, h2 _ _ _ (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · obtain ⟨T', h1, h2, h3⟩ := ih T
        refine ⟨T', fun k => ?_, h2, fun j hj hjt => ?_⟩
        · refine (frc_eq _ _).trans ?_
          have : Nat.beq (Nat.mod m 2) t = false := by
            rw [Bool.eq_false_iff]; intro h; exact ht (Nat.eq_of_beq_eq_true h)
          rw [this, Bool.cond_false]
          exact h1 k
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
          · exact h3 j h hjt
          · exact absurd hjt ht
  have outer : ∀ (n : ℕ) (T : QT), ∃ T' : QT, (∀ k : QT → Bool, (Nat.rec (fun T => k T) (fun i ih T => frc (Nat.add a0 i) fun a =>
      Nat.rec (fun T => ih T) (fun j ih' T => frc (Nat.add a j) fun z =>
        cond (Nat.beq (Nat.mod j 2) t) (xtab a z (S + 3 - (κ + 2 * w)) (len a z (S + 3 - (κ + 2 * w))) fun X =>
          tabQ (36 + e) (m2N w) (m3N w) (LQ S w κ) X fun Q => ih' (QT.cons a z Q T)) (ih' T)) (Nat.sub 39 a) T) n : QT → Bool) T =
        k T') ∧ (∀ a' z' Q, T.Mem a' z' Q → T'.Mem a' z' Q) ∧
      ∀ i < n, ∀ j < 39 - (a0 + i), j % 2 = t → ∃ Q, IsQ S e w κ (a0 + i) (a0 + i + j) Q ∧ T'.Mem (a0 + i) (a0 + i + j) Q := by
    intro n
    induction n with
    | zero => intro T; exact ⟨T, fun _ => rfl, fun _ _ _ h => h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    | succ n ih =>
      intro T
      obtain ⟨T1, h1, h2, h3⟩ := inner (a0 + n) (39 - (a0 + n)) T
      obtain ⟨T2, h4, h5, h6⟩ := ih T1
      refine ⟨T2, fun k => ?_, fun a' z' Q h => h5 _ _ _ (h2 _ _ _ h), fun i hi j hj hjt => ?_⟩
      · refine (frc_eq _ _).trans ?_
        exact (h1 _).trans (h4 k)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact h6 i h j hj hjt
        · obtain ⟨Q, hQ, hQ'⟩ := h3 j hj hjt
          exact ⟨Q, hQ, h5 _ _ _ hQ'⟩
  obtain ⟨T, h1, -, h3⟩ := outer n .nil
  exact ⟨T, h1, h3⟩

lemma rec_and {f : ℕ → Bool} {m : ℕ} (h : (Nat.rec true (fun i ih => and ih (f i)) m : Bool) = true) : ∀ i < m, f i = true := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    have h1 := (Bool.and_eq_true _ _).mp h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | rfl
    · exact ih h1.1 i h2
    · exact h1.2

/-- The block with its constants. -/
lemma block_eq (S e t a0 n u0 m w κ : ℕ) (hw : (S + 1) / 2 = w) (hκ : (S + t + 1) % 2 = κ) : block S e t a0 n u0 m =
    buildQ (36 + e) (m2N w) (m3N w) (S + 3 - (κ + 2 * w)) t (LQ S w κ) a0 n fun T =>
      Nat.rec true (fun i ih => and ih (frc (Nat.add u0 i) fun u =>
        Nat.rec true (fun j ih' => and ih' (frc (Nat.add u j) fun v =>
          cond (Nat.beq (Nat.mod j 2) ((S + t) % 2)) (runs (Run (w + 1) (lamN w e) (36 + e) (m3N w)) (36 + e)
            (1208925819614629174706176 * (ones 81 (w + 1 + 1) * ones (81 * (w + 1 + 1)) (w + 1 + 1))) (m1N w) (κ + 1) u v (LP S w κ)
              (sel S u v T)) true)) (Nat.sub 39 u))) m := by
  subst hw hκ
  unfold block
  iterate 8 refine (frc_eq _ _).trans ?_
  refine (linesP_eq _ _ _ _ _ _).trans ?_
  refine (linesQ_eq _ _ _ _ _ _ _).trans ?_
  exact cst_eq _ _ _

/-- **A block that succeeds gives the gap.** -/
theorem block_sound {S e t a0 n u0 m a z u v : ℕ} (hb : block S e t a0 n u0 m = true) (hS : 6 ≤ S) (hS' : S ≤ 38) (he : 4 ≤ e)
    (he' : e ≤ 8) (ht : t = 0 ∨ t = 1 ∧ S % 2 = 1) (ha : a0 ≤ a) (ha' : a < a0 + n) (haz : a ≤ z) (hz : z ≤ 38)
    (hzt : (z - a) % 2 = t) (hu : u0 ≤ u) (hu' : u < u0 + m) (huv : u ≤ v) (hv : v ≤ 38) (hvt : (v - u) % 2 = (S + t) % 2)
    (hn : need S a z u v = true) : GapAtLeast (gridMatrix 2 2 S u v a z) 4.5579607 := by
  obtain ⟨w, hw⟩ : ∃ w, (S + 1) / 2 = w := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, (S + t + 1) % 2 = κ := ⟨_, rfl⟩
  rw [block_eq S e t a0 n u0 m w κ hw hκ] at hb
  obtain ⟨T, h1, h2⟩ := buildQ_spec (S := S) (e := e) (w := w) (κ := κ) (t := t) (a0 := a0) (fun a j hj => by omega) n
  rw [h1] at hb
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le haz
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le huv
  obtain ⟨Q, hQ, hQ'⟩ := h2 i (by omega) j (by omega) (by omega)
  have h3 := rec_and hb i' (by omega)
  rw [frc_eq] at h3
  have h4 := rec_and h3 j' (show j' < 39 - (u0 + i') by omega)
  rw [frc_eq] at h4
  have h5 : Nat.beq (Nat.mod j' 2) ((S + t) % 2) = true := beq_tt (show j' % 2 = _ by omega)
  rw [h5, Bool.cond_true] at h4
  obtain ⟨P, hP, hs⟩ := runs_sound (by change (u0 + i' + (u0 + i' + j') + (κ + 1)) % 2 = 0; omega) h4 (mem_sel hQ' hn)
  exact pair_sound ⟨by omega, by omega, hS', by omega, by omega, by omega, by omega, hv, by omega, hz⟩ he he' hP hQ hs

end VolumeGap.SmallRange

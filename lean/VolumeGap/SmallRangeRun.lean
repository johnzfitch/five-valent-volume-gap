/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: if the elimination of a pair of tables
succeeds, their quadratic form is large.
-/
import VolumeGap.SmallRangeStep

namespace VolumeGap.SmallRange

open Finset

/-- The entry of a table at the site `k`. -/
def PL.at : PL → ℕ → Option (ℕ × ℕ)
  | .nil, _ => none
  | .no _, 0 => none
  | .no l, k + 1 => l.at k
  | .yes p t _, 0 => some (p, t)
  | .yes _ _ l, k + 1 => l.at k

/-- The elimination with its constants; the window has `n + 1` rows. -/
noncomputable def Run (n lam phi mp : ℕ) : PL → PL → ℕ → Bool :=
  run (81 * ((n + 1) * n) + 34) (70368727400448 * ones 81 (n + 1)) (2417851639229258315857920 * ones 81 (n + 1)) phi mp
    (81 * n) (lam + 16777343) (16777216 * ones 81 (n + 1) + Nat.shiftLeft lam (81 * n)) (ones (81 * n) (n + 1))
    (2417851639229258349412351 * ones (81 * (n + 1)) (n + 1))
    (16777216 * ones (81 * (n + 1)) (n + 1) + Nat.shiftLeft lam (81 * (n + 1) * n))
    (2417851639229241169543168 * (ones 81 n * ones (81 * (n + 1)) n)) (81 * (n + 2))
    (Nat.succ (1208925819614629174706176 * (ones 81 (n + 1) + ones (81 * (n + 1)) (n + 1) - 1)))

/-- The part of the quadratic form that belongs to the site `k`; `X k i` is the lane `i` of its row. -/
def rowF (n : ℕ) (X : ℕ → ℕ → ℕ) (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  X k n * z k ^ 2 + 2 * z k * ∑ i ∈ range n, X k i * z (k + (n - i))

/-- The rows of two tables. -/
def Rows (n phi mp : ℕ) (P Q : PL) (X : ℕ → ℕ → ℕ) : Prop :=
  ∀ k p t q r, P.at k = some (p, t) → Q.at k = some (q, r) → (∀ i < n + 1, X k i < 2 ^ 45) ∧
    p + (q + Nat.land (Nat.shiftRight (t * r) phi) mp) = lan 81 (n + 1) (X k)

/-- The form of the window. -/
def winF (n : ℕ) (e : ℕ → ℕ → ℤ) (z : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), e i j * (z (n - i) * z (n - j))

lemma winF_shf (n : ℕ) (f : ℕ → ℕ → ℤ) (z : ℕ → ℝ) :
    winF n (shf f) (fun k => z (k + 1)) = ∑ i ∈ range n, ∑ j ∈ range n, f i j * (z (n - i) * z (n - j)) := by
  have h0 : ∀ j, shf f 0 j = 0 := fun j => by simp [shf]
  have h1 : ∀ i, shf f i 0 = 0 := fun j => by simp [shf]
  have h2 : ∀ i j, shf f (i + 1) (j + 1) = f i j := fun i j => by simp [shf]
  unfold winF
  rw [sum_range_succ']
  simp only [h0, Int.cast_zero, zero_mul, sum_const_zero, add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_range_succ', h1, Int.cast_zero, zero_mul, add_zero]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hi
  have := mem_range.1 hj
  rw [h2, show n - (i + 1) + 1 = n - i by omega, show n - (j + 1) + 1 = n - j by omega]

lemma winF_split {n : ℕ} {e : ℕ → ℕ → ℤ} (hs : ∀ i j, e i j = e j i) (z : ℕ → ℝ) :
    winF n e z = e n n * z 0 ^ 2 + 2 * z 0 * ∑ i ∈ range n, e i n * z (n - i) +
      ∑ i ∈ range n, ∑ j ∈ range n, e i j * (z (n - i) * z (n - j)) := by
  unfold winF
  rw [sum_range_succ, sum_congr rfl fun i _ => sum_range_succ _ n, sum_add_distrib, sum_range_succ, Nat.sub_self]
  have h : ∑ j ∈ range n, (e n j : ℝ) * (z 0 * z (n - j)) = ∑ i ∈ range n, (e i n : ℝ) * (z (n - i) * z 0) :=
    sum_congr rfl fun i _ => by rw [hs n i]; ring
  rw [h, mul_sum]
  have h2 : ∑ i ∈ range n, 2 * z 0 * ((e i n : ℝ) * z (n - i)) = 2 * ∑ i ∈ range n, (e i n : ℝ) * (z (n - i) * z 0) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [h2]; ring

lemma rowF_succ (n : ℕ) (X : ℕ → ℕ → ℕ) (z : ℕ → ℝ) (k : ℕ) :
    rowF n X z (k + 1) = rowF n (fun k => X (k + 1)) (fun k => z (k + 1)) k := by
  unfold rowF
  refine congrArg₂ (· + ·) rfl (congrArg _ (sum_congr rfl fun i _ => ?_))
  rw [show k + 1 + (n - i) = k + (n - i) + 1 by ring]

/-- The sum that the elimination bounds from below. -/
def tot (n lam : ℕ) (X : ℕ → ℕ → ℕ) (z : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ range N, (rowF n X z k + ((n : ℝ) * (min k n : ℕ) - lam) * z k ^ 2)

/-- One pivot in the form. -/
lemma tot_step {n lam : ℕ} {X : ℕ → ℕ → ℕ} {z : ℕ → ℝ} {N : ℕ} {e f : ℕ → ℕ → ℤ} {w : ℕ → ℤ} {q : ℝ}
    (hN : ∀ k, N ≤ k → z (k + 1) = 0) (hs : ∀ i j, e i j = e j i)
    (hw : ∀ i < n, (w i : ℝ) = e i n + X 0 i) (hwn : (w n : ℝ) = e n n + X 0 n - lam) (hd : (0 : ℝ) < w n) (hq : 1 ≤ q * w n)
    (hf : ∀ i < n, ∀ j < n, |(f i j : ℝ) - (e i j - q * (w i * w j))| ≤ 1)
    (ih : 0 ≤ winF n (shf f) (fun k => z (k + 1)) + tot n lam (fun k => X (k + 1)) (fun k => z (k + 1)) N) :
    0 ≤ winF n e z + tot n lam X z (N + 1) := by
  have h1 := elim_form (n := n) (e := fun i j => (e i j : ℝ)) (f := fun i j => (f i j : ℝ)) (w := fun i => (w i : ℝ))
    (z := fun i => z (n - i)) (d := w n) (q := q) (x := z 0) hq hd hf
  rw [winF_shf] at ih
  rw [winF_split hs]
  unfold tot at ih ⊢
  beta_reduce at ih
  rw [sum_range_succ']
  have h2 : ∑ k ∈ range N, (rowF n X z (k + 1) + ((n : ℝ) * (min (k + 1) n : ℕ) - lam) * z (k + 1) ^ 2) =
      ∑ k ∈ range N, (rowF n (fun k => X (k + 1)) (fun k => z (k + 1)) k + ((n : ℝ) * (min k n : ℕ) - lam) * z (k + 1) ^ 2) +
        n * ∑ k ∈ range N, (if k < n then z (k + 1) ^ 2 else 0) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [rowF_succ]
    split_ifs with h
    · rw [min_eq_left (show k + 1 ≤ n from h), min_eq_left h.le]; push_cast; ring
    · rw [min_eq_right (show n ≤ k + 1 by omega), min_eq_right (not_lt.1 h)]; ring
  have h3 : ∑ i ∈ range n, z (n - i) ^ 2 ≤ ∑ k ∈ range N, (if k < n then z (k + 1) ^ 2 else 0) := by
    have e1 : ∑ i ∈ range n, z (n - i) ^ 2 = ∑ k ∈ range n, z (k + 1) ^ 2 := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.1 hi
      rw [show n - (n - 1 - i) = i + 1 by omega]
    rw [e1, ← sum_filter, ← sum_filter_ne_zero]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨h4, h5⟩ := mem_filter.1 hk
    refine mem_filter.2 ⟨mem_range.2 ?_, mem_range.1 h4⟩
    by_contra h6
    exact h5 (by rw [hN k (not_lt.1 h6)]; ring)
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
  have h5 : rowF n X z 0 = X 0 n * z 0 ^ 2 + 2 * z 0 * ∑ i ∈ range n, X 0 i * z (n - i) := by
    unfold rowF; simp only [zero_add]
  have h6 : ∑ i ∈ range n, (w i : ℝ) * z (n - i) = ∑ i ∈ range n, e i n * z (n - i) + ∑ i ∈ range n, X 0 i * z (n - i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [hw i (mem_range.1 hi)]; ring
  rw [h2, h5]
  rw [h6, hwn] at h1
  have h7 : ((n : ℝ) * (min 0 n : ℕ) - lam) = -lam := by simp
  rw [h7]
  linarith

/-- A site outside the region in the form. -/
lemma tot_skip {n lam : ℕ} {X : ℕ → ℕ → ℕ} {z : ℕ → ℝ} {N : ℕ} {e : ℕ → ℕ → ℤ} (hs : ∀ i j, e i j = e j i) (h0 : z 0 = 0)
    (ih : 0 ≤ winF n (shf e) (fun k => z (k + 1)) + tot n lam (fun k => X (k + 1)) (fun k => z (k + 1)) N) :
    0 ≤ winF n e z + tot n lam X z (N + 1) := by
  rw [winF_shf] at ih
  rw [winF_split hs]
  unfold tot at ih ⊢
  beta_reduce at ih
  rw [sum_range_succ']
  have h2 : ∑ k ∈ range N, (rowF n (fun k => X (k + 1)) (fun k => z (k + 1)) k + ((n : ℝ) * (min k n : ℕ) - lam) * z (k + 1) ^ 2) ≤
      ∑ k ∈ range N, (rowF n X z (k + 1) + ((n : ℝ) * (min (k + 1) n : ℕ) - lam) * z (k + 1) ^ 2) := by
    refine sum_le_sum fun k _ => ?_
    rw [rowF_succ]
    have h3 : ((min k n : ℕ) : ℝ) ≤ (min (k + 1) n : ℕ) := by exact_mod_cast min_le_min_right n (Nat.le_succ k)
    have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
    have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (z (k + 1)))
    linarith
  have h5 : rowF n X z 0 = 0 := by unfold rowF; rw [h0]; ring
  rw [h5, h0]
  linarith

/-- The step of a site outside the region, as the checker writes it. -/
lemma run_skip (sr kb hm phi mp top kd kr jj cm kc ma sl a E : ℕ) (P Q P' Q' : PL)
    (h : (P' = .no P ∧ Q' = .no Q) ∨ (∃ q r, P' = .no P ∧ Q' = .yes q r Q) ∨ ∃ p t, P' = .yes p t P ∧ Q' = .no Q) :
    run sr kb hm phi mp top kd kr jj cm kc ma sl (Nat.succ a) P' Q' E =
      run sr kb hm phi mp top kd kr jj cm kc ma sl (Nat.succ a) P Q
        (Nat.shiftLeft (Nat.land E ma) sl + (a + Nat.land E 4294967295)) := by
  have e : ∀ (A g : ℕ) (k : ℕ → Bool), prd (Nat.add A (Nat.add (Nat.succ a) g)) k = k (A + (a + g)) := fun A g k => by
    rw [prd_eq]
    exact congrArg k (show A + (a + 1 + g) - 1 = A + (a + g) by omega)
  rcases h with ⟨rfl, rfl⟩ | ⟨q, r, rfl, rfl⟩ | ⟨p, t, rfl, rfl⟩ <;> exact e _ _ _

lemma land_tag' (E : ℕ) : Nat.land E 4294967295 < 2 ^ 32 := by
  rw [show (4294967295 : ℕ) = 2 ^ 32 - 1 by norm_num, land_mask]; exact Nat.mod_lt _ (by norm_num)

lemma land_tag (E : ℕ) : Nat.land E 4294967295 < 2 ^ 34 := (land_tag' E).trans (by norm_num)

lemma shift_tag (u g : ℕ) (hg : g < 2 ^ 32) : Nat.shiftRight (Nat.add (Nat.shiftLeft u 32) g) 32 = u := by
  change (u <<< 32 + g) >>> 32 = u
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega

/-- The step of a site in the region, as the checker writes it. -/
lemma run_yes (sr kb hm phi mp top kd kr jj cm kc ma sl a p t q r E u : ℕ) (P Q : PL)
    (hu : u = Nat.sub (Nat.add (Nat.shiftRight E sr) (Nat.add p (Nat.add q
        (Nat.land (Nat.shiftRight (Nat.mul t r) phi) mp)))) kb)
    (h : run sr kb hm phi mp top kd kr jj cm kc ma sl (Nat.succ a) (.yes p t P) (.yes q r Q) E = true) :
    Nat.land u hm = 0 ∧ ∃ m, u >>> top - kd = m + 1 ∧
      run sr kb hm phi mp top kd kr jj cm kc ma sl (Nat.succ a) P Q
        (Nat.shiftLeft (Nat.land (Nat.sub E (Nat.mul (Nat.mul (qf m) (Nat.sub u kr))
          (Nat.sub (Nat.land (Nat.mul u jj) cm) kc))) ma) sl + (a + m)) = true := by
  have hU := shift_tag u _ (land_tag' E)
  have h1 : (Nat.rec (motive := fun _ => Bool) (Nat.rec (motive := fun _ => Bool) false (fun m _ =>
          prd (Nat.add (Nat.shiftLeft (Nat.land (Nat.sub E (Nat.mul (Nat.mul (qf m) (Nat.sub u kr))
              (Nat.sub (Nat.land (Nat.mul u jj) cm) kc))) ma) sl) (Nat.add (Nat.succ a) m))
            (run sr kb hm phi mp top kd kr jj cm kc ma sl (Nat.succ a) P Q))
        (Nat.sub (Nat.shiftRight u top) kd)) (fun _ _ => false) (Nat.land u hm) : Bool) = true := by
    rw [← h, ← hU, hu]; rfl
  rcases hl : Nat.land u hm with _ | l
  swap
  · rw [hl] at h1; exact absurd h1 (by simp)
  rw [hl] at h1
  rcases hm : Nat.sub (Nat.shiftRight u top) kd with _ | m
  · rw [hm] at h1; exact absurd h1 (by simp)
  rw [hm] at h1
  dsimp only at h1
  rw [prd_eq] at h1
  refine ⟨rfl, m, hm, ?_⟩
  rw [← h1]
  refine congrArg _ ?_
  change _ = Nat.shiftLeft _ _ + (a + 1 + m) - 1
  omega

/-- **The elimination is sound.** -/
theorem run_sound {n lam phi mp : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 20) : ∀ (P Q : PL) (E : ℕ) (e : ℕ → ℕ → ℤ) (X : ℕ → ℕ → ℕ)
    (z : ℕ → ℝ) (N : ℕ), Run n lam phi mp P Q E = true → Win n E e → Bd n e → Rows n phi mp P Q X →
    (∀ k, z k ≠ 0 → (P.at k).isSome ∧ (Q.at k).isSome) → (∀ k, N ≤ k → z k = 0) → 0 ≤ winF n e z + tot n lam X z N := by
  have zero : ∀ (e : ℕ → ℕ → ℤ) (X : ℕ → ℕ → ℕ) (z : ℕ → ℝ) (N : ℕ), (∀ k, z k = 0) → 0 ≤ winF n e z + tot n lam X z N := by
    intro e X z N hz
    simp [winF, tot, rowF, hz]
  have skip : ∀ (P Q P' Q' : PL) (E : ℕ) (e : ℕ → ℕ → ℤ) (X : ℕ → ℕ → ℕ) (z : ℕ → ℝ) (N : ℕ),
      (∀ k, P'.at (k + 1) = P.at k) → (∀ k, Q'.at (k + 1) = Q.at k) → (P'.at 0 = none ∨ Q'.at 0 = none) →
      Run n lam phi mp P Q (Nat.shiftLeft (Nat.land E (2417851639229241169543168 * (ones 81 n * ones (81 * (n + 1)) n)))
        (81 * (n + 2)) + (1208925819614629174706176 * (ones 81 (n + 1) + ones (81 * (n + 1)) (n + 1) - 1) +
          Nat.land E 4294967295)) = true →
      Win n E e → Bd n e → Rows n phi mp P' Q' X →
      (∀ k, z k ≠ 0 → (P'.at k).isSome ∧ (Q'.at k).isSome) → (∀ k, N ≤ k → z k = 0) →
      (∀ (E : ℕ) (e : ℕ → ℕ → ℤ) (X : ℕ → ℕ → ℕ) (z : ℕ → ℝ) (N : ℕ), Run n lam phi mp P Q E = true → Win n E e → Bd n e →
        Rows n phi mp P Q X → (∀ k, z k ≠ 0 → (P.at k).isSome ∧ (Q.at k).isSome) → (∀ k, N ≤ k → z k = 0) →
          0 ≤ winF n e z + tot n lam X z N) → 0 ≤ winF n e z + tot n lam X z N := by
    intro P Q P' Q' E e X z N hP hQ h0 hr hw hb hX hz hN ih
    have hz0 : z 0 = 0 := by
      by_contra h
      have := hz 0 h
      rcases h0 with h0 | h0 <;> rw [h0] at this <;> simp at this
    rcases N with _ | N
    · exact zero _ _ _ _ fun k => hN k (Nat.zero_le k)
    · obtain ⟨h1, h2⟩ := skip_win hw hb hn (land_tag E)
      refine tot_skip hb.symm hz0 (ih _ _ (fun k => X (k + 1)) (fun k => z (k + 1)) N hr h1 h2 ?_ ?_ ?_)
      · intro k p t q r hp hq
        exact hX (k + 1) p t q r (by rw [hP, hp]) (by rw [hQ, hq])
      · intro k hk
        have := hz (k + 1) hk
        rwa [hP, hQ] at this
      · intro k hk; exact hN (k + 1) (by omega)
  intro P
  induction P with
  | nil =>
    intro Q E e X z N _ _ _ _ hz _
    exact zero _ _ _ _ fun k => by by_contra h; exact absurd (hz k h).1 (by simp [PL.at])
  | no P ih =>
    intro Q E e X z N hr hw hb hX hz hN
    rcases Q with _ | Q | ⟨q, r, Q⟩
    · exact zero _ _ _ _ fun k => by by_contra h; exact absurd (hz k h).2 (by simp [PL.at])
    · refine skip P Q _ _ E e X z N (fun k => rfl) (fun k => rfl) (Or.inl rfl) ?_ hw hb hX hz hN (ih Q)
      unfold Run at hr ⊢
      rwa [run_skip _ _ _ _ _ _ _ _ _ _ _ _ _ _ E P Q _ _ (Or.inl ⟨rfl, rfl⟩)] at hr
    · refine skip P Q _ _ E e X z N (fun k => rfl) (fun k => rfl) (Or.inl rfl) ?_ hw hb hX hz hN (ih Q)
      unfold Run at hr ⊢
      rwa [run_skip _ _ _ _ _ _ _ _ _ _ _ _ _ _ E P Q _ _ (Or.inr (Or.inl ⟨_, _, rfl, rfl⟩))] at hr
  | yes p t P ih =>
    intro Q E e X z N hr hw hb hX hz hN
    rcases Q with _ | Q | ⟨q, r, Q⟩
    · exact zero _ _ _ _ fun k => by by_contra h; exact absurd (hz k h).2 (by simp [PL.at])
    · refine skip P Q _ _ E e X z N (fun k => rfl) (fun k => rfl) (Or.inr rfl) ?_ hw hb hX hz hN (ih Q)
      unfold Run at hr ⊢
      rwa [run_skip _ _ _ _ _ _ _ _ _ _ _ _ _ _ E P Q _ _ (Or.inr (Or.inr ⟨_, _, rfl, rfl⟩))] at hr
    · rcases N with _ | N
      · exact zero _ _ _ _ fun k => hN k (Nat.zero_le k)
      obtain ⟨hx, hx'⟩ := hX 0 p t q r rfl rfl
      -- the pivot row
      set u : ℕ := Nat.sub (Nat.add (Nat.shiftRight E (81 * ((n + 1) * n) + 34)) (Nat.add p (Nat.add q
        (Nat.land (Nat.shiftRight (Nat.mul t r) phi) mp)))) (70368727400448 * ones 81 (n + 1)) with hu
      unfold Run at hr
      obtain ⟨hl, m, hm', hr'⟩ := run_yes _ _ _ _ _ _ _ _ _ _ _ _ _ _ p t q r E u P Q hu hr
      have hu0 : u ≠ 0 := by
        intro h; rw [h, Nat.zero_shiftRight, Nat.zero_sub] at hm'; omega
      have hrow : u = lan 81 (n + 1) (fun i => (2 ^ 46 + e i n).toNat + X 0 i) - 70368727400448 * ones 81 (n + 1) := by
        rw [← lan_add, ← win_row hw hb hn hn1, ← hx']; rfl
      obtain ⟨v, hv, hv1, hv2⟩ := row_lanes (fun i hi => by
        have h1 := abs_le.1 (hb.small hn (Nat.lt_succ_iff.1 hi) le_rfl)
        have h2 := hx i hi
        omega) hrow hu0 hl
      have hvn : v n = m + 1 + (lam + 16777343) := by
        have h1 : u >>> (81 * n) = v n := by
          rw [hv, Nat.shiftRight_eq_div_pow, lan_succ, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt, add_zero]
          exact lan_lt fun i hi => (hv1 i (by omega)).trans (by norm_num)
        rw [h1] at hm'; omega
      have hvi : ∀ i < n + 1, (v i : ℤ) = 16777216 + e i n + X 0 i := fun i hi => by
        have h1 := abs_le.1 (hb.small hn (Nat.lt_succ_iff.1 hi) le_rfl)
        have h2 := hv2 i hi
        omega
      obtain ⟨f, hf1, hf2, hf3⟩ := piv_win hw hb hn1 hn hv1 hvn hv
      have hwn : ent n lam v n = m + 128 := by
        unfold ent; rw [ite_eq_left rfl, hvn]; push_cast; ring
      have hwn' : ((ent n lam v n : ℤ) : ℝ) = m + 128 := by rw [hwn]; push_cast; ring
      refine tot_step (w := ent n lam v) (q := qf m / 2 ^ 34) (fun k hk => hN (k + 1) (by omega)) hb.symm (fun i hi => ?_) ?_ ?_ ?_ hf3 ?_
      · unfold ent; rw [ite_eq_right (by omega), hvi i (by omega)]; push_cast; ring
      · unfold ent; rw [ite_eq_left rfl, hvi n (by omega)]; push_cast; ring
      · rw [hwn']; positivity
      · rw [hwn']; exact qf_mul m
      · refine ih Q _ _ (fun k => X (k + 1)) (fun k => z (k + 1)) N ?_ hf1 hf2 (fun k p t q r hp hq => hX (k + 1) p t q r hp hq)
          (fun k hk => hz (k + 1) hk) fun k hk => hN (k + 1) (by omega)
        unfold Run; exact hr'

end VolumeGap.SmallRange

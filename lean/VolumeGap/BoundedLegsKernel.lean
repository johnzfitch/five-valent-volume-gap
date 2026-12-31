/-
"The Volume Gap at Five-Valent Vertices", Theorem 7.3 and Appendix G: the finite calculation for three bounded legs,
`boundedLegsCheck`, proved in the kernel. The slices `S = 1`, `S = 2` and the vertices with an outer leg `1` come from
the earlier theorems; for the other vertices the tables of `BoundedLegsKernel1`, …, `BoundedLegsKernel11` are
checked by `blkTriple`, and `blkTriple_sound` gives the gap.
-/
import VolumeGap.BoundedLegsGap
import VolumeGap.BoundedLegsKernel1
import VolumeGap.BoundedLegsKernel2
import VolumeGap.BoundedLegsKernel3
import VolumeGap.BoundedLegsKernel4
import VolumeGap.BoundedLegsKernel5
import VolumeGap.BoundedLegsKernel6
import VolumeGap.BoundedLegsKernel7
import VolumeGap.BoundedLegsKernel8
import VolumeGap.BoundedLegsKernel9
import VolumeGap.BoundedLegsKernel10
import VolumeGap.BoundedLegsKernel11
import VolumeGap.StarkWindows
import VolumeGap.SpinOne
import SharpHalfGap.Sharp

namespace VolumeGap

open Matrix Finset

/-! ### The order of the legs -/

lemma blk_perm12 {S a b c d : ℕ} {g : ℝ} (h : GapAtLeast (gridMatrix 2 2 S b a c d) g) :
    GapAtLeast (gridMatrix 2 2 S a b c d) g :=
  (gap_perm S ![a, b, c, d] (Equiv.swap 0 1) g).1 h

lemma blk_perm23 {S a b c d : ℕ} {g : ℝ} (h : GapAtLeast (gridMatrix 2 2 S a c b d) g) :
    GapAtLeast (gridMatrix 2 2 S a b c d) g :=
  (gap_perm S ![a, b, c, d] (Equiv.swap 1 2) g).1 h

lemma blk_perm34 {S a b c d : ℕ} {g : ℝ} (h : GapAtLeast (gridMatrix 2 2 S a b d c) g) :
    GapAtLeast (gridMatrix 2 2 S a b c d) g :=
  (gap_perm S ![a, b, c, d] (Equiv.swap 2 3) g).1 h

/-! ### The soundness of the tables -/

lemma blkOne_sound {M' S S0 S1 τ e a b c d : ℕ} (hab : a ≤ b) (hc : c ≤ 6) (hM : d + M' = S + 32) (hM' : M' ≤ 50)
    (hpar : (a + b + c + M') % 2 = 0) (h0 : S0 ≤ S) (h1 : S ≤ S1) (h : blkOne M' S0 S1 τ e a b c = true) :
    GapAtLeast (gridMatrix 2 2 S a b c d) 4.5579607 := by
  unfold blkOne at h
  simp only [blkF_eq] at h
  have hU : Nat.div (Nat.add 32 (Nat.add (Nat.add (Nat.sub b a) c) M')) 2 = (32 + (b - a + c + M')) / 2 := rfl
  have hV : Nat.div (Nat.sub (Nat.add 96 (Nat.sub b a)) (Nat.add c M')) 2 = (96 + (b - a) - (c + M')) / 2 := rfl
  rw [hU, hV] at h
  exact blkCheck_sound ⟨hab, by omega, by omega⟩ h h0 h1

lemma blkChain_cons (a b c M' k : ℕ) (l : List ℕ) (S : ℕ) (h : blkChain a b c M' (k :: l) S = true) :
    (Bool.rec (Bool.rec (blkOne M' S (k / 8 % 256) (k / 4 % 2) (k / 2048) b c a)
        (blkOne M' S (k / 8 % 256) (k / 4 % 2) (k / 2048) a c b) (Nat.beq (k % 4) 1))
      (blkOne M' S (k / 8 % 256) (k / 4 % 2) (k / 2048) a b c) (Nat.beq (k % 4) 0) : Bool) = true ∧
      blkChain a b c M' l (k / 8 % 256 + 1) = true := by
  change blkF (k / 8 % 256) (fun S1 => blkF (k / 4 % 2) fun τ => blkF (k / 2048) fun e =>
    and (Bool.rec (Bool.rec (blkOne M' S S1 τ e b c a) (blkOne M' S S1 τ e a c b) (Nat.beq (k % 4) 1))
      (blkOne M' S S1 τ e a b c) (Nat.beq (k % 4) 0)) (blkF (S1 + 1) (blkChain a b c M' l))) = true at h
  rw [blkF_eq, blkF_eq, blkF_eq, blkF_eq] at h
  exact (Bool.and_eq_true _ _).mp h

lemma blkChain_sound {a b c M' : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 6) (hM' : M' ≤ 50)
    (hpar : (a + b + c + M') % 2 = 0) : ∀ (l : List ℕ) (S0 : ℕ), blkChain a b c M' l S0 = true →
    ∀ S d, S0 ≤ S → S ≤ 226 → d + M' = S + 32 → GapAtLeast (gridMatrix 2 2 S a b c d) 4.5579607
  | [], S0, h, S, d, h0, h1, _ => by
    have : 227 ≤ S0 := Nat.le_of_ble_eq_true h
    omega
  | k :: l, S0, h, S, d, h0, h1, hd => by
    obtain ⟨h2, h3⟩ := blkChain_cons a b c M' k l S0 h
    rcases Nat.lt_or_ge (k / 8 % 256) S with h4 | h4
    · exact blkChain_sound hab hbc hc hM' hpar l _ h3 S d h4 h1 hd
    · cases h5 : Nat.beq (k % 4) 0 with
      | true =>
        rw [h5] at h2
        exact blkOne_sound hab hc hd hM' hpar h0 h4 h2
      | false =>
        rw [h5] at h2
        cases h6 : Nat.beq (k % 4) 1 with
        | true =>
          rw [h6] at h2
          exact blk_perm23 (blkOne_sound (hab.trans hbc) (hbc.trans hc) hd hM' (by omega) h0 h4 h2)
        | false =>
          rw [h6] at h2
          exact blk_perm12 (blk_perm23 (blkOne_sound hbc (by omega) hd hM' (by omega) h0 h4 h2))

lemma blkRays_sound {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 6) : ∀ (T : List (List ℕ)) (M0 : ℕ),
    (a + b + c + M0) % 2 = 0 → blkRays a b c T M0 = true → ∀ M' S d, M0 ≤ M' → M' ≤ 32 + (a + b + c) →
    (a + b + c + M') % 2 = 0 → 3 ≤ S → 2 ≤ d → S ≤ 226 → d + M' = S + 32 →
    GapAtLeast (gridMatrix 2 2 S a b c d) 4.5579607
  | [], M0, _, h, M', S, d, h0, h1, _, _, _, _, _ => by
    have : 33 + (a + (b + c)) ≤ M0 := Nat.le_of_ble_eq_true h
    omega
  | l :: T, M0, hp, h, M', S, d, h0, h1, h2, h3, h4, h5, h6 => by
    unfold blkRays at h
    simp only [blkF_eq] at h
    obtain ⟨k1, k2⟩ := (Bool.and_eq_true _ _).mp h
    rcases Nat.eq_or_lt_of_le h0 with rfl | h7
    · refine blkChain_sound hab hbc hc (by omega) h2 l _ k1 S d ?_ h5 h6
      cases h8 : Nat.ble 33 M0 with
      | true => change M0 - 30 ≤ S; omega
      | false => exact h3
    · exact blkRays_sound hab hbc hc T (M0 + 2) (by omega) k2 M' S d (by omega) h1 h2 h3 h4 h5 h6

lemma blkTriple_sound {a b c : ℕ} {T : List (List ℕ)} (h : blkTriple a b c T = true) {S d : ℕ} (hS : 3 ≤ S)
    (hS' : S ≤ 226) (hd : 2 ≤ d) : GapAtLeast (gridMatrix 2 2 S a b c d) 4.5579607 := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hab, h1⟩ := (Bool.and_eq_true _ _).mp h1
  obtain ⟨hbc, hc⟩ := (Bool.and_eq_true _ _).mp h1
  have hab : a ≤ b := Nat.le_of_ble_eq_true hab
  have hbc : b ≤ c := Nat.le_of_ble_eq_true hbc
  have hc : c ≤ 6 := Nat.le_of_ble_eq_true hc
  by_cases hE : (a + b + c + d + S) % 2 = 0 ∧ d ≤ S + (a + b + c) ∧ S ≤ d + (a + b + c)
  · exact blkRays_sound hab hbc hc T _ (by omega : (a + b + c + (32 - (a + (b + c)))) % 2 = 0) h2 (S + 32 - d) S d
      (by omega) (by omega) (by omega) hS hd hS' (by omega)
  · refine gapAtLeast_of_eq_zero (fun p => ?_) _
    have := mem_gridSite.1 p.2
    omega

lemma blkRays_append {a b c : ℕ} (T' : List (List ℕ)) : ∀ (T : List (List ℕ)) (M0 : ℕ), blkPart a b c T M0 = true →
    blkRays a b c T' (M0 + 2 * T.length) = true → blkRays a b c (T ++ T') M0 = true
  | [], _, _, h => h
  | l :: T, M0, h, h' => by
    unfold blkPart at h
    simp only [blkF_eq] at h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    refine (Bool.and_eq_true _ _).mpr ⟨h1, ?_⟩
    change blkF (M0 + 2) (blkRays a b c (T ++ T')) = true
    rw [blkF_eq]
    refine blkRays_append T' T (M0 + 2) h2 ?_
    rw [List.length_cons] at h'
    rwa [show M0 + 2 + 2 * T.length = M0 + 2 * (T.length + 1) by ring]

lemma blk666 : blkTriple 6 6 6 (blkTab666a ++ blkTab666b) = true :=
  (Bool.and_eq_true _ _).mpr ⟨by decide +kernel, blkRays_append _ _ 14 blk666a blk666b⟩

/-- All legs at least `2` and the first three in order. -/
lemma blk_sorted {S a b c d : ℕ} (hS : 3 ≤ S) (hS' : S ≤ 226) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 6)
    (hd : 2 ≤ d) : GapAtLeast (gridMatrix 2 2 S a b c d) 4.5579607 := by
  have key : ∃ T, blkTriple a b c T = true := by
    have hb : b ≤ 6 := hbc.trans hc
    have ha' : a ≤ 6 := hab.trans hb
    have hb2 : 2 ≤ b := ha.trans hab
    have hc2 : 2 ≤ c := hb2.trans hbc
    interval_cases a <;> interval_cases b <;> first | omega | interval_cases c
    · exact ⟨_, blk222⟩
    · exact ⟨_, blk223⟩
    · exact ⟨_, blk224⟩
    · exact ⟨_, blk225⟩
    · exact ⟨_, blk226⟩
    · exact ⟨_, blk233⟩
    · exact ⟨_, blk234⟩
    · exact ⟨_, blk235⟩
    · exact ⟨_, blk236⟩
    · exact ⟨_, blk244⟩
    · exact ⟨_, blk245⟩
    · exact ⟨_, blk246⟩
    · exact ⟨_, blk255⟩
    · exact ⟨_, blk256⟩
    · exact ⟨_, blk266⟩
    · exact ⟨_, blk333⟩
    · exact ⟨_, blk334⟩
    · exact ⟨_, blk335⟩
    · exact ⟨_, blk336⟩
    · exact ⟨_, blk344⟩
    · exact ⟨_, blk345⟩
    · exact ⟨_, blk346⟩
    · exact ⟨_, blk355⟩
    · exact ⟨_, blk356⟩
    · exact ⟨_, blk366⟩
    · exact ⟨_, blk444⟩
    · exact ⟨_, blk445⟩
    · exact ⟨_, blk446⟩
    · exact ⟨_, blk455⟩
    · exact ⟨_, blk456⟩
    · exact ⟨_, blk466⟩
    · exact ⟨_, blk555⟩
    · exact ⟨_, blk556⟩
    · exact ⟨_, blk566⟩
    · exact ⟨_, blk666⟩
  obtain ⟨T, hT⟩ := key
  exact blkTriple_sound hT hS hS' hd

/-- All legs at least `2`. -/
lemma blk_unsorted {S a b c d : ℕ} (hS : 3 ≤ S) (hS' : S ≤ 226) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (ha6 : a ≤ 6)
    (hb6 : b ≤ 6) (hc6 : c ≤ 6) (hd : 2 ≤ d) : GapAtLeast (gridMatrix 2 2 S a b c d) 4.5579607 := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;> rcases le_total a c with h3 | h3
  · exact blk_sorted hS hS' ha h1 h2 hc6 hd
  · exact blk_sorted hS hS' ha h1 h2 hc6 hd
  · exact blk_perm23 (blk_sorted hS hS' ha h3 h2 hb6 hd)
  · exact blk_perm23 (blk_perm12 (blk_sorted hS hS' hc h3 h1 hb6 hd))
  · exact blk_perm12 (blk_sorted hS hS' hb h1 h3 hc6 hd)
  · exact blk_perm12 (blk_perm23 (blk_sorted hS hS' hb h2 h3 ha6 hd))
  · exact blk_perm12 (blk_perm23 (blk_perm12 (blk_sorted hS hS' hc h2 h1 ha6 hd)))
  · exact blk_perm12 (blk_perm23 (blk_perm12 (blk_sorted hS hS' hc h2 h1 ha6 hd)))

/-! ### The slice `S = 1` -/

lemma blk_const : (4.5579607 : ℝ) ≤ 2 * √(18 - 2 * √41) := by
  rw [← SharpHalfGap.sharpQ_two]; exact SharpHalfGap.sharpQ_two_bounds.1.le

lemma blk_one_sorted {w x y z : ℕ} (hw : 1 ≤ w) (h1 : w ≤ x) (h2 : x ≤ y) (h3 : y ≤ z) :
    GapAtLeast (gridMatrix 2 2 1 w x y z) 4.5579607 := by
  refine blk_perm34 (blk_perm23 ?_)
  by_cases hz : gridMatrix 2 2 1 w z x y = 0
  · exact gapAtLeast_of_eq_zero (fun p q => by rw [hz]; rfl) _
  have hpar : (1 + w + z + x + y) % 2 = 0 := by
    by_contra hp
    refine hz ?_
    ext p q
    exfalso
    have := mem_gridSite.1 p.2
    omega
  exact (gapAtLeast_iff_le_qmin hz gridMatrix_isHermitian).2
    (blk_const.trans (SharpHalfGap.sharp_gap_all hw h1 h2 h3 hpar hz).1)

lemma blk_one {a : Fin 4 → ℕ} (ha : ∀ i, 1 ≤ a i) :
    GapAtLeast (gridMatrix 2 2 1 (a 0) (a 1) (a 2) (a 3)) 4.5579607 := by
  have hm : Monotone (a ∘ Tuple.sort a) := Tuple.monotone_sort a
  exact (gap_perm 1 a (Tuple.sort a) _).1 (blk_one_sorted (ha _) (hm (by decide)) (hm (by decide)) (hm (by decide)))

/-! ### The finite calculation -/

/-- **The finite calculation for three bounded legs** (Theorem 7.3, Appendix G): `q ≥ 4.5579607` for all positive spins
with three outer legs at most `3` and common spin at most `113`. No computation is assumed. -/
theorem boundedLegsCheck : ∀ S a b c d : ℕ, 1 ≤ S → S ≤ 226 → 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d → a ≤ 6 → b ≤ 6 → c ≤ 6 →
    d ≤ S + 18 → VolumeGap.GapAtLeast (VolumeGap.gridMatrix 2 2 S a b c d) 4.5579607 := by
  intro S a b c d hS hS' ha hb hc hd ha6 hb6 hc6 _
  have hpos : ∀ i, 1 ≤ (![a, b, c, d] : Fin 4 → ℕ) i := by
    intro i; fin_cases i <;> assumption
  rcases Nat.eq_or_lt_of_le hS with rfl | hS2
  · exact blk_one (a := ![a, b, c, d]) hpos
  by_cases h1 : ∃ i, (![a, b, c, d] : Fin 4 → ℕ) i = 1
  · have h := ladder_gap hS2 hpos h1
    change GapAtLeast (gridMatrix 2 2 S a b c d) _ at h
    refine fun μ hμ h0 => le_trans ?_ (h μ hμ h0)
    split_ifs
    · have : (1.2 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    · norm_num
  have h2 : ∀ i, 2 ≤ (![a, b, c, d] : Fin 4 → ℕ) i := fun i => by
    have := hpos i
    have : (![a, b, c, d] : Fin 4 → ℕ) i ≠ 1 := fun h => h1 ⟨i, h⟩
    omega
  rcases Nat.eq_or_lt_of_le hS2 with rfl | hS3
  · exact fun μ hμ h0 => le_trans (by norm_num) (spin_one_gap a b c d μ hμ h0)
  exact blk_unsorted hS3 hS' (h2 0) (h2 1) (h2 2) ha6 hb6 hc6 (h2 3)

end VolumeGap

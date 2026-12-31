/-
"The Volume Gap at Five-Valent Vertices", Appendix G, three bounded legs: the integer checker is sound
(`blkCheck_sound`). One certificate gives the gap `4.5579607` for all `S` of its interval.
-/
import VolumeGap.BoundedLegsTable
import VolumeGap.BoundedLegsForm

namespace VolumeGap

open Matrix Finset

lemma blkAll_spec {f : ℕ → Bool} : ∀ {N : ℕ}, blkAll f N = true → ∀ k < N, f k = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h, k, hk => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp (show (f N && blkAll f N) = true from h)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h3 | rfl
    exacts [blkAll_spec h2 k h3, h1]

/-! ### The rows of the checker -/

/-- The diagonal entry of the variable `p`. -/
noncomputable def blkDiag (W q tX tD p : ℕ) (site : Bool) : ℝ :=
  if site = true then (blkGet tX p : ℝ) ^ 2 + (blkGet tX (p + 1) : ℝ) ^ 2 +
    ((blkGet tD p : ℝ) ^ 2 + (blkGet tD (p + W) : ℝ) ^ 2) - q else 1048576

/-- The row of the variable `p`, applied to `z`. -/
noncomputable def blkRowForm (W q tX tD : ℕ) (site : ℕ → Bool) (z : ℕ → ℝ) (p : ℕ) : ℝ :=
  z p * (blkDiag W q tX tD p (site p) * z p + 2 * ((blkGet tX (p + 1) : ℝ) * blkGet tX (p + 2) * z (p + 2) +
    ((blkGet tX p : ℝ) * blkGet tD (p + W - 1) + blkGet tD (p + W) * blkGet tX (p + W)) * z (p + W - 1) +
    ((blkGet tX (p + 1) : ℝ) * blkGet tD (p + W + 1) + blkGet tD (p + W) * blkGet tX (p + W + 1)) * z (p + W + 1) +
    (blkGet tD (p + W) : ℝ) * blkGet tD (p + 2 * W) * z (p + 2 * W)))

lemma blkRow_form {W q tX tD : ℕ} (hW : W = 3 ∨ W = 5 ∨ W = 7) (site : ℕ → Bool) (p : ℕ) (z : ℕ → ℝ)
    (rows : List (List ℤ)) (y : ℕ → ℝ) (hy : ∀ t, y t = z (p + 2 * t)) :
    blkQ (blkRow W q tX tD p (site p) :: rows) y = blkRowForm W q tX tD site z p + blkQ rows fun t => y (t + 1) := by
  have hd : ((Bool.rec (Int.ofNat 1048576) (Int.subNatNat (Nat.add (Nat.add (Nat.pow (blkGet tX p) 2)
      (Nat.pow (blkGet tX (Nat.succ p)) 2)) (Nat.add (Nat.pow (blkGet tD p) 2)
        (Nat.pow (blkGet tD (Nat.add p W)) 2))) q) (site p) : ℤ) : ℝ) = blkDiag W q tX tD p (site p) := by
    unfold blkDiag
    cases site p with
    | false => simp
    | true =>
      change ((Int.subNatNat (blkGet tX p ^ 2 + blkGet tX (p + 1) ^ 2 + (blkGet tD p ^ 2 + blkGet tD (p + W) ^ 2)) q :
        ℤ) : ℝ) = _
      rw [Int.subNatNat_eq_coe]; push_cast; simp
  unfold blkRow blkRowForm
  simp only [blkF_eq, blkFI_eq]
  have e1 : Nat.pred (Nat.add p W) = p + W - 1 := rfl
  have e2 : Nat.succ (Nat.add p W) = p + W + 1 := rfl
  have e3 : Nat.add p (Nat.mul 2 W) = p + 2 * W := rfl
  rcases hW with rfl | rfl | rfl
  · change blkQ ([_, _, _, _] :: rows) y = _
    simp only [blkQ, blkDot, hd, hy]
    simp only [e1, e2, e3, Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_natCast, Nat.succ_eq_add_one]
    rw [show p + 3 - 1 = p + 2 from rfl]
    push_cast
    ring_nf
  · change blkQ ([_, _, _, _, _, _] :: rows) y = _
    simp only [blkQ, blkDot, hd, hy]
    simp only [e1, e2, e3, Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_natCast, Nat.succ_eq_add_one]
    rw [show p + 5 - 1 = p + 4 from rfl]
    push_cast
    ring_nf
  · change blkQ ([_, _, _, _, _, _, _, _] :: rows) y = _
    simp only [blkQ, blkDot, hd, hy]
    simp only [e1, e2, e3, Nat.add_eq, Nat.mul_eq, Int.ofNat_eq_natCast, Nat.succ_eq_add_one]
    rw [show p + 7 - 1 = p + 6 from rfl]
    push_cast
    ring_nf

lemma blkRows_length (a c U V S0 W q tX tD τ : ℕ) : ∀ n r, (blkRows a c U V S0 W q tX tD τ n r).length = n
  | 0, _ => rfl
  | n + 1, r => by
    change (blkF (r + 1) (blkRows a c U V S0 W q tX tD τ n)).length + 1 = _
    rw [blkF_eq, blkRows_length]

lemma blkRows_form {a c U V S0 W q tX tD τ : ℕ} (hW : W = 3 ∨ W = 5 ∨ W = 7) (z : ℕ → ℝ) : ∀ (n r : ℕ),
    blkQ (blkRows a c U V S0 W q tX tD τ n r) (fun t => z (2 * (r + t) + τ)) =
      ∑ t ∈ range n, blkRowForm W q tX tD (fun p => blkSite a c U V S0 (p % W) (p / W)) z (2 * (r + t) + τ)
  | 0, _ => rfl
  | n + 1, r => by
    change blkQ (blkF (2 * r + τ) (fun p => blkRow W q tX tD p (blkSite a c U V S0 (p % W) (p / W))) ::
      blkF (r + 1) (blkRows a c U V S0 W q tX tD τ n)) _ = _
    rw [blkF_eq, blkF_eq, blkRow_form hW (fun p => blkSite a c U V S0 (p % W) (p / W)) (2 * r + τ) z _ _
      (fun t => by congr 1; ring), sum_range_succ', add_comm]
    have := blkRows_form (a := a) (c := c) (U := U) (V := V) (S0 := S0) (q := q) (tX := tX) (tD := tD) (τ := τ)
      hW z n (r + 1)
    have h1 : (fun t => z (2 * (r + (t + 1)) + τ)) = fun t => z (2 * (r + 1 + t) + τ) :=
      funext fun t => congrArg z (by ring)
    rw [h1, this]
    exact congrArg₂ (· + ·) (sum_congr rfl fun t _ => congrArg _ (by ring)) rfl

/-! ### The grid in the numbering of the checker -/

section Grid

variable {a b c d U V W S : ℕ}

/-- The point with the number `k`. -/
def blkP (a b c d W k : ℕ) : ℤ × ℤ := blkPt a b c d (k % W) (k / W)

lemma blk_sum_sites (h : BlkRay a b c d U V S) (hW : a + 1 ≤ W) {T : ℕ} (hT : W * (c + 1) ≤ T) {f : ℤ × ℤ → ℝ}
    (hf : ∀ p, p ∉ gridSite S a b c d → f p = 0) :
    ∑ p ∈ gridSite S a b c d, f p = ∑ k ∈ range T, f (blkP a b c d W k) := by
  have hW0 : 0 < W := by omega
  have key : ∀ p ∈ gridSite S a b c d, ∃ m n : ℕ, m ≤ a ∧ n ≤ c ∧ p = blkPt a b c d m n ∧
      ((p.1 - (b - a)) / 2).toNat = m ∧ ((p.2 - (d - c)) / 2).toNat = n := by
    rintro ⟨x, y⟩ hp
    rw [mem_gridSite] at hp
    have := h.ab
    dsimp only at hp ⊢
    refine ⟨((x - (b - a)) / 2).toNat, ((y - (d - c)) / 2).toNat, by omega, by omega, ?_, rfl, rfl⟩
    unfold blkPt
    rw [Prod.mk.injEq]; constructor <;> omega
  have hmod : ∀ m n, m ≤ a → (m + W * n) % W = m ∧ (m + W * n) / W = n := fun m n hm => by
    constructor
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.add_mul_div_left _ _ hW0, Nat.div_eq_of_lt (by omega), zero_add]
  refine sum_of_injOn (fun p => ((p.1 - (b - a)) / 2).toNat + W * ((p.2 - (d - c)) / 2).toNat) ?_ ?_ ?_ ?_
  · intro p hp q hq hpq
    obtain ⟨m, n, hm, hn, e, e1, e2⟩ := key p hp
    obtain ⟨m', n', hm', hn', e', e1', e2'⟩ := key q hq
    replace hpq : m + W * n = m' + W * n' := by rw [← e1, ← e2, ← e1', ← e2']; exact hpq
    have h1 := (hmod m n hm).1.symm.trans ((congrArg (· % W) hpq).trans (hmod m' n' hm').1)
    have h2 := (hmod m n hm).2.symm.trans ((congrArg (· / W) hpq).trans (hmod m' n' hm').2)
    rw [e, e', h1, h2]
  · intro p hp
    obtain ⟨m, n, hm, hn, e, e1, e2⟩ := key p hp
    dsimp only
    rw [e1, e2, coe_range, Set.mem_Iio]
    have : W * n ≤ W * c := Nat.mul_le_mul_left _ hn
    rw [Nat.mul_succ] at hT
    omega
  · intro k _ hk
    refine hf _ fun hmem => hk ⟨_, hmem, ?_⟩
    unfold blkP blkPt
    dsimp only
    rw [show ((b : ℤ) - a + 2 * (k % W : ℕ) - (b - a)) / 2 = (k % W : ℕ) by omega,
      show ((d : ℤ) - c + 2 * (k / W : ℕ) - (d - c)) / 2 = (k / W : ℕ) by omega, Int.toNat_natCast, Int.toNat_natCast]
    exact Nat.mod_add_div k W
  · intro p hp
    obtain ⟨m, n, hm, hn, e, e1, e2⟩ := key p hp
    rw [e1, e2]
    unfold blkP
    rw [(hmod m n hm).1, (hmod m n hm).2, ← e]

lemma blk_succ (hW : 0 < W) (k : ℕ) : (k % W + 1 < W ∧ (k + 1) % W = k % W + 1 ∧ (k + 1) / W = k / W) ∨
    (k % W + 1 = W ∧ (k + 1) % W = 0) := by
  have h1 := Nat.mod_add_div k W
  have h2 := Nat.mod_lt k hW
  rcases Nat.lt_or_ge (k % W + 1) W with h | h
  · refine Or.inl ⟨h, ?_, ?_⟩
    · conv_lhs => rw [← h1, add_right_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    · conv_lhs => rw [← h1, add_right_comm, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt h, zero_add]
  · have h3 : k % W + 1 = W := by omega
    refine Or.inr ⟨h3, ?_⟩
    conv_lhs => rw [← h1, add_right_comm, h3, Nat.add_mul_mod_self_left, Nat.mod_self]

/-- The rows of the grid are the rows `blkOp` of the scaled links. -/
lemma blkOp_grid (h : BlkRay a b c d U V S) (hW : a + 1 ≤ W) (hS : 0 < S) {v : ℤ × ℤ → ℝ}
    (hv : ∀ p, p ∉ gridSite S a b c d → v p = 0) (k : ℕ) :
    2 * S * blkOp W (fun k => blkLX a b c d U V S (k % W) (k / W)) (fun k => blkLD a b c d U V S (k % W) (k / W))
        (fun k => v (blkP a b c d W k)) k =
      1024 * if blkP a b c d W k ∈ gridSite S a b c d then gridOp 2 2 S a b c d v (blkP a b c d W k) else 0 := by
  have hW0 : 0 < W := by omega
  have hS' : (S : ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  have mem : ∀ {m n}, blkSite a c U V S m n = true ↔ blkPt a b c d m n ∈ gridSite S a b c d := blkSite_mem h
  have hout : ∀ {m n}, ¬ blkSite a c U V S m n = true → v (blkPt a b c d m n) = 0 := fun h' =>
    hv _ fun h'' => h' (mem.2 h'')
  have hma : ∀ {m n}, blkSite a c U V S m n = true → m ≤ a := fun h => (blkSite_iff.1 h).1
  obtain ⟨m, hm⟩ : ∃ m, m = k % W := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = k / W := ⟨_, rfl⟩
  have hmW : m < W := hm ▸ Nat.mod_lt k hW0
  -- the four neighbours
  have r1 : ∀ s : Bool, s = blkSite a c U V S m n → blkLX a b c d U V S ((k + 1) % W) ((k + 1) / W) *
      v (blkPt a b c d ((k + 1) % W) ((k + 1) / W)) =
      if s = true then 1024 * gridX S a b (blkPt a b c d (m + 1) n) / S * v (blkPt a b c d (m + 1) n) else 0 := by
    rintro s rfl
    rcases blk_succ hW0 k with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [h2, h3, ← hm, ← hn, blkLX, Nat.add_sub_cancel]
      by_cases k1 : blkSite a c U V S m n = true <;> by_cases k2 : blkSite a c U V S (m + 1) n = true <;>
        simp [k1, k2, hout]
    · rw [h2, blkLX, ite_eq_right (by simp), zero_mul]
      split_ifs with k1
      · rw [hout (m := m + 1) fun h' => by have := hma h'; omega, mul_zero]
      · rfl
  have r2 : ∀ s : Bool, s = blkSite a c U V S m n → blkLX a b c d U V S m n * v (blkP a b c d W (k - 1)) =
      if s = true then 1024 * gridX S a b (blkPt a b c d m n) / S * v ((blkPt a b c d m n).1 - 2, (blkPt a b c d m n).2)
        else 0 := by
    rintro s rfl
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [blkLX, ite_eq_right (by omega), zero_mul, hv ((blkPt a b c d m n).1 - 2, (blkPt a b c d m n).2), mul_zero]
      · simp
      · rw [mem_gridSite, h0]; unfold blkPt; dsimp only
        have := h.ab
        omega
    · have h0' : 1 ≤ m := h0
      have e : k - 1 = (m - 1) + W * n := by
        have := Nat.mod_add_div k W
        rw [← hm, ← hn] at this; omega
      have e1 : (k - 1) % W = m - 1 := by rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have e2 : (k - 1) / W = n := by
        rw [e, Nat.add_mul_div_left _ _ hW0, Nat.div_eq_of_lt (by omega), zero_add]
      have e3 : ((blkPt a b c d m n).1 - 2, (blkPt a b c d m n).2) = blkPt a b c d (m - 1) n := by
        unfold blkPt; rw [Prod.mk.injEq]; constructor <;> dsimp only <;> omega
      rw [blkP, e1, e2, e3, blkLX]
      by_cases k1 : blkSite a c U V S m n = true <;> by_cases k2 : blkSite a c U V S (m - 1) n = true <;>
        simp [k1, k2, hout, h0']
  have r3 : ∀ s : Bool, s = blkSite a c U V S m n → blkLD a b c d U V S ((k + W) % W) ((k + W) / W) *
      v (blkPt a b c d ((k + W) % W) ((k + W) / W)) =
      if s = true then 1024 * gridD S c d (blkPt a b c d m (n + 1)) / S * v (blkPt a b c d m (n + 1)) else 0 := by
    rintro s rfl
    rw [Nat.add_mod_right, Nat.add_div_right _ hW0, ← hm, ← hn, blkLD, Nat.add_sub_cancel]
    by_cases k1 : blkSite a c U V S m n = true <;> by_cases k2 : blkSite a c U V S m (n + 1) = true <;>
      simp [k1, k2, hout]
  have r4 : ∀ s : Bool, s = blkSite a c U V S m n → blkLD a b c d U V S m n * v (blkP a b c d W (k - W)) =
      if s = true then 1024 * gridD S c d (blkPt a b c d m n) / S * v ((blkPt a b c d m n).1, (blkPt a b c d m n).2 - 2)
        else 0 := by
    rintro s rfl
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [blkLD, ite_eq_right (by omega), zero_mul]
      split_ifs with k1
      · by_cases k3 : ((blkPt a b c d m n).1, (blkPt a b c d m n).2 - 2) ∈ gridSite S a b c d
        · exfalso
          rw [mem_gridSite, h0] at k3; unfold blkPt at k3; dsimp only at k3
          omega
        · rw [hv _ k3, mul_zero]
      · rfl
    · have h0' : 1 ≤ n := h0
      have e : k - W = m + W * (n - 1) := by
        have := Nat.mod_add_div k W
        rw [← hm, ← hn] at this
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rw [Nat.mul_succ] at this
        rw [Nat.add_sub_cancel]; omega
      have e1 : (k - W) % W = m := by rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmW]
      have e2 : (k - W) / W = n - 1 := by
        rw [e, Nat.add_mul_div_left _ _ hW0, Nat.div_eq_of_lt hmW, zero_add]
      have e3 : ((blkPt a b c d m n).1, (blkPt a b c d m n).2 - 2) = blkPt a b c d m (n - 1) := by
        unfold blkPt; rw [Prod.mk.injEq]; constructor <;> dsimp only <;> omega
      rw [blkP, e1, e2, e3, blkLD]
      by_cases k1 : blkSite a c U V S m n = true <;> by_cases k2 : blkSite a c U V S m (n - 1) = true <;>
        simp [k1, k2, hout, h0']
  have hP : blkP a b c d W k = blkPt a b c d m n := by rw [hm, hn]; rfl
  have t1 := r1 _ rfl
  have t2 := r2 _ rfl
  have t3 := r3 _ rfl
  have t4 := r4 _ rfl
  unfold blkOp
  dsimp only
  rw [show blkP a b c d W (k + 1) = blkPt a b c d ((k + 1) % W) ((k + 1) / W) from rfl,
    show blkP a b c d W (k + W) = blkPt a b c d ((k + W) % W) ((k + W) / W) from rfl, ← hm, ← hn, t1, t2, t3, t4, hP]
  have e5 : ((blkPt a b c d m n).1 + 2, (blkPt a b c d m n).2) = blkPt a b c d (m + 1) n := by
    unfold blkPt; rw [Prod.mk.injEq]; constructor <;> dsimp only <;> push_cast <;> ring
  have e6 : ((blkPt a b c d m n).1, (blkPt a b c d m n).2 + 2) = blkPt a b c d m (n + 1) := by
    unfold blkPt; rw [Prod.mk.injEq]; constructor <;> dsimp only <;> push_cast <;> ring
  by_cases hs : blkSite a c U V S m n = true
  · rw [ite_eq_left (mem.1 hs)]
    simp only [hs, ite_true]
    rw [gridOp_apply, e5, e6, abs_two]
    field_simp
    ring
  · rw [ite_eq_right fun h' => hs (mem.2 h')]
    simp only [hs]
    simp

end Grid

end VolumeGap

/-
"The Volume Gap at Five-Valent Vertices", Appendix G, three bounded legs: the sites and the links in the
coordinates `(m, n)` of the checker, and what the test `blkLink` of the table entries says (`blkLink_spec`).
-/
import VolumeGap.BoundedLegsLinks

namespace VolumeGap

/-- The point `(2b, 2c)` with the coordinates `(m, n)`. -/
def blkPt (a b c d m n : ℕ) : ℤ × ℤ := ((b : ℤ) - a + 2 * m, (d : ℤ) - c + 2 * n)

lemma blkSite_iff {a c U V S m n : ℕ} : blkSite a c U V S m n = true ↔
    m ≤ a ∧ n ≤ c ∧ 32 + n ≤ U + m ∧ 32 ≤ V + (m + n) ∧ U + m ≤ S + (32 + n) ∧ U ≤ S + (V + n) := by
  unfold blkSite
  simp only [Bool.and_eq_true, Nat.ble_eq]
  rfl

/-- The numbers `U`, `V` of the ray `S - d`. -/
structure BlkRay (a b c d U V S : ℕ) : Prop where
  ab : a ≤ b
  u : 2 * (U : ℤ) = 64 + b - a + S - d + c
  v : 2 * (V : ℤ) = 64 + b - a - S + d - c

variable {a b c d U V S S0 S1 W : ℕ}

lemma blkSite_mem (h : BlkRay a b c d U V S) {m n : ℕ} :
    blkSite a c U V S m n = true ↔ blkPt a b c d m n ∈ gridSite S a b c d := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [blkSite_iff, mem_gridSite]
  unfold blkPt
  constructor <;> intro h <;> dsimp only at * <;> omega

lemma blkSite_between {m n : ℕ} (h0 : S0 ≤ S) (h1 : S ≤ S1) (h : blkSite a c U V S0 m n = blkSite a c U V S1 m n) :
    blkSite a c U V S m n = blkSite a c U V S0 m n := by
  rw [Bool.eq_iff_iff] at h ⊢
  rw [blkSite_iff, blkSite_iff] at *
  omega

open Classical in
/-- The scaled `X`-link between the sites `(m - 1, n)` and `(m, n)`; zero if one of them is not a site. -/
noncomputable def blkLX (a b c d U V S m n : ℕ) : ℝ :=
  if 1 ≤ m ∧ blkSite a c U V S m n = true ∧ blkSite a c U V S (m - 1) n = true then
    1024 * gridX S a b (blkPt a b c d m n) / S else 0

open Classical in
/-- The scaled `D`-link between the sites `(m, n - 1)` and `(m, n)`. -/
noncomputable def blkLD (a b c d U V S m n : ℕ) : ℝ :=
  if 1 ≤ n ∧ blkSite a c U V S m n = true ∧ blkSite a c U V S m (n - 1) = true then
    1024 * gridD S c d (blkPt a b c d m n) / S else 0

lemma blkLX_near (h : BlkRay a b c d U V S) {m n t e : ℕ} (h0 : 1 ≤ S0) (hS0 : S0 ≤ S) (hS1 : S ≤ S1) (hm : 1 ≤ m)
    (hs : blkSite a c U V S m n = true) (hs' : blkSite a c U V S (m - 1) n = true)
    (hq : blkSite a c U V S0 m n = true)
    (ht : blkEnc t e (blkCX a b m (U + m - (32 + n)) (V + (m + n) - 32) *
        blkFX S1 S0 (U + m - (32 + n)) (V + (m + n) - 32)) (S0 * S1 * blkNX a b m)
      (blkCX a b m (U + m - (32 + n)) (V + (m + n) - 32) *
        blkFX S0 S1 (U + m - (32 + n)) (V + (m + n) - 32)) (S0 * S1 * blkNX a b m) = true) :
    |1024 * gridX S a b (blkPt a b c d m n) / S - t| ≤ e := by
  have hp := (blkSite_mem h).1 hs
  obtain ⟨hab, hU, hV⟩ := h
  rw [blkSite_iff] at hs hs' hq
  obtain ⟨q, hq'⟩ : ∃ q, a = m + q := ⟨a - m, by omega⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, b = a + δ := ⟨b - a, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, i = U + m - (32 + n) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = V + (m + n) - 32 := ⟨_, rfl⟩
  rw [← hi, ← hj] at ht
  have hSr : (1 : ℝ) ≤ S0 := by exact_mod_cast h0
  have hS0r : (S0 : ℝ) ≤ S := by exact_mod_cast hS0
  have hS1r : (S : ℝ) ≤ S1 := by exact_mod_cast hS1
  have hS : (0 : ℝ) < S := by linarith
  have key := blk_gridX_sq hp (m := m) (q := q) (δ := δ) (i := i) (j := j) hq' hδ
    (by simp only [blkPt]; omega) (by omega) (by simp only [blkPt]; omega) (by omega)
  have e1 : (blkCX a b m i j : ℝ) = 1048576 * ((q + 1) * (b + m + 1) * (m * (m + δ)) * (i * j)) := by
    have : blkCX a b m i j = 1048576 * ((a - m + 1) * (b + m + 1) * (m * (m + (b - a))) * (i * j)) := rfl
    rw [this, show a - m = q by omega, show b - a = δ by omega]; push_cast; ring
  have hN : blkNX a b m = (δ + 2 * m) ^ 2 - 1 := by
    have : blkNX a b m = (b - a + 2 * m) ^ 2 - 1 := rfl
    rw [this, show b - a = δ by omega]
  have hN1 : 4 ≤ (δ + 2 * m) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ δ + 2 * m) 2
  have e2 : (blkNX a b m : ℝ) = ((δ + 2 * m : ℕ) : ℝ) ^ 2 - 1 := by
    rw [hN, Nat.cast_sub (by omega)]; push_cast; ring
  have hNpos : 0 < blkNX a b m := by omega
  have f1 : ∀ S0 S1 : ℕ, i ≤ S1 → (blkFX S0 S1 i j : ℝ) = (S1 + 1 - i) * (S0 + 1 + j) := fun S0 S1 h => by
    have : blkFX S0 S1 i j = (S1 + 1 - i) * (S0 + j + 1) := rfl
    rw [this, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hiS : i ≤ S0 := by omega
  obtain ⟨b1, b2⟩ := blk_boundX (C := blkCX a b m i j) (S := S) (S0 := S0) (S1 := S1) (i := i) (j := j)
    (r := 1024 * gridX S a b (blkPt a b c d m n) / S) (ν := blkNX a b m) (Nat.cast_nonneg _) hSr hS0r hS1r
    (by exact_mod_cast (by omega : 1 ≤ i)) (by exact_mod_cast hiS) (Nat.cast_nonneg _) (by
      rw [e1, e2, div_pow, div_mul_cancel₀ _ (by positivity)]
      linear_combination 1048576 * key)
  have hS00 : 0 < S0 := h0
  have hS10 : 0 < S1 := by omega
  refine blk_enc ht (div_nonneg (mul_nonneg (by norm_num) (gridX_nonneg _ _ _ _)) hS.le) (by positivity)
    (by positivity) ?_ ?_
  · simp only [Nat.cast_mul]
    rw [f1 _ _ hiS]; exact b1
  · simp only [Nat.cast_mul]
    rw [f1 _ _ (by omega)]; exact b2

lemma blkLD_near (h : BlkRay a b c d U V S) {m n t e : ℕ} (h0 : 1 ≤ S0) (hS0 : S0 ≤ S) (hS1 : S ≤ S1) (hn : 1 ≤ n)
    (hs : blkSite a c U V S m n = true) (hs' : blkSite a c U V S m (n - 1) = true)
    (hq : blkSite a c U V S0 m n = true) (hq' : blkSite a c U V S0 m (n - 1) = true)
    (ht : blkEnc t e (blkCD c n (U + m - (32 + n)) (V + (m + n) - 32) *
        blkFD c S1 S0 n (U + m - (32 + n)) (V + (m + n) - 32))
      (S0 * S1 * blkND S1 S0 (U + m - (32 + n)) (V + (m + n) - 32))
      (blkCD c n (U + m - (32 + n)) (V + (m + n) - 32) * blkFD c S0 S1 n (U + m - (32 + n)) (V + (m + n) - 32))
      (S0 * S1 * blkND S0 S1 (U + m - (32 + n)) (V + (m + n) - 32)) = true) :
    |1024 * gridD S c d (blkPt a b c d m n) / S - t| ≤ e := by
  have hp := (blkSite_mem h).1 hs
  obtain ⟨hab, hU, hV⟩ := h
  rw [blkSite_iff] at hs hs' hq hq'
  obtain ⟨q, hc⟩ : ∃ q, c = n + q := ⟨c - n, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i, i = U + m - (32 + n) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = V + (m + n) - 32 := ⟨_, rfl⟩
  rw [← hi, ← hj] at ht
  have hSr : (1 : ℝ) ≤ S0 := by exact_mod_cast h0
  have hS0r : (S0 : ℝ) ≤ S := by exact_mod_cast hS0
  have hS1r : (S : ℝ) ≤ S1 := by exact_mod_cast hS1
  have hS : (0 : ℝ) < S := by linarith
  have hyz : (d : ℤ) - c + 2 * n = S + j - i := by omega
  have hyr : (d : ℝ) - c + 2 * n = S + j - i := by exact_mod_cast hyz
  have hy2 : (2 : ℝ) ≤ S0 + j - i := by
    have : (2 : ℤ) ≤ S0 + j - i := by omega
    exact_mod_cast this
  have hn0 : (n : ℝ) ≤ S0 + j - i := by
    have : (n : ℤ) ≤ S0 + j - i := by omega
    exact_mod_cast this
  have key := blk_gridD_sq hp (n := n) (q := q) (i := i) (j := j) (y := S + j - i) hc
    (by simp only [blkPt]; rw [hyz]; push_cast; ring) rfl hyr.symm (by simp only [blkPt]; omega) (by linarith)
  have e1 : (blkCD c n i j : ℝ) = 1048576 * ((q + 1) * n * ((i + 1) * j)) := by
    have : blkCD c n i j = 1048576 * ((c - n + 1) * n * ((i + 1) * j)) := rfl
    rw [this, show c - n = q by omega]; push_cast; ring
  have f1 : ∀ S0 S1 : ℕ, i ≤ S1 → i ≤ S0 → n + i ≤ S1 + j → (blkFD c S0 S1 n i j : ℝ) =
      (S1 - i) * (S0 + 1 + j) * (((S0 + j - i : ℝ) + 1 + q) * ((S1 + j - i : ℝ) - n)) := fun S0 S1 h h' h'' => by
    have : blkFD c S0 S1 n i j = (S1 - i) * (S0 + j + 1) * ((S0 + (j + (c - n) + 1) - i) * (S1 + j - (i + n))) :=
      rfl
    rw [this, show c - n = q by omega, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h,
      Nat.cast_sub (by omega : i ≤ S0 + (j + q + 1)), Nat.cast_sub (by omega : i + n ≤ S1 + j)]
    push_cast; ring
  have f2 : ∀ S0 S1 : ℕ, i ≤ S0 → i + 1 ≤ S1 + j → (blkND S0 S1 i j : ℝ) =
      ((S0 + j - i : ℝ) + 1) * ((S1 + j - i : ℝ) - 1) := fun S0 S1 h h' => by
    have : blkND S0 S1 i j = (S0 + j + 1 - i) * (S1 + j - (i + 1)) := rfl
    rw [this, Nat.cast_mul, Nat.cast_sub (by omega : i ≤ S0 + j + 1), Nat.cast_sub h']
    push_cast; ring
  have g2 : ∀ S0 S1 : ℕ, i ≤ S0 → i + 2 ≤ S1 + j → 0 < blkND S0 S1 i j := fun S0 S1 h h' => by
    have : blkND S0 S1 i j = (S0 + j + 1 - i) * (S1 + j - (i + 1)) := rfl
    rw [this]
    exact Nat.mul_pos (by omega) (by omega)
  have hiS : i ≤ S0 := by omega
  obtain ⟨b1, b2⟩ := blk_boundD (C := blkCD c n i j) (S := S) (S0 := S0) (S1 := S1) (i := i) (j := j)
    (r := 1024 * gridD S c d (blkPt a b c d m n) / S) (n := n) (P := q) (Nat.cast_nonneg _) hSr hS0r hS1r
    (Nat.cast_nonneg _) (by exact_mod_cast hiS) (Nat.cast_nonneg _) (by exact_mod_cast hn) (Nat.cast_nonneg _)
    rfl rfl rfl hn0 hy2 (by
      rw [e1, div_pow, div_mul_cancel₀ _ (by positivity)]
      linear_combination 1048576 * key)
  have hS00 : 0 < S0 := h0
  have hS10 : 0 < S1 := by omega
  have p1 := g2 S1 S0 (by omega) (by omega)
  have p2 := g2 S0 S1 (by omega) (by omega)
  refine blk_enc ht (div_nonneg (mul_nonneg (by norm_num) ?_) hS.le) (by positivity) (by positivity) ?_ ?_
  · rw [gridD_eq_gridX_swap]; exact gridX_nonneg _ _ _ _
  · simp only [Nat.cast_mul]
    rw [f1 _ _ hiS (by omega) (by omega), f2 _ _ (by omega) (by omega)]; exact b1
  · simp only [Nat.cast_mul]
    rw [f1 _ _ (by omega) hiS (by omega), f2 _ _ (by omega) (by omega)]; exact b2

/-- What the test of the two table entries at `(m, n)` says. -/
lemma blkLink_spec (h : BlkRay a b c d U V S) {m n t t' e : ℕ} (h0 : 1 ≤ S0) (hS0 : S0 ≤ S) (hS1 : S ≤ S1)
    (hs : ∀ m' n', m' ≤ m → blkSite a c U V S m' n' = blkSite a c U V S0 m' n')
    (hl : blkLink a b c U V S0 S1 e m n t t' = true) :
    (m = 0 → t = 0) ∧ (n = 0 → t' = 0) ∧ |blkLX a b c d U V S m n - t| ≤ e ∧
      |blkLD a b c d U V S m n - t'| ≤ e := by
  have z0 : ∀ {t : ℕ}, Nat.beq t 0 = true → t = 0 := fun h => Nat.eq_of_beq_eq_true h
  unfold blkLink at hl
  simp only [blkF_eq] at hl
  have hmn := hs m n le_rfl
  cases hq : blkSite a c U V S0 m n with
  | false =>
    rw [hq] at hl hmn
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hl
    refine ⟨fun _ => z0 h1, fun _ => z0 h2, ?_, ?_⟩
    · rw [blkLX, ite_eq_right (by rw [hmn]; simp), z0 h1]; simp
    · rw [blkLD, ite_eq_right (by rw [hmn]; simp), z0 h2]; simp
  | true =>
    rw [hq] at hl hmn
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact z0 h1
    · rintro rfl; exact z0 h2
    · cases m with
      | zero => rw [blkLX, ite_eq_right (by simp), z0 h1]; simp
      | succ m =>
        have hm' := hs m n (Nat.le_succ m)
        cases hq2 : blkSite a c U V S0 m n with
        | false =>
          simp only [hq2] at h1 hm'
          rw [blkLX, ite_eq_right (by rw [Nat.add_sub_cancel, hm']; simp), z0 h1]; simp
        | true =>
          simp only [hq2] at h1 hm'
          rw [blkLX, ite_eq_left ⟨by omega, hmn, by rw [Nat.add_sub_cancel, hm']⟩]
          exact blkLX_near h h0 hS0 hS1 (by omega) hmn hm' hq h1
    · cases n with
      | zero => rw [blkLD, ite_eq_right (by simp), z0 h2]; simp
      | succ n =>
        have hn' := hs m n le_rfl
        cases hq2 : blkSite a c U V S0 m n with
        | false =>
          simp only [hq2] at h2 hn'
          rw [blkLD, ite_eq_right (by rw [Nat.add_sub_cancel, hn']; simp), z0 h2]; simp
        | true =>
          simp only [hq2] at h2 hn'
          rw [blkLD, ite_eq_left ⟨by omega, hmn, by rw [Nat.add_sub_cancel, hn']⟩]
          exact blkLD_near h h0 hS0 hS1 (by omega) hmn hn' hq hq2 h2

end VolumeGap

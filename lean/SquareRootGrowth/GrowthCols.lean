/-
"Square-root growth on the half-step family", Section 7: the energy and the force as sums over columns. The column
`fc K I w n` starts in the row `I`; `n` is the distance from the free wall.
-/
import SquareRootGrowth.GrowthColumn

namespace SquareRootGrowth

open Finset UniformGap

/-- The column at distance `n` from the free wall, from the row `I` on. -/
def fc (K I : ℕ) (w : ℕ → ℕ → ℝ) (n s : ℕ) : ℝ := w (I + s) (K - n)

section
variable {Γ C q F : ℝ} {K a I i₁ L p : ℕ} {w : ℕ → ℕ → ℝ}

/-- Columns counted from the free wall. -/
lemma col_sum {g : ℕ → ℕ → ℝ} (hg : ∀ i, ∀ l < K, 0 ≤ g i l) (hL : L ≤ K) (hI : K ≤ I) (hp : I + p ≤ i₁) :
    ∑ n ∈ range L, ∑ s ∈ range p, g (I + s) (K - 1 - n) ≤ ∑ i ∈ Ico K i₁, ∑ l ∈ range K, g i l := by
  calc _ ≤ ∑ n ∈ range K, ∑ s ∈ range p, g (I + s) (K - 1 - n) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hL) fun n hn _ => sum_nonneg fun s _ =>
          hg _ _ (by rw [mem_range] at hn; omega)
    _ = ∑ s ∈ range p, ∑ l ∈ range K, g (I + s) l := by
        rw [sum_comm]; exact sum_congr rfl fun s _ => sum_range_reflect (fun l => g (I + s) l) K
    _ = ∑ i ∈ Ico I (I + p), ∑ l ∈ range K, g i l := by
        rw [sum_Ico_eq_sum_range]; simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hI hp) fun i _ _ =>
        sum_nonneg fun l hl => hg i l (mem_range.1 hl)

lemma col_mass (h : Shell C q F K i₁ w) (hL : L ≤ K) (hI : K ≤ I) (hp : I + p ≤ i₁) :
    ∑ n ∈ range L, ∑ s ∈ range p, fc K I w n s ^ 2 ≤ C * q ^ 2 * K ^ 2 * F := by
  refine le_trans (le_of_eq ?_) ((col_sum (g := fun i l => w i (l + 1) ^ 2) (fun i l _ => sq_nonneg _) hL hI hp).trans h.mass)
  refine sum_congr rfl fun n hn => sum_congr rfl fun s _ => ?_
  rw [mem_range] at hn
  simp only [fc]; rw [show K - 1 - n + 1 = K - n by omega]

lemma col_incr (h : Shell C q F K i₁ w) (hL : L ≤ K) (hI : K ≤ I) (hp : I + p ≤ i₁) :
    ∑ n ∈ range L, ∑ s ∈ range p, (fc K I w n (s + 1) - fc K I w n s) ^ 2 ≤ C * q ^ 2 * F := by
  refine le_trans (le_of_eq ?_) ((col_sum (g := fun i l => (w (i + 1) (l + 1) - w i (l + 1)) ^ 2)
    (fun i l _ => sq_nonneg _) hL hI hp).trans h.incr)
  refine sum_congr rfl fun n hn => sum_congr rfl fun s _ => ?_
  rw [mem_range] at hn
  simp only [fc]; rw [show K - 1 - n + 1 = K - n by omega, show I + (s + 1) = I + s + 1 by ring]

lemma mn_one (hK : 1 ≤ K) {i l : ℕ} (hi : K ≤ i) (h : K ≤ 2 * l + 1) : mn K i l = 1 := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hir : (K : ℝ) ≤ i := by exact_mod_cast hi
  have hl : (K : ℝ) ≤ 2 * l + 1 := by exact_mod_cast h
  unfold mn
  refine min_eq_left ?_
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 (by linarith)
  rw [le_div_iff₀ (by positivity), one_mul, mul_comm]
  exact mul_le_mul (Real.sqrt_le_sqrt hl) (by unfold VV; linarith) (by linarith) (Real.sqrt_nonneg _)

lemma col_edge (h : Shell C q F K i₁ w) (hK : 1 ≤ K) (hL : 2 * L ≤ K) (hI : K ≤ I) (hp : I + p ≤ i₁) {v : ℝ}
    (hv : ∀ s < p, VV K (I + s) ≤ v) :
    ∑ n ∈ range L, ∑ s ∈ range p, ((n : ℝ) + 1) * (fc K I w n s - fc K I w (n + 1) s) ^ 2 ≤
      v ^ 2 / K * (C * q ^ 2 * F) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := (col_sum (g := fun i l => K * (K - l) / VV K i ^ 2 * mn K i l * (w i (l + 1) - w i l) ^ 2)
    (fun i l hl => by
      have : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
      have h2 : 0 ≤ mn K i l := le_min zero_le_one (by have := VV_pos K i; positivity)
      exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hKr.le (by linarith)) (sq_nonneg _)) h2) (sq_nonneg _))
    (show L ≤ K by omega) hI hp).trans h.edge
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [mem_range] at hn hs
  have hVp := VV_pos K (I + s)
  have hc : ((K - 1 - n : ℕ) : ℝ) = K - 1 - n := by
    rw [Nat.sub_sub]; push_cast [show 1 + n ≤ K by omega]; ring
  simp only [fc]
  rw [mn_one hK (by omega) (by omega), hc, show K - 1 - n + 1 = K - n by omega, show K - (n + 1) = K - 1 - n by omega]
  set d := w (I + s) (K - n) - w (I + s) (K - 1 - n)
  have h3 : VV K (I + s) ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hVp.le (hv s hs) 2
  have e : v ^ 2 / K * (K * (K - (K - 1 - (n : ℝ))) / VV K (I + s) ^ 2 * 1 * d ^ 2) =
      (v ^ 2 / VV K (I + s) ^ 2) * (((n : ℝ) + 1) * d ^ 2) := by field_simp; ring
  rw [e]
  exact le_mul_of_one_le_left (by positivity) ((one_le_div (by positivity)).2 h3)

/-- The force, over columns. -/
lemma col_force (hK : 1 ≤ K) (hL : 2 * L ≤ K) (hI : K ≤ I) (hV : ∀ s < p, 2 * VV K (I + s) ≤ a) :
    ∑ n ∈ range L, √((n : ℝ) + 1) * ∑ s ∈ range p, cellZ K a w (I + s) (K - 1 - n) ^ 2 ≤
      forceN K a w / (I * √K) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hIr : (0 : ℝ) < I := by exact_mod_cast (show 0 < I by omega)
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hKr
  rw [le_div_iff₀ (by positivity), sum_mul]
  have hinj : Set.InjOn (fun x : ℕ × ℕ => (I + x.2, K - 1 - x.1)) (range L ×ˢ range p : Finset (ℕ × ℕ)) := by
    rintro ⟨n, s⟩ h1 ⟨n', s'⟩ h2 h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, Prod.mk.injEq] at h1 h2 h ⊢
    omega
  calc _ ≤ ∑ n ∈ range L, ∑ s ∈ range p, Dc K (I + s) (K - 1 - n) * cellZ K a w (I + s) (K - 1 - n) ^ 2 := by
        refine sum_le_sum fun n hn => ?_
        rw [mul_sum, sum_mul]
        refine sum_le_sum fun s hs => ?_
        rw [mem_range] at hn
        have h1 : I * √K * √((n : ℝ) + 1) ≤ Dc K (I + s) (K - 1 - n) := by
          refine le_trans ?_ (Dc_bounds (by omega)).1
          rw [le_div_iff₀ two_pos]
          unfold rc
          refine Real.le_sqrt_of_sq_le ?_
          have hc : ((K - 1 - n : ℕ) : ℝ) = K - 1 - n := by
            rw [Nat.sub_sub]; push_cast [show 1 + n ≤ K by omega]; ring
          rw [hc, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hKr.le, Real.sq_sqrt (by positivity)]
          push_cast
          have hnK : 2 * ((n : ℝ) + 1) ≤ K := by exact_mod_cast (show 2 * (n + 1) ≤ K by omega)
          have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          have t1 : (I : ℝ) ^ 2 * 4 ≤ (2 * (I + s) + 1) * (2 * (I + s) + 2 * K + 1) := by nlinarith
          have t2 : (K : ℝ) ≤ 2 * (K - 1 - n) + 1 := by linarith
          calc (I : ℝ) ^ 2 * (K : ℝ) * ((n : ℝ) + 1) * 2 ^ 2 = (I : ℝ) ^ 2 * 4 * ((n : ℝ) + 1) * (K : ℝ) := by ring
            _ ≤ (2 * ((I : ℝ) + s) + 1) * (2 * ((I : ℝ) + s) + 2 * K + 1) * (2 * K - 2 * ((K : ℝ) - 1 - n)) *
                (2 * ((K : ℝ) - 1 - n) + 1) := by
                refine mul_le_mul (mul_le_mul t1 (by linarith) (by positivity) (by positivity)) t2 hKr.le ?_
                exact mul_nonneg (by positivity) (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        calc _ = I * √K * √((n : ℝ) + 1) * cellZ K a w (I + s) (K - 1 - n) ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = ∑ x ∈ range L ×ˢ range p, Dc K (I + x.2) (K - 1 - x.1) * cellZ K a w (I + x.2) (K - 1 - x.1) ^ 2 := by
        rw [sum_product]
    _ = ∑ y ∈ (range L ×ˢ range p).image (fun x : ℕ × ℕ => (I + x.2, K - 1 - x.1)),
          Dc K y.1 y.2 * cellZ K a w y.1 y.2 ^ 2 := by rw [sum_image hinj]
    _ ≤ _ := by
        unfold forceN
        refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => mul_nonneg (Dc_pos _ _ _).le (sq_nonneg _)
        intro y hy
        rw [mem_image] at hy
        obtain ⟨⟨n, s⟩, hx, rfl⟩ := hy
        rw [mem_product, mem_range, mem_range] at hx
        have h1 := hV s hx.2
        have h2 : (K : ℝ) + (I + s) + 1 ≤ a := by
          unfold VV at h1; push_cast at h1
          have : (1 : ℝ) ≤ K := by exact_mod_cast hK
          have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
          linarith
        have h3 : K + (I + s) + 1 ≤ a := by exact_mod_cast h2
        simp only [cells, mem_filter, mem_product, mem_range]
        omega

end

end SquareRootGrowth

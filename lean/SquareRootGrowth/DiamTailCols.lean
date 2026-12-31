/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the energy and the force as sums over
columns, and the residual of the transport equation, for general links.
-/
import SquareRootGrowth.DiamTailShell
import SquareRootGrowth.GrowthDyadic

namespace SquareRootGrowth.Diam

open Finset UniformGap

section
variable {Γ C q F : ℝ} {K a I i₁ L p R : ℕ} {w : ℕ → ℕ → ℝ}
variable {J : ℕ} {nd : Finset (ℕ × ℕ)} {x : ℕ → ℝ} {y : ℤ → ℝ}

/-- Columns counted from the free wall. -/
lemma colJ_sum {g : ℕ → ℕ → ℝ} (hg : ∀ i, ∀ l < K, 0 ≤ g i l) (hL : L ≤ K) (hI : J ≤ I) (hp : I + p ≤ i₁) :
    ∑ n ∈ range L, ∑ s ∈ range p, g (I + s) (K - 1 - n) ≤ ∑ i ∈ Ico J i₁, ∑ l ∈ range K, g i l := by
  calc _ ≤ ∑ n ∈ range K, ∑ s ∈ range p, g (I + s) (K - 1 - n) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hL) fun n hn _ => sum_nonneg fun s _ =>
          hg _ _ (by rw [mem_range] at hn; omega)
    _ = ∑ s ∈ range p, ∑ l ∈ range K, g (I + s) l := by
        rw [sum_comm]; exact sum_congr rfl fun s _ => sum_range_reflect (fun l => g (I + s) l) K
    _ = ∑ i ∈ Ico I (I + p), ∑ l ∈ range K, g i l := by
        rw [sum_Ico_eq_sum_range]; simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico hI hp) fun i _ _ =>
        sum_nonneg fun l hl => hg i l (mem_range.1 hl)

lemma col_mass (h : ShellG C q F K J i₁ w) (hL : L ≤ K) (hI : J ≤ I) (hp : I + p ≤ i₁) :
    ∑ n ∈ range L, ∑ s ∈ range p, fc K I w n s ^ 2 ≤ C * q ^ 2 * K ^ 2 * F := by
  refine le_trans (le_of_eq ?_) ((colJ_sum (g := fun i l => w i (l + 1) ^ 2) (fun i l _ => sq_nonneg _) hL hI hp).trans h.mass)
  refine sum_congr rfl fun n hn => sum_congr rfl fun s _ => ?_
  rw [mem_range] at hn
  simp only [fc]; rw [show K - 1 - n + 1 = K - n by omega]

lemma col_incr (h : ShellG C q F K J i₁ w) (hL : L ≤ K) (hI : J ≤ I) (hp : I + p ≤ i₁) :
    ∑ n ∈ range L, ∑ s ∈ range p, (fc K I w n (s + 1) - fc K I w n s) ^ 2 ≤ C * q ^ 2 * F := by
  refine le_trans (le_of_eq ?_) ((colJ_sum (g := fun i l => (w (i + 1) (l + 1) - w i (l + 1)) ^ 2)
    (fun i l _ => sq_nonneg _) hL hI hp).trans h.incr)
  refine sum_congr rfl fun n hn => sum_congr rfl fun s _ => ?_
  rw [mem_range] at hn
  simp only [fc]; rw [show K - 1 - n + 1 = K - n by omega, show I + (s + 1) = I + s + 1 by ring]

lemma col_edge (h : ShellG C q F K J i₁ w) (hK : 1 ≤ K) (hKJ : K ≤ J) (hL : 2 * L ≤ K) (hI : J ≤ I) (hp : I + p ≤ i₁) {v : ℝ}
    (hv : ∀ s < p, VV K (I + s) ≤ v) :
    ∑ n ∈ range L, ∑ s ∈ range p, ((n : ℝ) + 1) * (fc K I w n s - fc K I w (n + 1) s) ^ 2 ≤
      v ^ 2 / K * (C * q ^ 2 * F) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := (colJ_sum (g := fun i l => K * (K - l) / VV K i ^ 2 * mn K i l * (w i (l + 1) - w i l) ^ 2)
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
lemma col_force (hK : 1 ≤ K) (hKJ : K ≤ J) (hL : 2 * L ≤ K) (hI : J ≤ I) (hV : ∀ s < p, 2 * VV K (I + s) ≤ a) :
    ∑ n ∈ range L, √((n : ℝ) + 1) * ∑ s ∈ range p, zc x y w (I + s) (K - 1 - n) ^ 2 ≤
      forceG x y K a J w / (I * √K) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hIr : (0 : ℝ) < I := by exact_mod_cast (show 0 < I by omega)
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hKr
  rw [le_div_iff₀ (by positivity), sum_mul]
  have hinj : Set.InjOn (fun z : ℕ × ℕ => (I + z.2, K - 1 - z.1)) (range L ×ˢ range p : Finset (ℕ × ℕ)) := by
    rintro ⟨n, s⟩ h1 ⟨n', s'⟩ h2 h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range, Prod.mk.injEq] at h1 h2 h ⊢
    omega
  calc _ ≤ ∑ n ∈ range L, ∑ s ∈ range p, Dc K (I + s) (K - 1 - n) * zc x y w (I + s) (K - 1 - n) ^ 2 := by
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
        calc _ = I * √K * √((n : ℝ) + 1) * zc x y w (I + s) (K - 1 - n) ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = ∑ z ∈ range L ×ˢ range p, Dc K (I + z.2) (K - 1 - z.1) * zc x y w (I + z.2) (K - 1 - z.1) ^ 2 := by
        rw [sum_product]
    _ = ∑ z ∈ (range L ×ˢ range p).image (fun z : ℕ × ℕ => (I + z.2, K - 1 - z.1)),
          Dc K z.1 z.2 * zc x y w z.1 z.2 ^ 2 := by rw [sum_image hinj]
    _ ≤ _ := by
        have hsub : (range L ×ˢ range p).image (fun z : ℕ × ℕ => (I + z.2, K - 1 - z.1)) ⊆ range a ×ˢ range K := by
          intro y hy
          rw [mem_image] at hy
          obtain ⟨⟨n, s⟩, hx, rfl⟩ := hy
          rw [mem_product, mem_range, mem_range] at hx
          have h1 := hV s hx.2
          have h2 : (I : ℝ) + s < a := by
            unfold VV at h1; push_cast at h1
            have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
            linarith
          have h3 : I + s < a := by exact_mod_cast h2
          rw [mem_product, mem_range, mem_range]
          exact ⟨h3, by omega⟩
        refine le_trans (le_of_eq (sum_congr rfl fun z hz => ?_)) ((sum_le_sum_of_subset_of_nonneg hsub
          fun z _ _ => forG_nonneg (x := x) (y := y) (K := K) (J := J) (w := w) z.1 z.2).trans (le_of_eq (sum_product _ _ _)))
        have h4 := mem_product.1 (hsub hz)
        rw [mem_image] at hz
        obtain ⟨⟨n, s⟩, hx, rfl⟩ := hz
        exact (forG_eq (by simp only; omega) (mem_range.1 h4.2)).symm

/-- **The force equation of a cell**, as a relation between two columns. -/
lemma cell_relG (hk : Lks Γ K a J nd x y) (w : ℕ → ℕ → ℝ) {i l n : ℕ} (hi : J ≤ i) (hl : l + n + 1 = K)
    (hV : 2 * VV K i ≤ a) (hsm : VV K i ^ 2 + 2 * Γ * a ≤ a ^ 2 / 2) :
    ((w (i + 1) (l + 1) - w i (l + 1)) - (w (i + 1) l - w i l) -
      K * VV K i / (2 * a ^ 2) * ((w i (l + 1) + w (i + 1) (l + 1)) / 2 + (w i l + w (i + 1) l) / 2)) ^ 2 ≤
    5 * (4 / a ^ 2 * zc x y w i l ^ 2 +
      d1 Γ K a i ^ 2 * ((w (i + 1) (l + 1) - w i (l + 1)) ^ 2 + (w (i + 1) l - w i l) ^ 2) +
      d2 Γ K a i n ^ 2 * (((w i (l + 1) + w (i + 1) (l + 1)) / 2) ^ 2 + ((w i l + w (i + 1) l) / 2) ^ 2)) := by
  have hVp := VV_pos K i
  have ha : (0 : ℝ) < a := by linarith
  obtain ⟨a1, a2, a3, a4⟩ := hk.dx i l hi (by omega) hV
  obtain ⟨b1, b2⟩ := hk.dxy i l hi (by omega) hV
  have hn : (K : ℝ) - 1 - l = n := by rw [← hl]; push_cast; ring
  rw [hn] at b1 b2
  have hKV : 0 ≤ (K : ℝ) * VV K i := by positivity
  exact cell_alg ha.ne' (pair_dev (hk.x0 _) (hk.y0 _) ha a2 a3 b1 hKV hsm) (pair_dev (hk.x0 _) (hk.y0 _) ha a1 a4 b2 hKV hsm)

/-- The residual of one cell. -/
lemma rhG_sq (h : Reg Γ K a R q) (hk : Lks Γ K a J nd x y) (hJR : J ≤ K * R) (w : ℕ → ℕ → ℝ) {s n : ℕ} (hs : s ≤ 4 * Sz K R q) (hn : ((n : ℝ) + 1) * R ^ 2 ≤ 8 * K * q ^ 36)
    (hnK : n + 1 ≤ K) : SquareRootGrowth.et K R s * rh K a R w n s ^ 2 ≤ K * R * (
      3 / a ^ 2 * zc x y w (K * R + s) (K - 1 - n) ^ 2 + q ^ 122 * R ^ 4 / K ^ 4 *
        ((fc K (K * R) w n (s + 1) - fc K (K * R) w n s) ^ 2 +
          (fc K (K * R) w (n + 1) (s + 1) - fc K (K * R) w (n + 1) s) ^ 2) +
      q ^ 4 / K ^ 4 * (Me (fc K (K * R) w n) s ^ 2 + Me (fc K (K * R) w (n + 1)) s ^ 2)) := by
  have hK := h.K0; have hq := h.q0; have ha := h.a0; have hJ := h.J1
  have he := et_pos h s
  have h1 := cell_relG hk w (i := K * R + s) (l := K - 1 - n) (n := n)
    (by omega) (by omega) (h.V_a hs) (h.d1_half hs)
  have hd1 : d1 Γ K a (K * R + s) ^ 2 ≤ q ^ 122 * R ^ 4 / K ^ 4 := by
    have h0 : 0 ≤ d1 Γ K a (K * R + s) := by unfold d1; have := h.Γ1; positivity
    calc _ ≤ (q ^ 61 * R ^ 2 / K ^ 2) ^ 2 := pow_le_pow_left₀ h0 (h.d1_le hs) 2
      _ = _ := by rw [div_pow]; ring
  have hd2 : d2 Γ K a (K * R + s) n ^ 2 ≤ q ^ 4 / K ^ 4 := by
    have h0 : 0 ≤ d2 Γ K a (K * R + s) n := by
      unfold d2 d1; have := h.Γ1; have := VV_pos K (K * R + s); positivity
    calc _ ≤ (q ^ 2 / K ^ 2) ^ 2 := pow_le_pow_left₀ h0 (h.d2_le hs hn) 2
      _ = _ := by rw [div_pow]; ring
  have e0 : SquareRootGrowth.et K R s * rh K a R w n s ^ 2 = 1 / SquareRootGrowth.et K R s * (SquareRootGrowth.et K R s * rh K a R w n s) ^ 2 := by field_simp
  have e1 : SquareRootGrowth.et K R s * rh K a R w n s = (w (K * R + s + 1) (K - 1 - n + 1) - w (K * R + s) (K - 1 - n + 1)) -
      (w (K * R + s + 1) (K - 1 - n) - w (K * R + s) (K - 1 - n)) - K * VV K (K * R + s) / (2 * a ^ 2) *
      ((w (K * R + s) (K - 1 - n + 1) + w (K * R + s + 1) (K - 1 - n + 1)) / 2 +
        (w (K * R + s) (K - 1 - n) + w (K * R + s + 1) (K - 1 - n)) / 2) := by
    have e2 : SquareRootGrowth.et K R s * muu K a R = K * VV K (K * R + s) / (2 * a ^ 2) := by
      have : (R : ℝ) ≠ 0 := by have := h.R1; positivity
      unfold SquareRootGrowth.et muu; field_simp; ring
    rw [← e2]; unfold rh Me fc
    rw [show K - 1 - n + 1 = K - n by omega, show K - (n + 1) = K - 1 - n by omega,
      show K * R + (s + 1) = K * R + s + 1 by ring]
    field_simp
  rw [e0, e1]
  unfold Me fc
  rw [show K - (n + 1) = K - 1 - n by omega, show K * R + (s + 1) = K * R + s + 1 by ring]
  rw [show K - 1 - n + 1 = K - n by omega] at h1 ⊢
  set Z := zc x y w (K * R + s) (K - 1 - n) ^ 2
  set A := (w (K * R + s + 1) (K - n) - w (K * R + s) (K - n)) ^ 2 +
    (w (K * R + s + 1) (K - 1 - n) - w (K * R + s) (K - 1 - n)) ^ 2 with hA
  set B := ((w (K * R + s) (K - n) + w (K * R + s + 1) (K - n)) / 2) ^ 2 +
    ((w (K * R + s) (K - 1 - n) + w (K * R + s + 1) (K - 1 - n)) / 2) ^ 2 with hB
  have hZ : 0 ≤ Z := sq_nonneg _
  have hA0 : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB0 : 0 ≤ B := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have g1 := mul_le_mul_of_nonneg_right hd1 hA0
  have g2 := mul_le_mul_of_nonneg_right hd2 hB0
  have g3 : 0 ≤ 4 / (a : ℝ) ^ 2 * Z := by positivity
  have g4 : 0 ≤ q ^ 122 * R ^ 4 / K ^ 4 * A := by positivity
  have g5 : 0 ≤ q ^ 4 / (K : ℝ) ^ 4 * B := by positivity
  have e3 : 3 / (a : ℝ) ^ 2 * Z = 3 / 4 * (4 / a ^ 2 * Z) := by ring
  rw [e3]
  refine (mul_le_mul (h.et_inv s) h1 (sq_nonneg _) (by positivity)).trans ?_
  have : 5 * (4 / (a : ℝ) ^ 2 * Z + d1 Γ K a (K * R + s) ^ 2 * A + d2 Γ K a (K * R + s) n ^ 2 * B) ≤
      8 * (3 / 4 * (4 / a ^ 2 * Z) + q ^ 122 * R ^ 4 / K ^ 4 * A + q ^ 4 / K ^ 4 * B) := by linarith
  calc _ ≤ (K * R : ℝ) / 8 * (8 * (3 / 4 * (4 / a ^ 2 * Z) + q ^ 122 * R ^ 4 / K ^ 4 * A + q ^ 4 / K ^ 4 * B)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end

end SquareRootGrowth.Diam

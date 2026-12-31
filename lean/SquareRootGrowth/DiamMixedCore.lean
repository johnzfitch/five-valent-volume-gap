/-
"Square-root growth for four outer spins of bounded diameter", Section 3: for integral `J` and two residues, the
pairing of a source array with a Lipschitz function which is supported on labels comparable to `K` is at most
`K² (ε ‖w‖_in + C η)`.
-/
import SquareRootGrowth.DiamMixedWeights

namespace SquareRootGrowth.Diam

open Finset VolumeGap UniformGap

/-- The constant in the energy of a test function. -/
noncomputable def e1c (D : ℕ) (G L α β : ℝ) : ℝ := (β + 1) * (G * L ^ 2 + ((β + 1) ^ 2 * G + G * D ^ 2 / α ^ 2))

lemma e1c_nonneg {D : ℕ} {G L α β : ℝ} (hG : 1 ≤ G) (hβ : 0 ≤ β) : 0 ≤ e1c D G L α β := by
  unfold e1c; positivity

/-- The size of the parameters of one chain. -/
structure Size (D : ℕ) (G κ : ℝ) (N m : ℕ) : Prop where
  up : (m : ℝ) + N ≤ G * κ ^ 2
  lo : κ ^ 2 ≤ G * ((m : ℝ) + N)
  lab : m ≤ D

lemma en_one {N m D : ℕ} {G L α β κ : ℝ} (hG : 1 ≤ G) (hβ : 0 ≤ β) (hκ : 1 ≤ κ) (hα : 0 < α)
    (hακ : 1 ≤ α * κ) (h : Size D G κ N m) (f : ℕ → ℝ) (h1 : ∀ i, |f i| ≤ 1) (hL : ∀ i, |f (i + 1) - f i| ≤ L / κ)
    (hs : ∀ i, f i ≠ 0 → α * κ ≤ ((m + i : ℕ) : ℝ) ∧ ((m + i : ℕ) : ℝ) ≤ β * κ) :
    enX N m f ≤ κ * e1c D G L α β := by
  have hκ0 : 0 < κ := by linarith
  have hbr : (0 : ℝ) < (m : ℝ) + N := by have := h.lo; by_contra hc; nlinarith
  have hB : ((⌊β * κ⌋₊ : ℕ) : ℝ) + 1 ≤ (β + 1) * κ := by
    have := Nat.floor_le (by positivity : 0 ≤ β * κ); linarith
  have hmD : (m : ℝ) ≤ D := by exact_mod_cast h.lab
  refine (enX_upper (β := ⌊β * κ⌋₊) hακ f h1 hL fun i hi => ⟨(hs i hi).1, Nat.le_floor (hs i hi).2⟩).trans ?_
  have a1 : ((m : ℝ) + N) * (L / κ) ^ 2 ≤ G * L ^ 2 := by
    calc _ ≤ G * κ ^ 2 * (L / κ) ^ 2 := by gcongr; exact h.up
      _ = _ := by field_simp
  have a2 : (((⌊β * κ⌋₊ : ℕ) : ℝ) + 1) ^ 2 / ((m : ℝ) + N) ≤ (β + 1) ^ 2 * G := by
    rw [div_le_iff₀ hbr]
    calc _ ≤ ((β + 1) * κ) ^ 2 := by gcongr
      _ = (β + 1) ^ 2 * κ ^ 2 := by ring
      _ ≤ (β + 1) ^ 2 * (G * ((m : ℝ) + N)) := by gcongr; exact h.lo
      _ = _ := by ring
  have a3 : ((m : ℝ) + N) * m ^ 2 / (α * κ) ^ 2 ≤ G * D ^ 2 / α ^ 2 := by
    calc _ ≤ G * κ ^ 2 * D ^ 2 / (α * κ) ^ 2 := by gcongr; exact h.up
      _ = _ := by field_simp
  calc _ ≤ (β + 1) * κ * (G * L ^ 2 + ((β + 1) ^ 2 * G + G * D ^ 2 / α ^ 2)) := by gcongr
    _ = _ := by unfold e1c; ring

/-- The test functions: bounded, Lipschitz at the scale `K`, supported on labels between `α K` and `β K`. -/
structure Test (L α β κ : ℝ) (g : ℕ → ℕ → ℝ) : Prop where
  le : ∀ k ℓ, |g k ℓ| ≤ 1
  lip : ∀ k ℓ, |g (k + 1) ℓ - g k ℓ| ≤ L / κ
  lip' : ∀ k ℓ, |g k (ℓ + 1) - g k ℓ| ≤ L / κ
  sup : ∀ k ℓ, g k ℓ ≠ 0 → α * κ ≤ k ∧ (k : ℝ) ≤ β * κ
  sup' : ∀ k ℓ, g k ℓ ≠ 0 → α * κ ≤ ℓ ∧ (ℓ : ℝ) ≤ β * κ

lemma enX_zero (N m : ℕ) : enX N m (fun _ => 0) = 0 := by simp [enX]

/-- The energies and the square sum of a test function on the rectangle. -/
lemma test_sums {N q N' p D : ℕ} {G L α β κ : ℝ} (hG : 1 ≤ G) (hβ : 0 ≤ β) (hκ : 1 ≤ κ) (hα : 0 < α)
    (hακ : 1 ≤ α * κ) (h : Size D G κ N q) (h' : Size D G κ N' p) {g : ℕ → ℕ → ℝ} (hg : Test L α β κ g) :
    ∑ i ∈ range N', enX N q (fun j => g (q + j) (p + i)) ≤ (β + 1) * e1c D G L α β * κ ^ 2 ∧
    ∑ j ∈ range N, enX N' p (fun i => g (q + j) (p + i)) ≤ (β + 1) * e1c D G L α β * κ ^ 2 ∧
    ∑ j ∈ range N, ∑ i ∈ range N', g (q + j) (p + i) ^ 2 ≤ (β + 1) ^ 2 * κ ^ 2 := by
  have hκ0 : 0 < κ := by linarith
  have he := e1c_nonneg (D := D) (L := L) (α := α) hG hβ
  have hB : ((⌊β * κ⌋₊ : ℕ) : ℝ) + 1 ≤ (β + 1) * κ := by
    have := Nat.floor_le (by positivity : 0 ≤ β * κ); linarith
  have big : ∀ k ℓ, ⌊β * κ⌋₊ < k → g k ℓ = 0 := fun k ℓ hk => by
    by_contra h0; exact absurd (Nat.le_floor (hg.sup k ℓ h0).2) (by omega)
  have big' : ∀ k ℓ, ⌊β * κ⌋₊ < ℓ → g k ℓ = 0 := fun k ℓ hk => by
    by_contra h0; exact absurd (Nat.le_floor (hg.sup' k ℓ h0).2) (by omega)
  have sq1 : ∀ k ℓ, g k ℓ ^ 2 ≤ 1 := fun k ℓ => by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hg.le k ℓ)
  refine ⟨?_, ?_, ?_⟩
  · refine (count_le (m := p) (B := ⌊β * κ⌋₊) (V := κ * e1c D G L α β) (by positivity) fun i _ => ?_).trans ?_
    · split_ifs with hi
      · exact en_one hG hβ hκ hα hακ h _ (fun _ => hg.le _ _) (fun _ => hg.lip _ _) fun j hj => hg.sup _ _ hj
      · rw [show (fun j => g (q + j) (p + i)) = fun _ => 0 from funext fun j => big' _ _ (by omega), enX_zero]
    · calc _ ≤ (β + 1) * κ * (κ * e1c D G L α β) := by gcongr
        _ = _ := by ring
  · refine (count_le (m := q) (B := ⌊β * κ⌋₊) (V := κ * e1c D G L α β) (by positivity) fun j _ => ?_).trans ?_
    · split_ifs with hi
      · exact en_one hG hβ hκ hα hακ h' _ (fun _ => hg.le _ _) (fun _ => hg.lip' _ _) fun j hj => hg.sup' _ _ hj
      · rw [show (fun i => g (q + j) (p + i)) = fun _ => 0 from funext fun i => big _ _ (by omega), enX_zero]
    · calc _ ≤ (β + 1) * κ * (κ * e1c D G L α β) := by gcongr
        _ = _ := by ring
  · refine (count_le (m := q) (B := ⌊β * κ⌋₊) (V := (β + 1) * κ) (by positivity) fun j _ => ?_).trans ?_
    · split_ifs with hj
      · refine (count_le (m := p) (B := ⌊β * κ⌋₊) (V := 1) zero_le_one fun i _ => ?_).trans (by linarith)
        split_ifs with hi
        · exact sq1 _ _
        · rw [big' _ _ (by omega)]; norm_num
      · exact (sum_eq_zero fun i _ => by rw [big _ _ (by omega)]; norm_num).le
    · calc _ ≤ (β + 1) * κ * ((β + 1) * κ) := by gcongr
        _ = _ := by ring

lemma sum_ite_line (S : Finset ℕ) (l t : ℕ) {x : ℝ} (hx : 0 ≤ x) : ∑ i ∈ S, (if i + l = t then x else 0) ≤ x := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : (S.filter fun i => i + l = t).card ≤ 1 := card_le_one.2 fun a ha b hb => by
    have := (mem_filter.1 ha).2; have := (mem_filter.1 hb).2; omega
  have : ((S.filter fun i => i + l = t).card : ℝ) ≤ 1 := by exact_mod_cast this
  nlinarith

/-- **The solution against the inverse weight**: an array with bounded energies in both labels. -/
lemma phi_weight {c : Spins} (hc : Fit c) {J q N p N' D : ℕ} (hP : Par c J q N p N') {G κ R A : ℝ} (hG : 1 ≤ G)
    (hκd : κ = (J : ℝ) + 1 / 2) (hκ : 8 * G ≤ κ) (h : Size D G κ N q) (h' : Size D G κ N' p) (hR : 0 ≤ R) (hA : 0 ≤ A)
    {φ : ℕ → ℕ → ℝ} (h0 : ∀ j i, N ≤ j ∨ N' ≤ i → φ j i = 0)
    (h1 : ∑ j ∈ range N, ∑ i ∈ range N', φ j i ^ 2 ≤ A * κ ^ 2)
    (h2 : ∀ i, enX N q (fun j => φ j i) ≤ R * ∑ j ∈ range N, φ j i ^ 2)
    (h3 : ∀ j, enX N' p (φ j) ≤ R * ∑ i ∈ range N', φ j i ^ 2) :
    ∑ s ∈ cls c, lab q p φ (s.1 + s.2) (J + s.1 - s.2) ^ 2 / Do c.S s.1 s.2 ≤
      36 * ((2 + 16 * G * (D + 1) * (R + 1 + D)) ^ 2 * A) := by
  have hκ1 : 1 ≤ κ := by linarith
  have hκ0 : 0 < κ := by linarith
  have hJ : 1 ≤ J := by
    have : (0 : ℝ) < J := by linarith
    exact_mod_cast this
  set H : ℝ := 2 + 16 * G * (D + 1) * (R + 1 + D) with hH
  have hH1 : 1 ≤ H := by have : 0 ≤ 16 * G * ((D : ℝ) + 1) * (R + 1 + D) := by positivity
                         linarith
  have k1 : ∀ i, ∀ j < N, φ j i ^ 2 ≤ H / κ * ∑ j ∈ range N, φ j i ^ 2 := fun i j hj =>
    sup_window hG hκ h.lo h.lab (fun j => φ j i) (h2 i) hj
  have k2 : ∀ j, ∀ i < N', φ j i ^ 2 ≤ H / κ * ∑ i ∈ range N', φ j i ^ 2 := fun j i hi =>
    sup_window hG hκ h'.lo h'.lab (φ j) (h3 j) hi
  set v : ℕ → ℝ := fun j => H / κ * ∑ i ∈ range N', φ j i ^ 2 with hv
  have hv0 : ∀ j, 0 ≤ v j := fun j => mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  have hvN : ∀ j, N ≤ j → v j = 0 := fun j hj => by
    simp only [hv]; rw [sum_eq_zero fun i _ => by rw [h0 j i (Or.inl hj)]; norm_num, mul_zero]
  have hvs : ∑ j ∈ range N, v j ≤ H ^ 2 * A * κ := by
    simp only [hv]; rw [← mul_sum]
    calc _ ≤ H / κ * (A * κ ^ 2) := by gcongr
      _ = H * A * κ := by field_simp
      _ ≤ _ := by have : H ≤ H ^ 2 := by nlinarith
                  gcongr
  have hvB : ∀ j, v j ≤ H ^ 2 * A := fun j => by
    rcases lt_or_ge j N with hj | hj
    · have : ∑ i ∈ range N', φ j i ^ 2 ≤ H / κ * (A * κ ^ 2) := by
        refine (sum_le_sum fun i _ => k1 i j hj).trans ?_
        rw [← mul_sum, sum_comm]; gcongr
      calc v j ≤ H / κ * (H / κ * (A * κ ^ 2)) := by simp only [hv]; gcongr
        _ = _ := by field_simp
    · rw [hvN j hj]; positivity
  let u : ℕ → ℝ := fun k => if q ≤ k then v (k - q) else 0
  have hu0 : ∀ k, 0 ≤ u k := fun k => by simp only [u]; split_ifs; exacts [hv0 _, le_rfl]
  have hu : ∀ k, u k ≤ H ^ 2 * A := fun k => by simp only [u]; split_ifs; exacts [hvB _, by positivity]
  have hus : ∀ k, u k = ∑ j ∈ range N, if k = q + j then v j else 0 := fun k => by
    simp only [u]
    split_ifs with hk
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      simp only [Nat.add_sub_cancel_left, Nat.add_left_cancel_iff]
      rw [sum_ite_eq]
      split_ifs with hj
      · rfl
      · exact hvN j (not_lt.1 fun h => hj (mem_range.2 h))
    · exact (sum_eq_zero fun j _ => ite_eq_right (by omega)).symm
  have hline : ∀ M l, ∑ i ∈ range M, u (i + l) ≤ H ^ 2 * A * ((J : ℝ) + 1 / 2) := fun M l => by
    simp_rw [hus]
    rw [sum_comm, ← hκd]
    exact (sum_le_sum fun j _ => sum_ite_line (range M) l (q + j) (hv0 j)).trans hvs
  have hΦ : ∀ k ℓ, lab q p φ k ℓ ^ 2 ≤ u k := fun k ℓ => by
    unfold lab
    split_ifs with hk
    · simp only [u, hk.1, ite_true]
      rcases lt_or_ge (ℓ - p) N' with hi | hi
      · exact k2 _ _ hi
      · rw [h0 _ _ (Or.inr hi)]; norm_num; exact hv0 _
    · norm_num; exact hu0 k
  set M := c.S + c.a₂ + c.a₃ + c.a₄ + c.a₅ + 2 with hM
  have hsub : cls c ⊆ range M ×ˢ range (J + 1) := fun s hs => by
    obtain ⟨i, l⟩ := s
    have h5 := (mem_cls hc).1 hs
    have h6 := mem_product.1 (mem_filter.1 hs).1
    exact mem_product.2 ⟨h6.1, mem_range.2 (by have := hP.S; dsimp only; omega)⟩
  calc _ ≤ ∑ s ∈ cls c, u (s.1 + s.2) / Do (2 * J) s.1 s.2 := sum_le_sum fun s _ => by
        rw [hP.S]; exact div_le_div_of_nonneg_right (hΦ _ _) (Do_pos _ _ _).le
    _ ≤ ∑ s ∈ range M ×ˢ range (J + 1), u (s.1 + s.2) / Do (2 * J) s.1 s.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => div_nonneg (hu0 _) (Do_pos _ _ _).le
    _ = ∑ i ∈ range M, ∑ l ∈ range (J + 1), u (i + l) / Do (2 * J) i l :=
        sum_product' (range M) (range (J + 1)) fun i l => u (i + l) / Do (2 * J) i l
    _ ≤ _ := sum_inv_Do hJ (by positivity) hu0 hu (hline M)

/-- **The error against the weight.** -/
lemma err_weight {c : Spins} (hc : Fit c) {J q N p N' : ℕ} (hP : Par c J q N p N') (f : ℕ → ℕ → ℝ) {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ s ∈ nds c, Ds c.S s.1 s.2 * lab q p f (s.1 + s.2 - 1) (J + s.1 - s.2) ^ 2 ≤
      2 * (1 + 2 * Y) * ((J : ℝ) + 1 / 2) ^ 2 * (∑ j ∈ range N, ∑ i ∈ range N', f j i ^ 2) +
        4 / Y * ∑ i ∈ range N', ∑ j ∈ range N, ((q + j : ℕ) : ℝ) ^ 2 * f j i ^ 2 := by
  classical
  set h : ℕ × ℕ → ℝ := fun t => (2 * (1 + 2 * Y) * ((J : ℝ) + 1 / 2) ^ 2 + 4 / Y * ((q + t.1 : ℕ) : ℝ) ^ 2) * f t.1 t.2 ^ 2 with hh
  have hh0 : ∀ t, 0 ≤ h t := fun t => by simp only [hh]; positivity
  let T : ℕ × ℕ → ℕ × ℕ := fun s => (s.1 + s.2 - 1 - q, J + s.1 - s.2 - p)
  have facts : ∀ s ∈ nds c, 1 ≤ s.1 ∧ 1 ≤ s.2 ∧ s.2 ≤ J ∧ q ≤ s.1 + s.2 - 1 ∧ p ≤ J + s.1 - s.2 ∧
      s.1 + s.2 - 1 - q < N ∧ J + s.1 - s.2 - p < N' := fun s hs => by
    obtain ⟨i, l⟩ := s
    have h1 := (mem_nds hc).1 hs
    obtain ⟨g0, g1, g2, g3, g4⟩ := hP
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hinj : Set.InjOn T (nds c) := fun s hs t ht hst => by
    have h1 := facts s hs; have h2 := facts t ht
    simp only [T, Prod.mk.injEq] at hst
    ext <;> omega
  calc _ ≤ ∑ s ∈ nds c, h (T s) := sum_le_sum fun s hs => by
        obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := facts s hs
        unfold lab
        rw [ite_eq_left ⟨u4, u5⟩, hP.S]
        simp only [hh, T]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have := Ds_split (J := J) u1 u2 u3 hY
        rwa [show q + (s.1 + s.2 - 1 - q) = s.1 + s.2 - 1 by omega]
    _ = ∑ t ∈ (nds c).image T, h t := (sum_image hinj).symm
    _ ≤ ∑ t ∈ range N ×ˢ range N', h t := sum_le_sum_of_subset_of_nonneg (fun t ht => by
        obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
        obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := facts s hs
        exact mem_product.2 ⟨mem_range.2 u6, mem_range.2 u7⟩) fun t _ _ => hh0 t
    _ = ∑ j ∈ range N, ∑ i ∈ range N', h (j, i) := sum_product _ _ _
    _ = _ := by
        rw [sum_comm (s := range N') (t := range N), mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by simp only [hh]; ring

end SquareRootGrowth.Diam

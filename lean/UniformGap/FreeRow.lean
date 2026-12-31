/-
"A Uniform Volume Gap at Equal Weights", Section 3.3: Lemma 3.2 (the free first row) and the norm of `Z`.
-/
import UniformGap.Defs
import VolumeGap.StarkSpectrum
import UniformGap.FreeRowGrid

namespace UniformGap

open VolumeGap Finset FreeRowAux

variable (c : Spins)

/-! ### The march on the lattice -/

namespace FreeRowAux

/-- The light cone of the march. -/
lemma march_cone {N N' j₀ : ℕ} {m n : ℝ} (hm : 0 ≤ m) {f : ℕ → ℕ → ℝ}
    (h0 : ∀ i j, N ≤ i ∨ N' ≤ j → f i j = 0) (h1 : ∀ j, f 0 j = if j = j₀ then 1 else 0)
    (h2 : ∀ i j, i + 1 < N → j < N' →
      chainOp (starkLink N m) (fun i => f i j) i + chainOp (starkLink N' n) (f i) j = 0) :
    ∀ i j, (j₀ + i < j ∨ j + i < j₀) → f i j = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro j hj
  rcases i with _ | i
  · rw [h1, ite_eq_right (by omega)]
  by_cases hi : i + 1 < N
  swap
  · exact h0 _ _ (Or.inl (by omega))
  by_cases hj' : j < N'
  swap
  · exact h0 _ _ (Or.inr (by omega))
  have e := h2 i j hi hj'
  unfold chainOp at e
  beta_reduce at e
  have e1 : (if i = 0 then 0 else starkLink N m i * f (i - 1) j) = 0 := by
    split_ifs with h
    · rfl
    · rw [ih (i - 1) (by omega) j (by omega), mul_zero]
  have e2 : (if j = 0 then 0 else starkLink N' n j * f i (j - 1)) = 0 := by
    split_ifs with h
    · rfl
    · rw [ih i (by omega) (j - 1) (by omega), mul_zero]
  rw [e1, e2, ih i (by omega) (j + 1) (by omega)] at e
  simp only [mul_zero, zero_add, add_zero, mul_eq_zero] at e
  exact e.resolve_left (starkLink_ne_zero hm _ (by omega) hi)

lemma pt_not_mem {i j : ℕ} (h : c.rowN₁ ≤ i ∨ c.rowN₂ ≤ j) : c.rowPt i j ∉ c.sites := fun hp => by
  obtain ⟨i', hi, j', hj, e⟩ := c.row_sites_eq_pt hp
  have := c.row_pt_injective e
  omega

/-- The walls at a source, in indices. -/
lemma src_walls {c : Spins} (hmod : c.a₂ % 2 = c.a₃ % 2) {i j : ℕ} (h : c.rowPt i j ∈ c.src) :
    (c.S : ℤ) + 2 ≤ |(c.a₂ : ℤ) - c.a₃| + 2 * i + (|(c.a₄ : ℤ) - c.a₅| + 2 * j) ∧
      |(c.a₂ : ℤ) - c.a₃| + 2 * i - (|(c.a₄ : ℤ) - c.a₅| + 2 * j) ≤ c.S ∧
      -(c.S : ℤ) + 2 ≤ |(c.a₂ : ℤ) - c.a₃| + 2 * i - (|(c.a₄ : ℤ) - c.a₅| + 2 * j) := by
  rw [Spins.row_mem_src, Spins.row_mem_sites] at h
  obtain ⟨⟨⟨-, -, -, h1⟩, -, h2, h3, h4, h5⟩, h6⟩ := h
  unfold Spins.rowPt at *
  dsimp only at *
  refine ⟨?_, h2, ?_⟩ <;> omega

/-- The walls at an output, in indices. -/
lemma tgt_walls {c : Spins} {i j : ℕ} (h : c.rowPt i j ∈ c.tgt) :
    (c.S : ℤ) ≤ |(c.a₂ : ℤ) - c.a₃| + 2 * i + (|(c.a₄ : ℤ) - c.a₅| + 2 * j) ∧
      |(c.a₂ : ℤ) - c.a₃| + 2 * i - (|(c.a₄ : ℤ) - c.a₅| + 2 * j) ≤ c.S ∧
      -(c.S : ℤ) ≤ |(c.a₂ : ℤ) - c.a₃| + 2 * i - (|(c.a₄ : ℤ) - c.a₅| + 2 * j) ∧
      (|(c.a₂ : ℤ) - c.a₃| + 2 * i + (|(c.a₄ : ℤ) - c.a₅| + 2 * j) - c.S) % 4 = 0 := by
  rw [Spins.row_mem_tgt, Spins.row_mem_sites] at h
  obtain ⟨⟨-, -, h2, h3, h4, h5⟩, h6⟩ := h
  unfold Spins.rowPt at *
  dsimp only at *
  refine ⟨h4, h2, ?_, ?_⟩ <;> omega

/-- The three cases of the last row. -/
lemma last_row_case {c : Spins} (hc : c.Pairing) {i j j₀ : ℕ} (hj₀ : c.rowPt 0 j₀ ∈ c.src)
    (hq : c.rowPt i j ∈ c.tgt) (hlast : i + 1 = c.rowN₁) :
    (∃ r, c.rowN₁ = c.rowN₂ + 2 * r) ∨
      ∃ N₁ r : ℕ, c.rowN₁ = N₁ + 2 * r ∧ c.n = ((N₁ : ℝ) - c.rowN₂) / 2 ∧ 2 * r + c.rowN₂ ≤ j + j₀ := by
  obtain ⟨hS, hp1, hp0, lt1, lt2, mod1, mod2, hodd, heven, -, -, -⟩ := hc
  obtain ⟨u0, -, -⟩ := src_walls mod2 hj₀
  obtain ⟨-, d1, -, hpar⟩ := tgt_walls hq
  have hA : |(c.a₂ : ℤ) - c.a₃| = c.a₃ - c.a₂ := by rw [abs_of_nonpos (by omega)]; ring
  have e' : c.rowN₁ = c.a₂ + 1 := by unfold Spins.rowN₁; omega
  rw [e'] at hlast ⊢
  by_cases h45 : c.a₄ < c.a₅
  · have e : c.rowN₂ = c.a₄ + 1 := by unfold Spins.rowN₂; omega
    rw [e]
    exact Or.inl ⟨(c.a₂ - c.a₄) / 2, by omega⟩
  · have hoddS : Odd c.S := by
      by_contra h
      have := heven (Nat.not_odd_iff_even.1 h)
      omega
    obtain ⟨s, hs⟩ := hoddS
    have hB : |(c.a₄ : ℤ) - c.a₅| = c.a₄ - c.a₅ := abs_of_nonneg (by omega)
    have e : c.rowN₂ = c.a₅ + 1 := by unfold Spins.rowN₂; omega
    rw [e]
    rw [hA, hB] at u0 d1 hpar
    refine Or.inr ⟨c.a₄ + 1, (c.a₂ - c.a₄) / 2, by omega, ?_, by omega⟩
    have h : (c.a₅ : ℝ) ≤ c.a₄ := by exact_mod_cast not_lt.1 h45
    unfold Spins.n; rw [abs_of_nonneg (by linarith)]; push_cast; ring

/-- A neighbour of an output that is not a source is outside the light cone or beyond the far wall. -/
lemma far_case {c : Spins} (hc : c.Pairing) {i j i' j' j₀ : ℕ} (hj₀ : c.rowPt 0 j₀ ∈ c.src)
    (hq : c.rowPt i j ∈ c.tgt) (hr : c.rowPt i' j' ∉ c.src) (hi' : i' < c.rowN₁) (hj' : j' < c.rowN₂)
    (hadj : i' = i + 1 ∧ j' = j ∨ i = i' + 1 ∧ j' = j ∨ i' = i ∧ j' = j + 1 ∨ i' = i ∧ j = j' + 1)
    (hcone : ¬ (j₀ + i' < j' ∨ j' + i' < j₀)) :
    ∃ r s : ℕ, c.rowN₁ = c.rowN₂ + 2 * r ∧ c.n = r + c.m + s ∧ j' + j₀ + 2 * (r + s) < i' := by
  obtain ⟨hS, hp1, hp0, lt1, lt2, mod1, mod2, hodd, heven, -, -, -⟩ := hc
  obtain ⟨u0, -, d0⟩ := src_walls mod2 hj₀
  obtain ⟨u1, d1, d2, hpar⟩ := tgt_walls hq
  have hA : |(c.a₂ : ℤ) - c.a₃| = c.a₃ - c.a₂ := by rw [abs_of_nonpos (by omega)]; ring
  have hBn : 0 ≤ |(c.a₄ : ℤ) - c.a₅| := abs_nonneg _
  have hBc := abs_cases ((c.a₄ : ℤ) - c.a₅)
  have hd : (c.S : ℤ) < |(c.a₂ : ℤ) - c.a₃| + 2 * i' - (|(c.a₄ : ℤ) - c.a₅| + 2 * j') := by
    by_contra hd
    apply hr
    rw [Spins.row_mem_src, Spins.row_mem_sites]
    have hi2 : i' < c.a₂ + 1 := lt_of_lt_of_le hi' (by unfold Spins.rowN₁; omega)
    have hj2 : j' ≤ c.a₄ ∧ j' ≤ c.a₅ := by unfold Spins.rowN₂ at hj'; omega
    unfold Spins.rowPt
    dsimp only
    rw [hA] at u0 d0 u1 d1 d2 hpar hd ⊢
    generalize |(c.a₄ : ℤ) - c.a₅| = M at *
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> omega
  rw [hA] at u0 d0 u1 d1 d2 hpar hd
  have hSe : Even c.S := by
    by_contra h
    obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.1 h
    generalize |(c.a₄ : ℤ) - c.a₅| = M at *
    omega
  obtain ⟨h5, h35⟩ := heven hSe
  have h45 : c.a₄ < c.a₅ := by omega
  have hB : |(c.a₄ : ℤ) - c.a₅| = c.a₅ - c.a₄ := by rw [abs_of_nonpos (by omega)]; ring
  have e' : c.rowN₁ = c.a₂ + 1 := by unfold Spins.rowN₁; omega
  have e : c.rowN₂ = c.a₄ + 1 := by unfold Spins.rowN₂; omega
  obtain ⟨r, hr⟩ : ∃ r, c.a₂ = c.a₄ + 2 * r := ⟨(c.a₂ - c.a₄) / 2, by omega⟩
  obtain ⟨s, hs⟩ : ∃ s, c.a₅ = c.a₃ + 2 * s := ⟨(c.a₅ - c.a₃) / 2, by omega⟩
  refine ⟨r, s, by omega, ?_, ?_⟩
  · have h : (c.a₄ : ℝ) < c.a₅ := by exact_mod_cast h45
    have h' : (c.a₂ : ℝ) < c.a₃ := by exact_mod_cast lt2
    have r1 : (c.a₂ : ℝ) = c.a₄ + 2 * r := by exact_mod_cast hr
    have r2 : (c.a₅ : ℝ) = c.a₃ + 2 * s := by exact_mod_cast hs
    unfold Spins.n Spins.m
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · rw [hB] at u0 d0 hd
    omega

/-- The march from one source of the first row. -/
lemma march_source {c : Spins} (hc : c.Pairing) (j₀ : Fin c.rowN₂) :
    ∃ f : ℕ → ℕ → ℝ, (∀ j, f 0 j = if j = j₀ then 1 else 0) ∧
      (c.rowPt 0 j₀ ∈ c.src → ∀ i j, c.rowPt i j ∈ c.tgt →
        chainOp (starkLink c.rowN₁ c.m) (fun i => f i j) i + chainOp (starkLink c.rowN₂ c.n) (f i) j = 0) ∧
      (c.rowPt 0 j₀ ∈ c.src → ∀ i j i' j', c.rowPt i j ∈ c.tgt → c.rowPt i' j' ∉ c.src →
        (i' = i + 1 ∧ j' = j ∨ i = i' + 1 ∧ j' = j ∨ i' = i ∧ j' = j + 1 ∨ i' = i ∧ j = j' + 1) →
        f i' j' = 0) := by
  obtain ⟨f, f0, f1, f2, f3⟩ := march_exists (N := c.rowN₁) c.row_m_nonneg c.row_n_nonneg
    (Nat.succ_pos _) j₀.2
  have fc := march_cone c.row_m_nonneg f0 f1 fun i j hi hj =>
    f2 i j (Nat.lt_of_succ_lt hi) hj (Or.inl hi)
  refine ⟨f, f1, fun hj₀ i j hq => ?_, fun hj₀ i j i' j' hq hr hadj => ?_⟩
  · obtain ⟨i₁, hi, j₁, hj, e⟩ := c.row_sites_eq_pt (c.row_mem_tgt.1 hq).1
    obtain ⟨rfl, rfl⟩ := c.row_pt_injective e
    refine f2 i j hi hj ?_
    by_cases hlast : i + 1 < c.rowN₁
    · exact Or.inl hlast
    · exact Or.inr (last_row_case hc hj₀ hq (Nat.le_antisymm hi (not_lt.1 hlast)))
  · by_cases hi' : i' < c.rowN₁
    swap
    · exact f0 _ _ (Or.inl (by omega))
    by_cases hj' : j' < c.rowN₂
    swap
    · exact f0 _ _ (Or.inr (by omega))
    by_cases hcone : (j₀ : ℕ) + i' < j' ∨ j' + i' < j₀
    · exact fc _ _ hcone
    obtain ⟨r, s, h1, h2, h3⟩ := far_case hc hj₀ hq hr hi' hj' hadj hcone
    exact f3 r s h1 h2 i' j' h3

/-- `Z` on the rectangle against the rectangle norm. -/
lemma Z_rect_le {c : Spins} (h21 : c.rowN₂ ≤ c.rowN₁) {φ : ℤ × ℤ → ℝ} (hφ : ∀ p ∉ c.sites, φ p = 0) :
    ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂, c.Z φ (c.rowPt i j) ^ 2 ≤
      (2 * (c.rowN₁ : ℝ)) ^ 2 * ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂, φ (c.rowPt i j) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ c.rowN₁ := by exact_mod_cast (Nat.succ_pos _ : 0 < c.rowN₁)
  have hN2 : (1 : ℝ) ≤ c.rowN₂ := by exact_mod_cast (Nat.succ_pos _ : 0 < c.rowN₂)
  have hN : (c.rowN₂ : ℝ) ≤ c.rowN₁ := by exact_mod_cast h21
  have hx : ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂,
      chainOp (starkLink c.rowN₁ c.m) (fun i => φ (c.rowPt i j)) i ^ 2 ≤
        ((c.rowN₁ : ℝ) - 1) ^ 2 * ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂, φ (c.rowPt i j) ^ 2 := by
    have hE' : ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂, φ (c.rowPt i j) ^ 2 =
      ∑ j ∈ range c.rowN₂, ∑ i ∈ range c.rowN₁, φ (c.rowPt i j) ^ 2 := sum_comm
    rw [sum_comm, hE', mul_sum]
    exact sum_le_sum fun j _ => stark_norm c.row_m_nonneg (X := fun i => φ (c.rowPt i j))
      fun k hk => hφ _ (pt_not_mem c (Or.inl hk))
  have hy : ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂,
      chainOp (starkLink c.rowN₂ c.n) (fun j => φ (c.rowPt i j)) j ^ 2 ≤
        ((c.rowN₂ : ℝ) - 1) ^ 2 * ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂, φ (c.rowPt i j) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => stark_norm c.row_n_nonneg (X := fun j => φ (c.rowPt i j))
      fun k hk => hφ _ (pt_not_mem c (Or.inr hk))
  have hE0 : 0 ≤ ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂, φ (c.rowPt i j) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hp : ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂, c.Z φ (c.rowPt i j) ^ 2 ≤
      ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂,
        (2 * chainOp (starkLink c.rowN₁ c.m) (fun i => φ (c.rowPt i j)) i ^ 2 +
          2 * chainOp (starkLink c.rowN₂ c.n) (fun j => φ (c.rowPt i j)) j ^ 2) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [c.row_Z_pt, ← mul_add]
    exact add_sq_le
  simp_rw [sum_add_distrib, ← mul_sum] at hp
  generalize ∑ i ∈ range c.rowN₁, ∑ j ∈ range c.rowN₂, φ (c.rowPt i j) ^ 2 = E at *
  have h1 : ((c.rowN₁ : ℝ) - 1) ^ 2 ≤ (c.rowN₁ : ℝ) ^ 2 := by nlinarith
  have h2 : ((c.rowN₂ : ℝ) - 1) ^ 2 ≤ (c.rowN₁ : ℝ) ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h1 hE0, mul_le_mul_of_nonneg_right h2 hE0]

end FreeRowAux

/-! ### FROZEN statements -/

/-- By Lemma 3.1 each chain has norm at most `B`, so `‖Z‖ ≤ 2B`. -/
theorem Z_norm_le {c : Spins} (hc : c.Pairing) {φ : ℤ × ℤ → ℝ} (hφ : ∀ p ∉ c.sites, φ p = 0) :
    ∑ q ∈ c.sites, c.Z φ q ^ 2 ≤ (2 * c.B) ^ 2 * ∑ p ∈ c.sites, φ p ^ 2 := by
  have hB : c.B = c.rowN₁ := by unfold Spins.B; rw [c.row_a_eq]; ring
  have h21 : c.rowN₂ ≤ c.rowN₁ := by
    have h1 := hc.lt₁; have h2 := hc.lt₂
    unfold Spins.rowN₁ Spins.rowN₂; omega
  rw [c.row_sum_sites_eq (g := fun p => φ p ^ 2) fun p hp => by rw [hφ p hp]; ring, hB]
  exact (c.row_sum_sites_le fun p => sq_nonneg _).trans (Z_rect_le h21 hφ)

/-- **Lemma 3.2 (free first row)**, existence: arbitrary data on the sources of the row `ℓ = m` extend
to a vector of `ker Z_{𝒫S}`. -/
theorem free_row_exists {c : Spins} (hc : c.Pairing) (φ : ℤ × ℤ → ℝ) :
    ∃ ψ : ℤ × ℤ → ℝ, (∀ p ∉ c.src, ψ p = 0) ∧ (∀ q ∈ c.tgt, c.Z ψ q = 0) ∧
      ∀ p ∈ c.src, el p = c.m → ψ p = φ p := by
  classical
  choose f f1 f2 f3 using march_source hc
  set w : Fin c.rowN₂ → ℝ := fun j₀ => if c.rowPt 0 j₀ ∈ c.src then φ (c.rowPt 0 j₀) else 0 with hw
  set F : ℕ → ℕ → ℝ := fun i j => ∑ j₀, f j₀ i j * w j₀ with hF
  set ψ : ℤ × ℤ → ℝ := fun p => if p ∈ c.src then
    F ((p.1 - |(c.a₂ : ℤ) - c.a₃|) / 2).toNat ((p.2 - |(c.a₄ : ℤ) - c.a₅|) / 2).toNat else 0 with hψ
  have hψpt : ∀ i j, c.rowPt i j ∈ c.src → ψ (c.rowPt i j) = F i j := fun i j h => by
    rw [hψ]; simp only; rw [ite_eq_left h]
    unfold Spins.rowPt; simp only
    congr 1 <;> omega
  refine ⟨ψ, fun p hp => ite_eq_right hp, fun q hq => ?_, fun p hp hm => ?_⟩
  · obtain ⟨i, hi, j, hj, rfl⟩ := c.row_sites_eq_pt (c.row_mem_tgt.1 hq).1
    have hnb : ∀ i' j', (i' = i + 1 ∧ j' = j ∨ i = i' + 1 ∧ j' = j ∨ i' = i ∧ j' = j + 1 ∨
        i' = i ∧ j = j' + 1) → ψ (c.rowPt i' j') = F i' j' := by
      intro i' j' hadj
      by_cases h : c.rowPt i' j' ∈ c.src
      · exact hψpt _ _ h
      · rw [hψ]; simp only; rw [ite_eq_right h]
        refine (sum_eq_zero fun j₀ _ => ?_).symm
        by_cases hs : c.rowPt 0 j₀ ∈ c.src
        · rw [f3 j₀ hs i j i' j' hq h hadj, zero_mul]
        · simp only [hw]; rw [ite_eq_right hs, mul_zero]
    have e : c.Z ψ (c.rowPt i j) = chainOp (starkLink c.rowN₁ c.m) (fun i => F i j) i +
        chainOp (starkLink c.rowN₂ c.n) (F i) j := by
      rw [c.row_Z_pt]
      unfold chainOp
      beta_reduce
      rw [hnb (i + 1) j (by omega), hnb i (j + 1) (by omega)]
      congr 2
      · split_ifs with h
        · rfl
        · rw [hnb (i - 1) j (by omega)]
      · split_ifs with h
        · rfl
        · rw [hnb i (j - 1) (by omega)]
    rw [e, hF]
    have e1 := chainOp_sum univ (starkLink c.rowN₁ c.m) (fun (j₀ : Fin c.rowN₂) i => f j₀ i j) w i
    have e2 := chainOp_sum univ (starkLink c.rowN₂ c.n) (fun (j₀ : Fin c.rowN₂) j => f j₀ i j) w j
    beta_reduce at e1 e2 ⊢
    rw [e1, e2, ← sum_add_distrib]
    refine sum_eq_zero fun j₀ _ => ?_
    by_cases hs : c.rowPt 0 j₀ ∈ c.src
    · rw [← add_mul, f2 j₀ hs i j hq, zero_mul]
    · simp only [hw]; rw [ite_eq_right hs]; ring
  · obtain ⟨i, hi, j, hj, rfl⟩ := c.row_sites_eq_pt (c.row_mem_src.1 hp).1
    have hi0 : i = 0 := by
      have e : (((c.rowPt i j).1 : ℤ) : ℝ) / 2 = c.m + i := by
        unfold Spins.rowPt Spins.m; push_cast; ring
      unfold el at hm; rw [e] at hm
      exact_mod_cast (by linarith : (i : ℝ) = 0)
    subst hi0
    rw [hψpt _ _ hp, hF]
    simp only
    rw [sum_eq_single ⟨j, hj⟩]
    · rw [f1, ite_eq_left rfl, hw]; simp only; rw [ite_eq_left hp, one_mul]
    · intro b _ hb
      rw [f1, ite_eq_right (fun h => hb (Fin.ext h.symm)), zero_mul]
    · exact fun h => absurd (mem_univ _) h

/-- **Lemma 3.2 (free first row)**, uniqueness. -/
theorem free_row_unique {c : Spins} (hc : c.Pairing) {ψ : ℤ × ℤ → ℝ} (hψ : ∀ p ∉ c.src, ψ p = 0)
    (hker : ∀ q ∈ c.tgt, c.Z ψ q = 0) (h0 : ∀ p ∈ c.src, el p = c.m → ψ p = 0) : ψ = 0 :=
  funext fun p => march_unique (by have := hc.mod₂; omega) hψ (ez p) (fun q hq _ _ => hker q hq) h0 p
    (by linarith)

end UniformGap

/-
Section 9: the normalised products `H_i(θ)` against those of the model, for `i ≲ √B`, and their
monotonicity further out ((9.7) and "No growth further out"). No cutoff in `t` is needed.
-/
import SharpSlope.TailBarrier

namespace SharpSlope

open Finset

/-- The normalised partial product. -/
noncomputable def nq (h : ℕ → ℝ) (θ : ℝ) (i : ℕ) : ℝ := cp h θ i / √(∏ k ∈ range i, h (k + 1))

theorem nq_succ (h : ℕ → ℝ) (θ : ℝ) (i : ℕ) (hp : 0 ≤ ∏ k ∈ range i, h (k + 1)) :
    nq h θ (i + 1) = nq h θ i * (cf h θ i / √(h (i + 1))) := by
  unfold nq cp
  rw [prod_range_succ, prod_range_succ, Real.sqrt_mul hp, mul_div_mul_comm]

/-- `H_i`. -/
noncomputable def HH (h v : ℕ → ℝ) (r i : ℕ) (θ : ℝ) : ℝ := nq h θ i * nq v θ (r - i) / nq v θ r

/-- The parameters of Section 9, doubled: `α = a + 1`, `L = α + 2e + m`. -/
structure Par (m e K₀ a r : ℕ) (L : ℝ) : Prop where
  hm : 1 ≤ m
  he : 1 ≤ e
  hr : r ≤ a
  eL : L = a + 1 + 2 * e + m
  h1 : 2 * (r : ℝ) - a ≤ K₀
  h2 : (a : ℝ) - 2 * r ≤ K₀

section
variable {m e K₀ a r : ℕ} {L θ : ℝ}

namespace Par

theorem Lpos (P : Par m e K₀ a r L) : (a : ℝ) + 4 ≤ L ∧ 0 < L := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast P.hm
  have h2 : (1 : ℝ) ≤ e := by exact_mod_cast P.he
  have h3 : (0 : ℝ) ≤ a := by positivity
  rw [P.eL]; constructor <;> linarith

theorem hb (P : Par m e K₀ a r L) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ r) :
    0 < hL m L k ∧ hL m L k ≤ hM m k ∧ hL m L k ≤ 1 := by
  refine hL_bounds P.hm P.Lpos.2 hk ?_
  have h1 : (k : ℝ) ≤ a := by exact_mod_cast hk'.trans P.hr
  have h2 : (0 : ℝ) ≤ e := by positivity
  rw [P.eL]; linarith

theorem vb (P : Par m e K₀ a r L) {k : ℕ} (hk' : k ≤ r) :
    0 ≤ vL ((a + 1 : ℕ) : ℝ) L k ∧ vL ((a + 1 : ℕ) : ℝ) L k ≤ 1 := by
  refine vL_bounds (by positivity) ?_ P.Lpos.2 ?_
  · push_cast; linarith [P.Lpos.1]
  · exact_mod_cast (by have := P.hr; omega : k ≤ a + 1)

theorem vpos (P : Par m e K₀ a r L) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ r) :
    0 < vL ((a + 1 : ℕ) : ℝ) L k := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (k : ℝ) < ((a + 1 : ℕ) : ℝ) := by exact_mod_cast (by have := P.hr; omega : k < a + 1)
  have := P.Lpos.2
  have : 0 < ((a + 1 : ℕ) : ℝ) - k := by linarith
  unfold vL; positivity

theorem hprod (P : Par m e K₀ a r L) {i : ℕ} (hi : i ≤ r) : 0 < ∏ k ∈ range i, hL m L (k + 1) :=
  prod_pos fun _ hk => (P.hb (by omega) (by rw [mem_range] at hk; omega)).1

theorem vprod (P : Par m e K₀ a r L) {i : ℕ} (hi : i ≤ r) :
    0 < ∏ k ∈ range i, vL ((a + 1 : ℕ) : ℝ) L (k + 1) :=
  prod_pos fun _ hk => P.vpos (by omega) (by rw [mem_range] at hk; omega)

theorem hcf (P : Par m e K₀ a r L) (h0 : 0 ≤ θ) {i : ℕ} (hi : i ≤ r) : 1 ≤ cf (hL m L) θ i :=
  (cf_bounds h0 fun _ hk hk' => ⟨(P.hb hk (hk'.trans hi)).1.le, (P.hb hk (hk'.trans hi)).2.2⟩).1

theorem vcf (P : Par m e K₀ a r L) (h0 : 0 ≤ θ) {i : ℕ} (hi : i ≤ r) :
    1 ≤ cf (vL ((a + 1 : ℕ) : ℝ) L) θ i :=
  (cf_bounds h0 fun _ _ hk' => P.vb (hk'.trans hi)).1

theorem hnq (P : Par m e K₀ a r L) (h0 : 0 ≤ θ) {i : ℕ} (hi : i ≤ r) : 0 < nq (hL m L) θ i :=
  div_pos (prod_pos fun k hk => by
    have := P.hcf h0 (i := k) (by have := mem_range.1 hk; omega)
    linarith) (Real.sqrt_pos.2 (P.hprod hi))

theorem vnq (P : Par m e K₀ a r L) (h0 : 0 ≤ θ) {i : ℕ} (hi : i ≤ r) :
    0 < nq (vL ((a + 1 : ℕ) : ℝ) L) θ i :=
  div_pos (prod_pos fun k hk => by
    have := P.vcf h0 (i := k) (by have := mem_range.1 hk; omega)
    linarith) (Real.sqrt_pos.2 (P.vprod hi))

theorem HH_pos (P : Par m e K₀ a r L) (h0 : 0 ≤ θ) {i : ℕ} (hi : i ≤ r) :
    0 < HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r i θ :=
  div_pos (mul_pos (P.hnq h0 hi) (P.vnq h0 (Nat.sub_le r i))) (P.vnq h0 le_rfl)

/-- (9.6). -/
theorem HH_succ (P : Par m e K₀ a r L) (h0 : 0 ≤ θ) {i j : ℕ} (hij : i + j + 1 = r) :
    HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r (i + 1) θ =
      HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r i θ * (cf (hL m L) θ i / √(hL m L (i + 1)) *
        (√(vL ((a + 1 : ℕ) : ℝ) L (j + 1)) / cf (vL ((a + 1 : ℕ) : ℝ) L) θ j)) := by
  unfold HH
  rw [show r - i = j + 1 by omega, show r - (i + 1) = j by omega,
    nq_succ _ _ i (P.hprod (by omega)).le, nq_succ _ _ j (P.vprod (by omega)).le]
  have a1 := (P.vcf h0 (i := j) (by omega))
  have a2 := (Real.sqrt_pos.2 (P.vpos (k := j + 1) (by omega) (by omega))).ne'
  have a3 : cf (vL ((a + 1 : ℕ) : ℝ) L) θ j ≠ 0 := by linarith
  field_simp

theorem Lsq (P : Par m e K₀ a r L) : L ^ 2 - ((a + 1 : ℕ) : ℝ) ^ 2 ≤ (4 * e + 2 * m) * L := by
  have h0 : (0 : ℝ) ≤ (2 * e + m) := by positivity
  have h := P.eL
  push_cast
  have : L ^ 2 - ((a : ℝ) + 1) ^ 2 = (2 * e + m) * (L + (a + 1)) := by rw [h]; ring
  rw [this]
  nlinarith [P.Lpos.1]

/-- No growth further out. -/
theorem HH_mono (P : Par m e K₀ a r L) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {i : ℕ} (hi : i + 1 ≤ r)
    (c1 : 5 * m * L ≤ ((i : ℝ) + 1) ^ 2) (c2 : 2 * K₀ + 10 ≤ i + 1) :
    HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r (i + 1) θ ≤
      HH (hL m L) (vL ((a + 1 : ℕ) : ℝ) L) r i θ := by
  obtain ⟨j, hj⟩ : ∃ j, i + j + 1 = r := ⟨r - i - 1, by omega⟩
  obtain ⟨L4, L0⟩ := P.Lpos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast P.hm
  have hK : (0 : ℝ) ≤ K₀ := by positivity
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have c2' : 2 * (K₀ : ℝ) + 10 ≤ i + 1 := by exact_mod_cast c2
  have hr' : (r : ℝ) = i + j + 1 := by exact_mod_cast hj.symm
  have p1 := P.h1
  have hα : ((a + 1 : ℕ) : ℝ) ≤ L := by push_cast; linarith
  have hia : (i : ℝ) + 1 ≤ a := by exact_mod_cast hi.trans P.hr
  have hLm : (i : ℝ) + 1 + m < L := by
    rw [P.eL]; have : (0 : ℝ) ≤ e := by positivity
    linarith
  set n : ℝ := i + 1 with hn
  have n0 : 0 < n := by positivity
  have q0 : 25 * (m : ℝ) ^ 2 * L ^ 2 ≤ n ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) c1 2
    calc _ = (5 * m * L) ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  have w : ∀ k : ℕ, (k : ℝ) ≤ j + 1 → 9 / 4 * n ^ 2 / L ^ 2 ≤ 1 - vL ((a + 1 : ℕ) : ℝ) L k := by
    intro k hk
    rw [vL_eq L0]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have s1 : 3 / 2 * n ≤ ((a + 1 : ℕ) : ℝ) - 2 * k := by push_cast; linarith
    have s2 := pow_le_pow_left₀ (by positivity) s1 2
    have s3 := profD_sq (C := L) (by positivity : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ)) hα 0
    have s4 : 0 ≤ L ^ 2 - ((a + 1 : ℕ) : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hα 2
      linarith
    linarith
  -- the ratios
  have k1 : cf (hL m L) θ i ≤ cf (vL ((a + 1 : ℕ) : ℝ) L) θ j := by
    refine (horiz_upper P.hm L0 h0 h1 i (by linarith)).trans ((fbr_mono h0 ?_).trans
      (vert_lower (by positivity) hα L0 h0 j (by push_cast; linarith)))
    refine le_trans ?_ (w j (by linarith))
    rw [← hn, div_pow, div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : (4 * (m : ℝ)) ^ 2 * L ^ 2 + n ^ 2 * (3 / 2 * n ^ 2) ≤ 9 / 4 * n ^ 4 := by
      have : 0 ≤ (m : ℝ) ^ 2 * L ^ 2 := by positivity
      nlinarith
    calc _ ≤ 9 / 4 * n ^ 4 * L ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have k2 : vL ((a + 1 : ℕ) : ℝ) L (j + 1) ≤ hL m L (i + 1) := by
    have d1 := hL_deficit P.hm L0 (n := i + 1) (by omega) (by push_cast; linarith)
    have d2 := w (j + 1) (by push_cast; linarith)
    have : 5 * (m : ℝ) ^ 2 / (((i + 1 : ℕ) : ℝ) + 1) ^ 2 +
        3 / 2 * (((i + 1 : ℕ) : ℝ) + 1) ^ 2 / L ^ 2 ≤ 9 / 4 * n ^ 2 / L ^ 2 := by
      have e1 : ((i + 1 : ℕ) : ℝ) + 1 = n + 1 := by rw [hn]; push_cast; ring
      rw [e1]
      have t1 : 5 * (m : ℝ) ^ 2 / (n + 1) ^ 2 ≤ 1 / 5 * n ^ 2 / L ^ 2 := by
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ n0.le (by linarith : n ≤ n + 1) 2)).trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have t2 : 3 / 2 * (n + 1) ^ 2 / L ^ 2 ≤ 2 * n ^ 2 / L ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith
      have t3 : 1 / 5 * n ^ 2 / L ^ 2 + 2 * n ^ 2 / L ^ 2 + 1 / 20 * n ^ 2 / L ^ 2 =
        9 / 4 * n ^ 2 / L ^ 2 := by ring
      have : 0 ≤ 1 / 20 * n ^ 2 / L ^ 2 := by positivity
      linarith
    linarith
  rw [P.HH_succ h0 hj]
  refine mul_le_of_le_one_right (P.HH_pos h0 (by omega)).le ?_
  have hh := (P.hb (k := i + 1) (by omega) hi).1
  have v1 := P.vcf h0 (i := j) (by omega)
  rw [div_mul_div_comm, div_le_one (mul_pos (Real.sqrt_pos.2 hh) (by linarith)), mul_comm]
  exact mul_le_mul (Real.sqrt_le_sqrt k2) k1 (by linarith [P.hcf h0 (i := i) (by omega)])
    (Real.sqrt_nonneg _)

/-- The horizontal part of a factor in the window `i ≲ √L`; `q = √L`. -/
theorem factor_h (P : Par m e K₀ a r L) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {i : ℕ} (hi : i + 1 ≤ r)
    {D q : ℝ} (hD : 1 ≤ D) (q3 : 1 ≤ q) (q2 : q ^ 2 = L) (hw : ((i : ℝ) + 1 + m) ^ 2 ≤ D * L)
    (hL2 : 2 * D ≤ L) :
    cf (hM m) θ i ≤ cf (hL m L) θ i ∧ cf (hL m L) θ i ≤ (1 + D ^ 2 / q) * cf (hM m) θ i ∧
    √(hL m L (i + 1)) ≤ √(hM m (i + 1)) ∧
    √(hM m (i + 1)) ≤ (1 + 2 * D / q) * √(hL m L (i + 1)) := by
  obtain ⟨L4, L0⟩ := P.Lpos
  have q0 : 0 < q := by linarith
  have qL : q ≤ L := by rw [← q2, pow_two]; exact le_mul_of_one_le_left q0.le q3
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hLm : ((i + 1 : ℕ) : ℝ) + m < L := by
    have : ((i : ℝ) + 1) ≤ a := by exact_mod_cast hi.trans P.hr
    have : (0 : ℝ) ≤ e := by positivity
    rw [P.eL]; push_cast; linarith
  obtain ⟨u1, u2⟩ := horiz_close (θ := θ) P.hm L0 h0 h1 i (by push_cast at hLm; linarith)
  have R0 := (cf_bounds (h := hM m) h0 (n := i) fun k hk _ =>
    ⟨(hM_bounds P.hm hk).1.le, (hM_bounds P.hm hk).2⟩).1
  set y : ℝ := i + 1 + m with hy
  have y0 : 0 ≤ y := by positivity
  have yq : y ≤ D * q := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, q2]
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ L0.le)
    rw [pow_two]; exact le_mul_of_one_le_left (by linarith) hD
  have z1 : (i : ℝ) * (i + m) ^ 2 / L ^ 2 ≤ D ^ 2 / q := by
    rw [div_le_div_iff₀ (by positivity) q0]
    have a1 : (i : ℝ) * (i + m) ^ 2 ≤ (D * q) * (D * L) := by
      refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
      exact (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans hw
    calc _ ≤ (D * q) * (D * L) * q := mul_le_mul_of_nonneg_right a1 q0.le
      _ = D ^ 2 * L * q ^ 2 := by ring
      _ = _ := by rw [q2]; ring
  have e1 : ((i + 1 : ℕ) : ℝ) + m = y := by rw [hy]; push_cast; ring
  have z0 : 0 ≤ y ^ 2 / L ^ 2 := by positivity
  have z2 : y ^ 2 / L ^ 2 ≤ D / L := by
    rw [div_le_div_iff₀ (by positivity) L0]
    calc _ ≤ D * L * L := mul_le_mul_of_nonneg_right hw L0.le
      _ = _ := by ring
  have z3 : D / L ≤ 1 / 2 := by rw [div_le_iff₀ L0]; linarith
  have z4 : D / L ≤ D / q := div_le_div_of_nonneg_left (by linarith) q0 qL
  obtain ⟨-, b1, -⟩ := P.hb (k := i + 1) (by omega) hi
  obtain ⟨c0, -⟩ := hM_bounds (m := m) P.hm (n := i + 1) (by omega)
  refine ⟨u1, ?_, Real.sqrt_le_sqrt b1, ?_⟩
  · have a1 : 0 ≤ D ^ 2 / q := by positivity
    have a2 := mul_le_mul_of_nonneg_left R0 a1
    linarith
  · have : 0 ≤ 1 + 2 * D / q := by positivity
    rw [← Real.sqrt_sq this, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    unfold hL
    rw [e1, ← mul_assoc]
    refine le_mul_of_one_le_left c0.le ?_
    have x1 : 2 * (y ^ 2 / L ^ 2) ≤ 2 * D / q := by rw [mul_div_assoc]; linarith
    generalize y ^ 2 / L ^ 2 = z at *
    generalize 2 * D / q = w at *
    clear * - z0 z2 z3 x1
    have x2 : 1 + 2 * z ≤ (1 + w) ^ 2 := by nlinarith
    calc (1 : ℝ) ≤ (1 + 2 * z) * (1 - z) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right x2 (by linarith)

/-- The vertical part of a factor in the window. -/
theorem factor_v (P : Par m e K₀ a r L) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {i j : ℕ} (hij : i + j + 1 = r)
    {D C q : ℝ} (hD : 1 ≤ D) (hC : C = 4 * D + 4 * e + 2 * m) (q3 : 1 ≤ q) (q2 : q ^ 2 = L)
    (hw : ((i : ℝ) + 2 + K₀) ^ 2 ≤ D * L) :
    1 - C / q ≤ √(vL ((a + 1 : ℕ) : ℝ) L (j + 1)) ∧ √(vL ((a + 1 : ℕ) : ℝ) L (j + 1)) ≤ 1 ∧
      cf (vL ((a + 1 : ℕ) : ℝ) L) θ j ≤ 1 + 2 * (C / q) := by
  obtain ⟨L4, L0⟩ := P.Lpos
  have q0 : 0 < q := by linarith
  have qL : q ≤ L := by rw [← q2, pow_two]; exact le_mul_of_one_le_left q0.le q3
  have hr' : (r : ℝ) = i + j + 1 := by exact_mod_cast hij.symm
  have hα : ((a + 1 : ℕ) : ℝ) ≤ L := by push_cast; linarith
  have he0 : (0 : ℝ) ≤ e := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hK : (0 : ℝ) ≤ K₀ := by positivity
  have hC1 : 1 ≤ C := by rw [hC]; linarith
  have p1 := P.h1
  have p2 := P.h2
  have w : ∀ k : ℕ, (k : ℝ) = j ∨ (k : ℝ) = j + 1 →
      L ^ 2 - ((a + 1 : ℕ) : ℝ) ^ 2 + (2 * k - ((a + 1 : ℕ) : ℝ)) ^ 2 ≤ C * L := by
    intro k hk
    have t : (2 * (k : ℝ) - ((a + 1 : ℕ) : ℝ)) ^ 2 ≤ (2 * ((i : ℝ) + 2 + K₀)) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;> (push_cast; rcases hk with h | h <;> rw [h] <;> linarith)
    have := P.Lsq
    have e1 : (2 * ((i : ℝ) + 2 + K₀)) ^ 2 = 4 * ((i : ℝ) + 2 + K₀) ^ 2 := by ring
    rw [e1] at t
    have e2 : C * L = 4 * (D * L) + (4 * e + 2 * m) * L := by rw [hC]; ring
    rw [e2]; linarith only [t, this, hw]
  obtain ⟨v0, v1⟩ := P.vb (k := j + 1) (by omega)
  refine ⟨?_, Real.sqrt_le_one.2 v1, ?_⟩
  · have t1 : 1 - vL ((a + 1 : ℕ) : ℝ) L (j + 1) ≤ C / q := by
      rw [vL_eq L0]
      refine (div_le_div_of_nonneg_right (w (j + 1) (Or.inr (by push_cast; ring)))
        (by positivity)).trans ?_
      rw [div_le_div_iff₀ (by positivity) q0]
      calc C * L * q ≤ C * L * L := mul_le_mul_of_nonneg_left qL (by positivity)
        _ = _ := by ring
    have t2 : vL ((a + 1 : ℕ) : ℝ) L (j + 1) ≤ √(vL ((a + 1 : ℕ) : ℝ) L (j + 1)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [pow_two]; exact mul_le_of_le_one_left v0 v1
    linarith only [t1, t2]
  · refine (vert_upper (α := ((a + 1 : ℕ) : ℝ)) (n := a + 1) rfl (by push_cast; linarith) h0 h1 j
      (by have := P.hr; omega)).trans (add_le_add le_rfl ?_)
    have d : profD L ((a + 1 : ℕ) : ℝ) j ≤ C * q := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [profD_sq (by positivity) hα, mul_pow, q2]
      refine (w j (Or.inl rfl)).trans (mul_le_mul_of_nonneg_right ?_ L0.le)
      rw [pow_two]; exact le_mul_of_one_le_left (by linarith) hC1
    rw [← mul_div_assoc, div_le_div_iff₀ L0 q0]
    calc _ ≤ 2 * (C * q) * q := by gcongr
      _ = 2 * C * q ^ 2 := by ring
      _ = _ := by rw [q2]

theorem factor_comb {f f0 S S0 t g x y z C : ℝ} (g1 : 1 ≤ g) (f1 : 1 ≤ f0) (s0 : 0 < S) (u1 : f0 ≤ f)
    (u2 : f ≤ (1 + x) * f0) (s2 : S ≤ S0) (s3 : S0 ≤ (1 + y) * S) (v2 : 1 - C ≤ t) (v3 : t ≤ 1)
    (t0 : 0 ≤ t) (v5 : g ≤ 1 + 2 * C) (C1 : 3 * C ≤ 1) (hx : 0 ≤ x)
    (hz : (1 + x) * (1 + y) ≤ 1 + z) :
    (1 - 3 * C) * (f0 / S0) ≤ f / S * (t / g) ∧ f / S * (t / g) ≤ (1 + z) * (f0 / S0) := by
  have g0 : 0 < g := by linarith
  have f00 : 0 < f0 := by linarith
  have s1 : 0 < S0 := by linarith
  constructor
  · have a1 : 1 - 3 * C ≤ t / g := by
      rw [le_div_iff₀ g0]
      have := mul_le_mul_of_nonneg_left v5 (by linarith : 0 ≤ 1 - 3 * C)
      nlinarith
    have a2 : f0 / S0 ≤ f / S := div_le_div₀ (by linarith) u1 s0 s2
    calc _ ≤ (t / g) * (f0 / S0) := mul_le_mul_of_nonneg_right a1 (by positivity)
      _ ≤ (t / g) * (f / S) := mul_le_mul_of_nonneg_left a2 (div_nonneg t0 g0.le)
      _ = _ := mul_comm _ _
  · have a1 : t / g ≤ 1 := by rw [div_le_one g0]; linarith
    have a3 : f / S ≤ ((1 + x) * (1 + y)) * (f0 / S0) := by
      rw [← mul_div_assoc, div_le_div_iff₀ s0 s1]
      calc f * S0 ≤ ((1 + x) * f0) * ((1 + y) * S) :=
            mul_le_mul u2 s3 s1.le (by positivity)
        _ = _ := by ring
    have a5 : 0 ≤ f / S := div_nonneg (by linarith) s0.le
    calc _ ≤ f / S * 1 := mul_le_mul_of_nonneg_left a1 a5
      _ = f / S := mul_one _
      _ ≤ _ := a3.trans (mul_le_mul_of_nonneg_right hz (by positivity))

/-- One factor in the window `i ≲ √L`. -/
theorem factor (P : Par m e K₀ a r L) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {i j : ℕ} (hij : i + j + 1 = r)
    {D C q : ℝ} (hD : 1 ≤ D) (hC : C = 4 * D + 4 * e + 2 * m) (q2 : q ^ 2 = L) (q1 : 3 * C ≤ q)
    (hw : ((i : ℝ) + 2 + m + K₀) ^ 2 ≤ D * L) :
    (1 - 3 * (C / q)) * (cf (hM m) θ i / √(hM m (i + 1))) ≤ cf (hL m L) θ i / √(hL m L (i + 1)) *
        (√(vL ((a + 1 : ℕ) : ℝ) L (j + 1)) / cf (vL ((a + 1 : ℕ) : ℝ) L) θ j) ∧
    cf (hL m L) θ i / √(hL m L (i + 1)) *
        (√(vL ((a + 1 : ℕ) : ℝ) L (j + 1)) / cf (vL ((a + 1 : ℕ) : ℝ) L) θ j) ≤
      (1 + (D ^ 2 + 2 * D + 2 * D ^ 3) / q) * (cf (hM m) θ i / √(hM m (i + 1))) := by
  have he0 : (0 : ℝ) ≤ e := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hi0 : (0 : ℝ) ≤ i := by positivity
  have hK : (0 : ℝ) ≤ K₀ := by positivity
  have hC4 : 4 * D ≤ C := by rw [hC]; linarith
  have q3 : 1 ≤ q := by linarith
  have q0 : 0 < q := by linarith
  have hL2 : 2 * D ≤ L := by
    rw [← q2, pow_two]
    have := mul_le_mul_of_nonneg_left q3 q0.le
    linarith
  obtain ⟨u1, u2, s2, s3⟩ := P.factor_h h0 h1 (i := i) (by omega) hD q3 q2
    ((pow_le_pow_left₀ (by positivity) (by linarith) 2).trans hw) hL2
  obtain ⟨v2, v3, v5⟩ := P.factor_v h0 h1 hij hD hC q3 q2
    ((pow_le_pow_left₀ (by positivity) (by linarith) 2).trans hw)
  have R0 := (cf_bounds (h := hM m) h0 (n := i) fun k hk _ =>
    ⟨(hM_bounds P.hm hk).1.le, (hM_bounds P.hm hk).2⟩).1
  refine factor_comb (P.vcf h0 (by omega)) R0
    (Real.sqrt_pos.2 (P.hb (k := i + 1) (by omega) (by omega)).1) u1 u2 s2 s3 v2 v3
    (Real.sqrt_nonneg _) v5 ?_ (by positivity) ?_
  · rw [← mul_div_assoc, div_le_one q0]; exact q1
  · have h : 2 * D ^ 3 / (q * q) ≤ 2 * D ^ 3 / q :=
      div_le_div_of_nonneg_left (by positivity) q0 (le_mul_of_one_le_left q0.le q3)
    have e1 : (1 + D ^ 2 / q) * (1 + 2 * D / q) =
      1 + D ^ 2 / q + 2 * D / q + 2 * D ^ 3 / (q * q) := by field_simp; ring
    have e2 : 1 + (D ^ 2 + 2 * D + 2 * D ^ 3) / q = 1 + D ^ 2 / q + 2 * D / q + 2 * D ^ 3 / q := by
      ring
    rw [e1, e2]; linarith only [h]

end Par

end

end SharpSlope

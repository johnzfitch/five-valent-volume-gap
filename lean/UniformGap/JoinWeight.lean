/-
Helper for `Join`: the weight `ω` of the proof of Lemma 4.1 and the dual inequality for the lower multiplier.
-/
import UniformGap.Multiplier
import UniformGap.JoinPair

namespace UniformGap.JoinAux

open FreeRowAux VolumeGap Finset

variable {c : Spins}

/-- Adjacent points of the lattice. -/
def Adj (p q : ℤ × ℤ) : Prop :=
  q = (p.1 + 2, p.2) ∨ q = (p.1 - 2, p.2) ∨ q = (p.1, p.2 + 2) ∨ q = (p.1, p.2 - 2)

/-- The walls at a site. -/
lemma site_walls {p : ℤ × ℤ} (hp : p ∈ c.sites) : c.J ≤ eu p ∧ ed p ≤ c.J ∧ -c.J ≤ ed p := by
  rw [c.row_mem_sites] at hp
  obtain ⟨-, -, h1, h2, h3, -⟩ := hp
  have h1' : (p.1 : ℝ) - p.2 ≤ c.S := by exact_mod_cast h1
  have h2' : (p.2 : ℝ) - p.1 ≤ c.S := by exact_mod_cast h2
  have h3' : (c.S : ℝ) ≤ p.1 + p.2 := by exact_mod_cast h3
  unfold eu ed el ek Spins.J
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma rho_eq (p : ℤ × ℤ) : c.rho p =
    √((eu p - c.J + 1) * (eu p + c.J + 2) * ((ed p + c.J + 1) * (c.J - ed p + 1))) := by
  unfold Spins.rho ex ew eu ed Spins.h; congr 1; ring

lemma J_nonneg : 0 ≤ c.J := by unfold Spins.J; positivity

lemma rho_pos {p : ℤ × ℤ} (hp : p ∈ c.sites) : 0 < c.rho p := by
  obtain ⟨h1, h2, h3⟩ := site_walls hp
  have := J_nonneg (c := c)
  rw [rho_eq]
  exact Real.sqrt_pos.2 (mul_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (by linarith) (by linarith)))

/-- On an edge at most three of the four factors of `ρ²` decrease, each at most by a factor two. -/
lemma rho_adjacent {p q : ℤ × ℤ} (hq : q ∈ c.sites) (hp : p ∈ c.sites) (h : Adj p q) :
    c.rho p ≤ 3 * c.rho q := by
  obtain ⟨h1, h2, h3⟩ := site_walls hq
  obtain ⟨g1, g2, g3⟩ := site_walls hp
  have hJ := J_nonneg (c := c)
  have key : (eu p ≤ eu q + 1) ∧ ((ed p = ed q + 1) ∨ (ed p = ed q - 1)) := by
    unfold eu ed el ek
    rcases h with rfl | rfl | rfl | rfl <;> push_cast <;> refine ⟨by linarith, ?_⟩
    · right; ring
    · left; ring
    · left; ring
    · right; ring
  rw [rho_eq, rho_eq, show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_sqrt ?_
  obtain ⟨hu, hd⟩ := key
  have a1 : (eu p - c.J + 1) * (eu p + c.J + 2) ≤
      (2 * (eu q - c.J + 1)) * (2 * (eu q + c.J + 2)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have a2 : (ed p + c.J + 1) * (c.J - ed p + 1) ≤ 2 * ((ed q + c.J + 1) * (c.J - ed q + 1)) := by
    rcases hd with hd | hd
    · have := mul_le_mul (show ed p + c.J + 1 ≤ 2 * (ed q + c.J + 1) by linarith)
        (show c.J - ed p + 1 ≤ c.J - ed q + 1 by linarith) (by linarith) (by linarith)
      linarith
    · have := mul_le_mul (show ed p + c.J + 1 ≤ ed q + c.J + 1 by linarith)
        (show c.J - ed p + 1 ≤ 2 * (c.J - ed q + 1) by linarith) (by linarith) (by linarith)
      linarith
  have p1 : 0 ≤ (eu q - c.J + 1) * (eu q + c.J + 2) := mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ (ed q + c.J + 1) * (c.J - ed q + 1) := mul_nonneg (by linarith) (by linarith)
  have p3 : 0 ≤ (ed p + c.J + 1) * (c.J - ed p + 1) := mul_nonneg (by linarith) (by linarith)
  have := mul_le_mul a1 a2 p3 (by nlinarith)
  nlinarith [mul_nonneg p1 p2]

/-- `ω_j = D_j⁻² + 2 [-W₊(j)]₊ / B₊`. -/
noncomputable def omg (c : Spins) (j : ℤ × ℤ) : ℝ := 1 / c.Dsq j + 2 * max 0 (-c.WP j) / c.BP

/-- The bound `6 / ρ_i + 2 N_i / B₊` for `ω` at the neighbours of `i`. -/
noncomputable def kap (c : Spins) (i : ℤ × ℤ) : ℝ := 6 / c.rho i + 2 * c.N i / c.BP

lemma Dsq_pos (hS : 1 ≤ c.S) {p : ℤ × ℤ} (hp : p ∈ c.sites) : 0 < c.Dsq p := by
  have h := (diag_bounds c hS hp).2.2.1
  have : (1 : ℝ) ≤ c.S := by exact_mod_cast hS
  unfold Spins.J at h; linarith

lemma omg_pos (hS : 1 ≤ c.S) (hBP : 0 < c.BP) {p : ℤ × ℤ} (hp : p ∈ c.sites) : 0 < omg c p := by
  have := Dsq_pos hS hp
  unfold omg
  have h : 0 ≤ 2 * max 0 (-c.WP p) / c.BP := by positivity
  have : 0 < 1 / c.Dsq p := by positivity
  linarith

lemma N_ge {i j : ℤ × ℤ} (hj : j ∈ c.src) (h : Adj i j) : max 0 (-c.WP j) ≤ c.N i := by
  unfold Spins.N Spins.nbrCost
  rcases h with rfl | rfl | rfl | rfl <;> simp only [hj, ite_true] <;> simp only [le_max_iff, le_refl, true_or, or_true]

lemma N_nonneg (i : ℤ × ℤ) : 0 ≤ c.N i := by
  unfold Spins.N Spins.nbrCost
  refine le_max_of_le_left (le_max_of_le_left ?_)
  simp only
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma omg_le_kap (hS : 1 ≤ c.S) (hBP : 0 < c.BP) {i j : ℤ × ℤ} (hi : i ∈ c.sites) (hj : j ∈ c.src)
    (h : Adj i j) : omg c j ≤ kap c i := by
  have hj' := src_sub hj
  have h1 := (diag_bounds c hS hj').1
  have h2 := rho_adjacent hj' hi h
  have p1 := rho_pos hi
  have p2 := Dsq_pos hS hj'
  unfold omg kap
  refine add_le_add ?_ ?_
  · rw [div_le_div_iff₀ p2 p1]; linarith
  · have := N_ge hj h
    gcongr

lemma linkX_nonneg (p : ℤ × ℤ) : 0 ≤ c.linkX p := Real.sqrt_nonneg _
lemma linkY_nonneg (p : ℤ × ℤ) : 0 ≤ c.linkY p := Real.sqrt_nonneg _

/-- One term of the entrywise bound. -/
lemma term_bound {l w k t f b coef : ℝ} (hl : 0 ≤ l) (hf : f ≠ 0 → w ≤ k ∧ |coef| ≤ t ∧ t ≤ b) :
    w.sqrt * |l * (coef * f)| ≤ l * (b * √k * |f|) := by
  by_cases h : f = 0
  · simp [h]
  obtain ⟨h1, h2, h3⟩ := hf h
  rw [abs_mul, abs_mul, abs_of_nonneg hl]
  have e : √w * |coef| ≤ √k * b :=
    mul_le_mul (Real.sqrt_le_sqrt h1) (h2.trans h3) (abs_nonneg _) (Real.sqrt_nonneg _)
  calc _ = l * |f| * (√w * |coef|) := by ring
    _ ≤ l * |f| * (√k * b) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = _ := by ring

/-- The entrywise bound `|ω^{1/2} V φ| ≤ R (b √κ |φ|)`. -/
lemma mulU_bound (hS : 1 ≤ c.S) (hBP : 0 < c.BP) {α β : ℝ → ℝ} {b φ : ℤ × ℤ → ℝ}
    (hb : ∀ i ∈ c.low, CoeffBound α β i (b i)) (hφ : ∀ p ∉ c.low, φ p = 0) {j : ℤ × ℤ}
    (hj : j ∈ c.src) :
    √(omg c j) * |c.mulU α β φ j| ≤ c.Z (fun i => b i * √(kap c i) * |φ i|) j := by
  have hlow : ∀ i, φ i ≠ 0 → i ∈ c.low := fun i h => by_contra fun h' => h (hφ i h')
  have hsite : ∀ i ∈ c.low, i ∈ c.sites := fun i hi => by
    unfold Spins.low at hi; exact tgt_sub (mem_filter.1 hi).1
  have hom : ∀ i, φ i ≠ 0 → Adj i j → omg c j ≤ kap c i := fun i h hadj =>
    omg_le_kap hS hBP (hsite i (hlow i h)) hj hadj
  have s1 : |α (eu j) + β (ed j)| ≤ |α (eu j)| + |β (ed j)| := abs_add_le _ _
  have s2 : |-(α (eu j) + β (ed j))| ≤ |α (eu j)| + |β (ed j)| := by rw [abs_neg]; exact s1
  have s3 : |β (ed j) - α (eu j)| ≤ |α (eu j)| + |β (ed j)| := by
    rw [add_comm]; exact abs_sub _ _
  have s4 : |α (eu j) - β (ed j)| ≤ |α (eu j)| + |β (ed j)| := abs_sub _ _
  have t1 := term_bound (w := omg c j) (l := c.linkX (j.1 + 2, j.2)) (f := φ (j.1 + 2, j.2))
    (b := b (j.1 + 2, j.2)) (k := kap c (j.1 + 2, j.2)) (linkX_nonneg _) fun h =>
      ⟨hom _ h (Or.inr (Or.inl (by simp))), s1, by
        have := (hb _ (hlow _ h)).2.2.2
        have e1 : eu (j.1 + 2, j.2) - 1 = eu j := by unfold eu el ek; push_cast; ring
        have e2 : ed (j.1 + 2, j.2) - 1 = ed j := by unfold ed el ek; push_cast; ring
        rwa [e1, e2] at this⟩
  have t2 := term_bound (w := omg c j) (l := c.linkX j) (f := φ (j.1 - 2, j.2))
    (b := b (j.1 - 2, j.2)) (k := kap c (j.1 - 2, j.2)) (linkX_nonneg _) fun h =>
      ⟨hom _ h (Or.inl (by simp)), s2, by
        have := (hb _ (hlow _ h)).1
        have e1 : eu (j.1 - 2, j.2) + 1 = eu j := by unfold eu el ek; push_cast; ring
        have e2 : ed (j.1 - 2, j.2) + 1 = ed j := by unfold ed el ek; push_cast; ring
        rwa [e1, e2] at this⟩
  have t3 := term_bound (w := omg c j) (l := c.linkY (j.1, j.2 + 2)) (f := φ (j.1, j.2 + 2))
    (b := b (j.1, j.2 + 2)) (k := kap c (j.1, j.2 + 2)) (linkY_nonneg _) fun h =>
      ⟨hom _ h (Or.inr (Or.inr (Or.inr (by simp)))), s3, by
        have := (hb _ (hlow _ h)).2.2.1
        have e1 : eu (j.1, j.2 + 2) - 1 = eu j := by unfold eu el ek; push_cast; ring
        have e2 : ed (j.1, j.2 + 2) + 1 = ed j := by unfold ed el ek; push_cast; ring
        rwa [e1, e2] at this⟩
  have t4 := term_bound (w := omg c j) (l := c.linkY j) (f := φ (j.1, j.2 - 2))
    (b := b (j.1, j.2 - 2)) (k := kap c (j.1, j.2 - 2)) (linkY_nonneg _) fun h =>
      ⟨hom _ h (Or.inr (Or.inr (Or.inl (by simp)))), s4, by
        have := (hb _ (hlow _ h)).2.1
        have e1 : eu (j.1, j.2 - 2) + 1 = eu j := by unfold eu el ek; push_cast; ring
        have e2 : ed (j.1, j.2 - 2) - 1 = ed j := by unfold ed el ek; push_cast; ring
        rwa [e1, e2] at this⟩
  have e : c.mulU α β φ j =
      c.linkX (j.1 + 2, j.2) * ((α (eu j) + β (ed j)) * φ (j.1 + 2, j.2)) +
      c.linkX j * (-(α (eu j) + β (ed j)) * φ (j.1 - 2, j.2)) +
      c.linkY (j.1, j.2 + 2) * ((β (ed j) - α (eu j)) * φ (j.1, j.2 + 2)) +
      c.linkY j * ((α (eu j) - β (ed j)) * φ (j.1, j.2 - 2)) := by
    unfold Spins.mulU; ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_left
    ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)) (Real.sqrt_nonneg _)).trans ?_
  unfold Spins.Z linkOp
  linarith

/-- **The dual inequality (21)**: `∑ φ² / D² ≤ 64 C ∑ (Z φ)² / ω` for `φ` on `𝒯`. -/
theorem dual_bound (hc : c.Pairing) {C : ℝ} (hC : 1 ≤ C) (hBP : 0 < c.BP) {α β : ℝ → ℝ}
    {b : ℤ × ℤ → ℝ} {Bm : ℝ} (hs : c.TgtSigns α β) (hBm : 0 < Bm)
    (h : ∀ i ∈ c.low, CoeffBound α β i (b i) ∧ 0 < c.W α β i ∧ Bm ≤ c.rho i * c.W α β i ∧
      c.B ^ 2 * b i ^ 2 / c.rho i ≤ C * Bm * c.W α β i ∧
      c.B ^ 2 * b i ^ 2 * c.N i ≤ C * Bm * c.BP * c.W α β i)
    {φ : ℤ × ℤ → ℝ} (hφ : ∀ p ∉ c.low, φ p = 0) :
    ∑ i ∈ c.low, φ i ^ 2 / c.Dsq i ≤ 64 * C * ∑ j ∈ c.src, c.Z φ j ^ 2 / omg c j := by
  have hS := hc.S_pos
  have h2 : Even (c.a₂ + c.a₃) := by
    have := hc.mod₂; exact Nat.even_iff.2 (by omega)
  have hlt : c.low ⊆ c.tgt := by unfold Spins.low; exact filter_subset _ _
  have hls : c.low ⊆ c.sites := hlt.trans tgt_sub
  set E := ∑ i ∈ c.low, c.W α β i * φ i ^ 2 with hE
  set G := ∑ j ∈ c.src, c.Z φ j ^ 2 / omg c j with hG
  set V := ∑ j ∈ c.src, omg c j * c.mulU α β φ j ^ 2 with hV
  have hE0 : 0 ≤ E := sum_nonneg fun i hi => mul_nonneg (h i hi).2.1.le (sq_nonneg _)
  have hG0 : 0 ≤ G := sum_nonneg fun j hj =>
    div_nonneg (sq_nonneg _) (omg_pos hS hBP (src_sub hj)).le
  -- the multiplier identity and Cauchy-Schwarz
  have m1 : E ≤ ∑ q ∈ c.src, c.Z φ q * c.mulU α β φ q := by
    have := multiplier_tgt c hS h2 hs (ψ := φ) fun p hp => hφ p fun hl => hp (by
      unfold Spins.low at hl
      exact ⟨(mem_filter.1 hl).1, (mem_filter.1 hl).2.2⟩)
    refine le_trans (le_of_eq ?_) this
    exact sum_subset hlt fun p _ hp => by rw [hφ p hp]; ring
  have m2 : (∑ q ∈ c.src, c.Z φ q * c.mulU α β φ q) ^ 2 ≤ G * V := by
    have := sum_mul_sq_le_sq_mul_sq c.src (fun q => c.Z φ q / √(omg c q))
      (fun q => √(omg c q) * c.mulU α β φ q)
    have e0 : ∀ q ∈ c.src, 0 < √(omg c q) := fun q hq =>
      Real.sqrt_pos.2 (omg_pos hS hBP (src_sub hq))
    have e1 : ∑ q ∈ c.src, c.Z φ q / √(omg c q) * (√(omg c q) * c.mulU α β φ q) =
        ∑ q ∈ c.src, c.Z φ q * c.mulU α β φ q := sum_congr rfl fun q hq => by
      have := (e0 q hq).ne'; field_simp
    have e2 : ∑ q ∈ c.src, (c.Z φ q / √(omg c q)) ^ 2 = G := sum_congr rfl fun q hq => by
      rw [div_pow, Real.sq_sqrt (omg_pos hS hBP (src_sub hq)).le]
    have e3 : ∑ q ∈ c.src, (√(omg c q) * c.mulU α β φ q) ^ 2 = V := sum_congr rfl fun q hq => by
      rw [mul_pow, Real.sq_sqrt (omg_pos hS hBP (src_sub hq)).le]
    rwa [e1, e2, e3] at this
  -- the cost of the lower multiplier
  have m3 : V ≤ 32 * C * Bm * E := by
    set g : ℤ × ℤ → ℝ := fun i => b i * √(kap c i) * |φ i| with hg
    have hg0 : ∀ p ∉ c.low, g p = 0 := fun p hp => by simp [hg, hφ p hp]
    have hgs : ∀ p ∉ c.sites, g p = 0 := fun p hp => hg0 p fun h => hp (hls h)
    calc V ≤ ∑ j ∈ c.src, c.Z g j ^ 2 := by
          refine sum_le_sum fun j hj => ?_
          have := mulU_bound hS hBP (fun i hi => (h i hi).1) hφ hj
          have h1 := pow_le_pow_left₀ (by positivity) this 2
          rwa [mul_pow, sq_abs, Real.sq_sqrt (omg_pos hS hBP (src_sub hj)).le] at h1
      _ ≤ ∑ j ∈ c.sites, c.Z g j ^ 2 :=
          sum_le_sum_of_subset_of_nonneg src_sub fun _ _ _ => sq_nonneg _
      _ ≤ (2 * c.B) ^ 2 * ∑ p ∈ c.sites, g p ^ 2 := Z_norm_le hc hgs
      _ = ∑ i ∈ c.low, 4 * (c.B ^ 2 * (b i ^ 2 * kap c i)) * φ i ^ 2 := by
          rw [← sum_subset hls fun p _ hp => by rw [hg0 p hp]; ring, mul_sum]
          refine sum_congr rfl fun i hi => ?_
          have : 0 ≤ kap c i := by
            have := rho_pos (hls hi)
            have := N_nonneg (c := c) i
            unfold kap; positivity
          simp only [hg]
          rw [mul_pow, mul_pow (b i * √(kap c i)), mul_pow (b i), Real.sq_sqrt this, sq_abs]; ring
      _ ≤ ∑ i ∈ c.low, 32 * C * Bm * (c.W α β i * φ i ^ 2) := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨-, -, -, h4, h5⟩ := h i hi
          have h5' : c.B ^ 2 * b i ^ 2 * c.N i / c.BP ≤ C * Bm * c.W α β i := by
            rw [div_le_iff₀ hBP]; linarith
          have : c.B ^ 2 * (b i ^ 2 * kap c i) ≤ 8 * (C * Bm * c.W α β i) := by
            have e : c.B ^ 2 * (b i ^ 2 * kap c i) = 6 * (c.B ^ 2 * b i ^ 2 / c.rho i) +
                2 * (c.B ^ 2 * b i ^ 2 * c.N i / c.BP) := by unfold kap; ring
            rw [e]; linarith
          nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (φ i))]
      _ = 32 * C * Bm * E := by rw [mul_sum]
  have m4 : E ≤ 32 * C * Bm * G := by
    have h1 : E ^ 2 ≤ G * (32 * C * Bm * E) :=
      ((pow_le_pow_left₀ hE0 m1 2).trans m2).trans (mul_le_mul_of_nonneg_left m3 hG0)
    rcases hE0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right ?_ h0
      linarith
  calc _ ≤ ∑ i ∈ c.low, 2 / Bm * (c.W α β i * φ i ^ 2) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨-, h2', h3, -, -⟩ := h i hi
        have d1 := (diag_bounds c hS (hls hi)).1
        have d2 := Dsq_pos hS (hls hi)
        have : 1 / c.Dsq i ≤ 2 / Bm * c.W α β i := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ d2 hBm]
          nlinarith [mul_le_mul_of_nonneg_right d1 h2'.le]
        calc _ = 1 / c.Dsq i * φ i ^ 2 := by ring
          _ ≤ 2 / Bm * c.W α β i * φ i ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
          _ = _ := by ring
    _ = 2 / Bm * E := by rw [mul_sum]
    _ ≤ 2 / Bm * (32 * C * Bm * G) := mul_le_mul_of_nonneg_left m4 (by positivity)
    _ = _ := by field_simp; ring

end UniformGap.JoinAux

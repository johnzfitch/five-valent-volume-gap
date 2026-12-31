/-
"A Uniform Volume Gap at Equal Weights", Lemma 2.2 for a pair of colours `(I, O)`: input `I`, output `O`.
-/
import UniformGap.MultiplierExterior
import UniformGap.MultiplierPotential

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-- Two adjacent sites of the lattice. -/
def Adj (q r : ℤ × ℤ) : Prop :=
  (r.1 = q.1 + 2 ∨ r.1 = q.1 - 2) ∧ r.2 = q.2 ∨ r.1 = q.1 ∧ (r.2 = q.2 + 2 ∨ r.2 = q.2 - 2)

lemma sqrt_Dsq_adjacent (hS : 1 ≤ c.S) {q r : ℤ × ℤ} (hq : q ∈ c.sites) (hr : r ∈ c.sites)
    (h : Adj q r) : √(c.Dsq r) ≤ 2 * √(c.Dsq q) := by
  have h1 := diag_adjacent c hS hr hq (by unfold Adj at h; omega)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Dsq_pos hq).le]; linarith

/-- The remainder at one output: the ratio `D_I / D_O` costs a factor `2`. -/
lemma remainder_le (hS : 1 ≤ c.S) {I : Finset (ℤ × ℤ)} (hI : I ⊆ c.sites)
    {ζ : ℤ × ℤ → ℝ} (hζ : ∀ p ∉ I, ζ p = 0) {q : ℤ × ℤ} (hq : q ∈ c.sites) {s t L : ℝ}
    (hL : |s| + |t| ≤ L) :
    |c.mulU' (fun _ => s) (fun _ => t) (fun p => √(c.Dsq p) * ζ p) q| ≤
      2 * L * √(c.Dsq q) * c.Z (fun p => |ζ p|) q := by
  obtain ⟨i, j⟩ := q
  have key : ∀ r, Adj (i, j) r → ∀ l, 0 ≤ l →
      |l * (√(c.Dsq r) * ζ r)| ≤ 2 * √(c.Dsq (i, j)) * (l * |ζ r|) := by
    intro r hr l hl
    by_cases h : r ∈ I
    · have := sqrt_Dsq_adjacent hS hq (hI h) hr
      rw [abs_mul, abs_mul, abs_of_nonneg hl, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc l * (√(c.Dsq r) * |ζ r|) ≤ l * (2 * √(c.Dsq (i, j)) * |ζ r|) := by gcongr
        _ = _ := by ring
    · rw [hζ r h]; simp
  have hA := key (i + 2, j) (by unfold Adj; simp) _ (lx_nonneg (c := c) (i + 2))
  have hB := key (i - 2, j) (by unfold Adj; simp) _ (lx_nonneg (c := c) i)
  have hC := key (i, j + 2) (by unfold Adj; simp) _ (ly_nonneg (c := c) (j + 2))
  have hD := key (i, j - 2) (by unfold Adj; simp) _ (ly_nonneg (c := c) j)
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  simp only [Spins.Z, linkOp, linkX_mk, linkY_mk, Spins.mulU']
  generalize c.lx (i + 2) * (√(c.Dsq (i + 2, j)) * ζ (i + 2, j)) = A at *
  generalize c.lx i * (√(c.Dsq (i - 2, j)) * ζ (i - 2, j)) = B at *
  generalize c.ly (j + 2) * (√(c.Dsq (i, j + 2)) * ζ (i, j + 2)) = C at *
  generalize c.ly j * (√(c.Dsq (i, j - 2)) * ζ (i, j - 2)) = D at *
  have t1 : |A + D - (B + C)| ≤ |A| + |B| + |C| + |D| := by
    linarith [abs_sub (A + D) (B + C), abs_add_le A D, abs_add_le B C]
  have t2 : |A + C - (B + D)| ≤ |A| + |B| + |C| + |D| := by
    linarith [abs_sub (A + C) (B + D), abs_add_le A C, abs_add_le B D]
  calc _ ≤ |s| * |A + D - (B + C)| + |t| * |A + C - (B + D)| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ |s| * (|A| + |B| + |C| + |D|) + |t| * (|A| + |B| + |C| + |D|) := by gcongr
    _ = (|s| + |t|) * (|A| + |B| + |C| + |D|) := by ring
    _ ≤ L * (|A| + |B| + |C| + |D|) := by gcongr
    _ ≤ L * (2 * √(c.Dsq (i, j)) * (c.lx (i + 2) * |ζ (i + 2, j)|) +
          2 * √(c.Dsq (i, j)) * (c.lx i * |ζ (i - 2, j)|) +
          2 * √(c.Dsq (i, j)) * (c.ly (j + 2) * |ζ (i, j + 2)|) +
          2 * √(c.Dsq (i, j)) * (c.ly j * |ζ (i, j - 2)|)) := by gcongr
    _ = _ := by ring

/-- The removed part at one output is a commutator with the potential. -/
lemma commutator_eq {I : Finset (ℤ × ℤ)} {g : ℤ × ℤ → ℝ} {ψ : ℤ × ℤ → ℝ}
    (hψ : ∀ p ∉ I, ψ p = 0) {q : ℤ × ℤ} (hq : 0 < c.gD (ed q))
    (hup : ∀ r ∈ I, r.1 - r.2 = q.1 - q.2 + 2 → g r - g q = 1 / c.gD (ed q))
    (hdn : ∀ r ∈ I, r.1 - r.2 = q.1 - q.2 - 2 → g q - g r = 1 / c.gD (ed q)) :
    c.mulU' (fun _ => c.fU (eu q)) (fun _ => 0) ψ q =
      c.Dsq q * (c.Z (fun p => g p * ψ p) q - g q * c.Z ψ q) := by
  obtain ⟨i, j⟩ := q
  have hd : c.fU (eu (i, j)) = c.Dsq (i, j) * (1 / c.gD (ed (i, j))) := by
    unfold Spins.Dsq; field_simp
  have up : ∀ r, r.1 - r.2 = i - j + 2 →
      c.fU (eu (i, j)) * ψ r = c.Dsq (i, j) * ((g r - g (i, j)) * ψ r) := by
    intro r hr
    by_cases h : r ∈ I
    · rw [hup r h hr, hd]; ring
    · rw [hψ r h]; ring
  have dn : ∀ r, r.1 - r.2 = i - j - 2 →
      c.fU (eu (i, j)) * ψ r = c.Dsq (i, j) * ((g (i, j) - g r) * ψ r) := by
    intro r hr
    by_cases h : r ∈ I
    · rw [hdn r h hr, hd]; ring
    · rw [hψ r h]; ring
  have hA := up (i + 2, j) (by dsimp only; ring)
  have hD := up (i, j - 2) (by dsimp only; ring)
  have hB := dn (i - 2, j) (by dsimp only; ring)
  have hC := dn (i, j + 2) (by dsimp only; ring)
  simp only [Spins.Z, linkOp, linkX_mk, linkY_mk, Spins.mulU']
  linear_combination c.lx (i + 2) * hA + c.ly j * hD - c.lx i * hB - c.ly (j + 2) * hC

/-- **Lemma 2.2** for input `I` and output `O`, from inequality (7) (`hmul`) and a potential `g`. -/
theorem comm_core (hS : 1 ≤ c.S) {α β : ℝ → ℝ} {I O : Finset (ℤ × ℤ)} (hI : I ⊆ c.sites)
    (hO : O ⊆ c.sites) {g : ℤ × ℤ → ℝ} (hg : ∀ p ∈ c.sites, |g p| ≤ Real.pi)
    (hup : ∀ q ∈ O, ∀ r ∈ I, r.1 - r.2 = q.1 - q.2 + 2 → g r - g q = 1 / c.gD (ed q))
    (hdn : ∀ q ∈ O, ∀ r ∈ I, r.1 - r.2 = q.1 - q.2 - 2 → g q - g r = 1 / c.gD (ed q))
    {τ L Λ lam : ℝ} (hL : ∀ q ∈ O, |α (eu q) - τ * c.fU (eu q)| + |β (ed q)| ≤ L)
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ φ : ℤ × ℤ → ℝ, (∀ p ∉ c.sites, φ p = 0) →
      ∑ q ∈ c.sites, c.Z φ q ^ 2 ≤ Λ ^ 2 * ∑ p ∈ c.sites, φ p ^ 2)
    (hlam : 0 < lam) {v e ζ : ℤ × ℤ → ℝ} (hv : ∀ p ∉ I, v p = 0) (he : ∀ p ∉ O, e p = 0)
    (hζ : ∀ p ∉ I, ζ p = 0) (hv1 : ∑ p ∈ I, v p ^ 2 = 1) (he1 : ∑ p ∈ O, e p ^ 2 = 1)
    (hve : ∀ q ∈ O, √(c.Dsq q) * c.Z (fun p => √(c.Dsq p) * v p) q = lam * e q)
    (hev : ∀ p ∈ I, √(c.Dsq p) * c.Z (fun q => √(c.Dsq q) * e q) p = lam * v p)
    (hker : ∀ q ∈ O, c.Z (fun p => √(c.Dsq p) * (ζ p - v p)) q = 0)
    (hmul : ∑ p ∈ I, c.W α β p * (√(c.Dsq p) * ζ p) ^ 2 ≤
      ∑ q ∈ O, c.Z (fun p => √(c.Dsq p) * ζ p) q *
        c.mulU' α β (fun p => √(c.Dsq p) * ζ p) q) :
    ∑ p ∈ I, c.W α β p * (c.Dsq p * ζ p ^ 2) ≤
      (2 * L * Λ * lam + 2 * Real.pi * |τ| * lam ^ 2) * √(∑ p ∈ I, ζ p ^ 2) := by
  have hpi := Real.pi_pos
  -- adjointness of `Z` between the colours
  have adj : ∀ χ : ℤ × ℤ → ℝ, (∀ p ∉ I, χ p = 0) →
      ∑ p ∈ I, χ p * c.Z (fun q => √(c.Dsq q) * e q) p =
        ∑ q ∈ O, √(c.Dsq q) * e q * c.Z χ q := fun χ hχ =>
    (null_symm c (support_finite (A := O) fun q hq => by rw [he q hq, mul_zero])).sum_eq
      (fun q hq => by rw [he q hq]; ring) fun q hq => by rw [hχ q hq, zero_mul]
  have adj' : ∀ χ : ℤ × ℤ → ℝ, (∀ p ∉ I, χ p = 0) →
      ∑ q ∈ O, √(c.Dsq q) * e q * c.Z (fun p => √(c.Dsq p) * χ p) q =
        lam * ∑ p ∈ I, χ p * v p := fun χ hχ => by
    rw [← adj _ fun p hp => by rw [hχ p hp, mul_zero], mul_sum]
    refine sum_congr rfl fun p hp => ?_
    linear_combination χ p * hev p hp
  -- `‖ζ‖ ≥ 1`
  have orth : ∑ p ∈ I, ζ p * v p = 1 := by
    have h := adj' (fun p => ζ p - v p) fun p hp => by rw [hζ p hp, hv p hp, sub_zero]
    rw [sum_eq_zero fun q hq => by rw [hker q hq, mul_zero]] at h
    have h' : ∑ p ∈ I, (ζ p - v p) * v p = 0 :=
      (mul_eq_zero.1 h.symm).resolve_left hlam.ne'
    simp only [sub_mul, sum_sub_distrib, ← sq] at h'
    linarith
  set N := √(∑ p ∈ I, ζ p ^ 2) with hN
  have hN1 : 1 ≤ N := by
    have := Real.sum_mul_le_sqrt_mul_sqrt I ζ v
    rwa [orth, hv1, Real.sqrt_one, mul_one] at this
  -- `Z ψ = λ e / D` on the outputs
  have hZ : ∀ q ∈ O, √(c.Dsq q) * c.Z (fun p => √(c.Dsq p) * ζ p) q = lam * e q := by
    intro q hq
    rw [← hve q hq]
    congr 1
    have := hker q hq
    unfold Spins.Z linkOp at *
    linear_combination this
  -- the outputs one by one
  have point : ∀ q ∈ O, c.Z (fun p => √(c.Dsq p) * ζ p) q *
      c.mulU' α β (fun p => √(c.Dsq p) * ζ p) q ≤
        2 * L * lam * (|e q| * c.Z (fun p => |ζ p|) q) +
          (τ * lam * (√(c.Dsq q) * e q * c.Z (fun p => √(c.Dsq p) * (g p * ζ p)) q) -
            τ * lam ^ 2 * (g q * e q ^ 2)) := by
    intro q hq
    have hD := Dsq_pos (hO hq)
    have hD' := Real.sqrt_pos.2 hD
    have hsq := Real.sq_sqrt hD.le
    have hz := hZ q hq
    have hgD : 0 < c.gD (ed q) := by
      have h1 := fU_pos (hO hq)
      exact pos_of_mul_pos_right hD h1.le
    have hR := remainder_le hS hI hζ (hO hq) (hL q hq)
    have hC := commutator_eq (ψ := fun p => √(c.Dsq p) * ζ p) (fun p hp => by
      rw [hζ p hp, mul_zero]) hgD (hup q hq) (hdn q hq)
    have hgg : c.Z (fun p => √(c.Dsq p) * (g p * ζ p)) q =
        c.Z (fun p => g p * (√(c.Dsq p) * ζ p)) q := by
      congr 1; funext p; ring
    have split : c.mulU' α β (fun p => √(c.Dsq p) * ζ p) q =
        c.mulU' (fun _ => α (eu q) - τ * c.fU (eu q)) (fun _ => β (ed q))
          (fun p => √(c.Dsq p) * ζ p) q +
        τ * c.mulU' (fun _ => c.fU (eu q)) (fun _ => 0) (fun p => √(c.Dsq p) * ζ p) q := by
      unfold Spins.mulU'; ring
    rw [split, hC, hgg]
    generalize c.mulU' (fun _ => α (eu q) - τ * c.fU (eu q)) (fun _ => β (ed q))
          (fun p => √(c.Dsq p) * ζ p) q = R at *
    generalize c.Z (fun p => g p * (√(c.Dsq p) * ζ p)) q = G at *
    generalize c.Z (fun p => √(c.Dsq p) * ζ p) q = z at *
    generalize c.Z (fun p => |ζ p|) q = Y at *
    generalize √(c.Dsq q) = D at *
    have r1 : z * R ≤ 2 * L * lam * (|e q| * Y) := by
      refine le_of_mul_le_mul_left ?_ hD'
      calc D * (z * R) = lam * e q * R := by rw [← hz]; ring
        _ ≤ |lam * e q * R| := le_abs_self _
        _ = lam * |e q| * |R| := by rw [abs_mul, abs_mul, abs_of_pos hlam]
        _ ≤ lam * |e q| * (2 * L * D * Y) := by gcongr
        _ = _ := by ring
    have r2 : z * (τ * (c.Dsq q * (G - g q * z))) =
        τ * lam * (D * e q * G) - τ * lam ^ 2 * (g q * e q ^ 2) := by
      rw [← hsq]
      linear_combination (τ * D * G - τ * g q * (D * z + lam * e q)) * hz
    rw [mul_add, r2]
    linarith
  -- the three sums
  have hL0 : 0 ≤ L := by
    have : O.Nonempty := by
      rw [nonempty_iff_ne_empty]; rintro rfl; simp at he1
    obtain ⟨q, hq⟩ := this
    exact le_trans (by positivity) (hL q hq)
  have S1 : ∑ q ∈ O, |e q| * c.Z (fun p => |ζ p|) q ≤ Λ * N := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt O (fun q => |e q|) (c.Z fun p => |ζ p|)
    simp only [sq_abs, he1, Real.sqrt_one, one_mul] at h1
    refine h1.trans ?_
    have h2 := hΛ (fun p => |ζ p|) fun p hp => by rw [hζ p fun h => hp (hI h), abs_zero]
    simp only [sq_abs] at h2
    have h3 : ∑ q ∈ O, c.Z (fun p => |ζ p|) q ^ 2 ≤ ∑ q ∈ c.sites, c.Z (fun p => |ζ p|) q ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hO fun _ _ _ => sq_nonneg _
    have h4 : ∑ p ∈ I, ζ p ^ 2 = ∑ p ∈ c.sites, ζ p ^ 2 :=
      sum_subset hI fun p _ hp => by rw [hζ p hp]; ring
    rw [hN, h4, ← Real.sqrt_sq hΛ0, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (h3.trans h2)
  have S2 : ∑ q ∈ O, √(c.Dsq q) * e q * c.Z (fun p => √(c.Dsq p) * (g p * ζ p)) q =
      lam * ∑ p ∈ I, g p * ζ p * v p := adj' _ fun p hp => by rw [hζ p hp, mul_zero]
  have S3 : |∑ p ∈ I, g p * ζ p * v p| ≤ Real.pi * N := by
    calc _ ≤ ∑ p ∈ I, |g p * ζ p * v p| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ I, Real.pi * (|ζ p| * |v p|) := sum_le_sum fun p hp => by
          rw [abs_mul, abs_mul, mul_assoc]
          have := hg p (hI hp)
          gcongr
      _ = Real.pi * ∑ p ∈ I, |ζ p| * |v p| := by rw [mul_sum]
      _ ≤ Real.pi * N := by
          have h1 := Real.sum_mul_le_sqrt_mul_sqrt I (fun q => |ζ q|) fun q => |v q|
          simp only [sq_abs, hv1, Real.sqrt_one, mul_one] at h1
          gcongr
  have S4 : |∑ q ∈ O, g q * e q ^ 2| ≤ Real.pi := by
    calc _ ≤ ∑ p ∈ O, |g p * e p ^ 2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ O, Real.pi * e p ^ 2 := sum_le_sum fun p hp => by
          rw [abs_mul, abs_of_nonneg (sq_nonneg (e p))]
          have := hg p (hO hp)
          gcongr
      _ = Real.pi := by rw [← mul_sum, he1, mul_one]
  have hlhs : ∑ p ∈ I, c.W α β p * (c.Dsq p * ζ p ^ 2) =
      ∑ p ∈ I, c.W α β p * (√(c.Dsq p) * ζ p) ^ 2 := sum_congr rfl fun p hp => by
    rw [mul_pow, Real.sq_sqrt (Dsq_pos (hI hp)).le]
  rw [hlhs]
  refine (hmul.trans (sum_le_sum point)).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, S2]
  generalize ∑ p ∈ I, g p * ζ p * v p = X at *
  generalize ∑ q ∈ O, g q * e q ^ 2 = Y at *
  have T1 : 2 * L * lam * ∑ q ∈ O, |e q| * c.Z (fun p => |ζ p|) q ≤ 2 * L * lam * (Λ * N) := by
    gcongr
  have T2 : τ * lam * (lam * X) - τ * lam ^ 2 * Y ≤ |τ| * lam ^ 2 * (2 * Real.pi * N) := by
    have hXY : |X - Y| ≤ 2 * Real.pi * N := by
      have := abs_sub X Y
      nlinarith
    calc _ = τ * (X - Y) * lam ^ 2 := by ring
      _ ≤ |τ * (X - Y)| * lam ^ 2 := by gcongr; exact le_abs_self _
      _ = |τ| * |X - Y| * lam ^ 2 := by rw [abs_mul]
      _ ≤ |τ| * (2 * Real.pi * N) * lam ^ 2 := by gcongr
      _ = _ := by ring
  linarith

/-- The potential of `exists_potential` on the sites, for the outputs with `(u - J) % 2 = ε`. -/
lemma exists_site_potential (h2 : Even (c.a₂ + c.a₃)) (ε : ℕ) {O : Finset (ℤ × ℤ)}
    (hO : O ⊆ c.sites) (hε : ∀ q ∈ O, (q.1 + q.2 - c.S) / 2 % 2 = ε) :
    ∃ g : ℤ × ℤ → ℝ, (∀ p ∈ c.sites, |g p| ≤ Real.pi) ∧
      (∀ q ∈ O, ∀ r : ℤ × ℤ, r.1 - r.2 = q.1 - q.2 + 2 → g r - g q = 1 / c.gD (ed q)) ∧
      ∀ q ∈ O, ∀ r ∈ c.sites, r.1 - r.2 = q.1 - q.2 - 2 → g q - g r = 1 / c.gD (ed q) := by
  obtain ⟨g, hg, hs⟩ := exists_potential c ε
  obtain ⟨k, hk⟩ := h2
  have hlev : ∀ q ∈ O, ((q.1 - q.2 + c.S) / 2).toNat % 2 = ε ∧
      lev c ((q.1 - q.2 + c.S) / 2).toNat = 1 / c.gD (ed q) := by
    intro q hq
    have h1 := sites_iff.1 (hO hq)
    have h3 := hε q hq
    refine ⟨by omega, ?_⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, q.1 - q.2 + c.S = 2 * n :=
      ⟨((q.1 - q.2 + c.S) / 2).toNat, by omega⟩
    rw [hn, show ((2 * n : ℤ) / 2).toNat = n by omega]
    have hn' : (q.1 : ℝ) - q.2 + c.S = 2 * n := by exact_mod_cast hn
    unfold lev
    rw [show (n : ℝ) - c.J = ed q by unfold ed el ek Spins.J; linarith]
  refine ⟨fun p => g ((p.1 - p.2 + c.S) / 2).toNat, fun p hp => ?_, fun q hq r hr => ?_,
    fun q hq r hr hrq => ?_⟩
  · have := sites_iff.1 hp
    exact hg _ (by omega)
  · have h1 := sites_iff.1 (hO hq)
    obtain ⟨h3, h4⟩ := hlev q hq
    rw [← h4, ← (hs _ h3).1]
    dsimp only
    rw [show ((r.1 - r.2 + c.S) / 2).toNat = ((q.1 - q.2 + c.S) / 2).toNat + 1 by omega]
  · have h1 := sites_iff.1 (hO hq)
    have h1' := sites_iff.1 hr
    obtain ⟨h3, h4⟩ := hlev q hq
    rw [← h4, ← (hs _ h3).2 ((r.1 - r.2 + c.S) / 2).toNat (by omega)]

end UniformGap

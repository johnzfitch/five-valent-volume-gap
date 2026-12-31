/-
"A Uniform Volume Gap at Equal Weights", Section 3.2, integral `J`: the lower bound for `Z` on the sources.
-/
import UniformGap.ReductionChain
import UniformGap.Diagonal

namespace UniformGap

open VolumeGap Finset Matrix

variable {c : Spins}

/-- From a bound for `Z` on the sources to a gap of the grid matrix. -/
lemma red_gap_of_src (hS : 1 ≤ c.S) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ f : ℤ × ℤ → ℝ, (∀ p ∉ c.src, f p = 0) →
      t ^ 2 * ∑ p ∈ c.sites, f p ^ 2 ≤ ∑ q ∈ c.sites, c.Z f q ^ 2) :
    GapAtLeast (gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅) (c.J * t) := by
  have hJ : 0 ≤ c.J := by unfold Spins.J; positivity
  set K : Matrix (gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) (gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅) ℝ :=
    fun p q => linkKernel c.linkX c.linkY p q with hK
  have hcol : ∀ i j : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅,
      gridColour c.S i = gridColour c.S j → K i j = 0 := fun p q h => by
    simp only [gridColour, decide_eq_decide] at h
    exact linkKernel_eq_zero_of_colour (c.S : ℤ) (by omega)
  have e : gridMatrix 1 1 c.S c.a₂ c.a₃ c.a₄ c.a₅ =
      diagonal (fun p : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ => √(c.Dsq p)) * K *
        diagonal fun p : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅ => √(c.Dsq p) := by
    ext p q
    rw [scale_apply, gridMatrix_eq_DZD]
    simp only [abs_one, one_mul, hK]
  have hcl : ClassBound K (fun p => gridColour c.S p) (t ^ 2) := by
    intro x hx
    set f : ℤ × ℤ → ℝ := fun q => if h : q ∈ c.sites then x ⟨q, h⟩ else 0 with hf
    have hfs : ∀ p ∉ c.sites, f p = 0 := fun p hp => by simp [hf, hp]
    have hfe : ∀ p : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, f p = x p := fun p => by
      have : (p : ℤ × ℤ) ∈ c.sites := p.2
      simp [hf, this]
    have key := h f fun p hp => by
      by_cases hs : p ∈ c.sites
      · have hc : gridColour c.S p = true := by
          by_contra hc
          exact hp (mem_filter.2 ⟨hs, by simpa using hc⟩)
        rw [← hx ⟨p, hs⟩ hc, ← hfe ⟨p, hs⟩]
      · exact hfs p hs
    have e1 : ∑ p ∈ c.sites, f p ^ 2 = ∑ i, x i ^ 2 := by
      change ∑ p ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, f p ^ 2 = _
      rw [← Finset.sum_coe_sort]
      exact sum_congr rfl fun p _ => by rw [hfe]
    have e2 : ∑ p ∈ c.sites, c.Z f p ^ 2 = ∑ i, (K *ᵥ x) i ^ 2 := by
      change ∑ p ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, c.Z f p ^ 2 = _
      rw [← Finset.sum_coe_sort]
      refine sum_congr rfl fun p _ => ?_
      congr 1
      unfold Spins.Z
      rw [← red_kernel_sum hfs]
      change ∑ r ∈ gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, _ = _
      rw [← Finset.sum_coe_sort]
      exact sum_congr rfl fun q _ => by rw [hfe]
    rwa [e1, e2] at key
  have hD : ∀ p : gridSite c.S c.a₂ c.a₃ c.a₄ c.a₅, c.J ≤ √(c.Dsq p) ^ 2 := fun p => by
    have := (diag_bounds c hS (p := p) p.2).2.2.1
    rwa [Real.sq_sqrt (hJ.trans this)]
  have hsc := ClassBound.scale hcol hJ (sq_nonneg t) (fun p _ => hD p) (fun p _ => hD p) hcl
  rw [← e, show c.J * c.J * t ^ 2 = (c.J * t) ^ 2 by ring] at hsc
  exact gap_of_class gridMatrix_isHermitian (fun p q h => gridMatrix_eq_zero_of_colour p q h) hsc
    (by positivity)

/-- For integral labels no output of a source is lost. -/
lemma red_no_loss {M N M' N' : ℕ} (h : RedPar c.a₂ c.a₃ M N) (h' : RedPar c.a₄ c.a₅ M' N')
    (hS2 : Even c.S) (h2 : Even (c.a₂ + c.a₃)) (h4 : Even (c.a₄ + c.a₅)) {f : ℤ × ℤ → ℝ}
    (hf : ∀ p ∉ c.src, f p = 0) (i : Fin N) (j : Fin N') (hp : redSite M M' i j ∉ c.sites) :
    c.Z f (redSite M M' i j) = 0 := by
  obtain ⟨S', hS'⟩ := hS2
  obtain ⟨r, hr⟩ := h2
  obtain ⟨s, hs⟩ := h4
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have hi := i.2
  have hj := j.2
  have key : ∀ q : ℤ × ℤ, ((q.1 = M + 2 * (i : ℕ) + 2 ∨ q.1 = M + 2 * (i : ℕ) - 2) ∧
      q.2 = M' + 2 * (j : ℕ) ∨ q.1 = M + 2 * (i : ℕ) ∧
      (q.2 = M' + 2 * (j : ℕ) + 2 ∨ q.2 = M' + 2 * (j : ℕ) - 2)) → f q = 0 := fun q hq => by
    refine hf q fun hm => hp ?_
    obtain ⟨hm, hcol⟩ := mem_filter.1 hm
    have hm := mem_gridSite.1 hm
    simp only [gridColour, decide_eq_false_iff_not] at hcol
    refine mem_gridSite.2 ?_
    simp only [redSite]
    omega
  unfold Spins.Z linkOp redSite
  rw [key (_, _) (by dsimp only; omega), key (_, _) (by dsimp only; omega),
    key (_, _) (by dsimp only; omega), key (_, _) (by dsimp only; omega)]
  ring

lemma red_src_sites {f : ℤ × ℤ → ℝ} (hf : ∀ p ∉ c.src, f p = 0) : ∀ p ∉ c.sites, f p = 0 :=
  fun p hp => hf p fun h => hp (mem_filter.1 h).1

/-- Two residues: `‖Z ψ‖ ≥ ‖ψ‖`. -/
lemma red_mixed (hS2 : Even c.S) (h2 : Even (c.a₂ + c.a₃)) (h4 : Even (c.a₄ + c.a₅))
    (h24 : (c.a₂ + c.a₄) % 2 = 1) {f : ℤ × ℤ → ℝ} (hf : ∀ p ∉ c.src, f p = 0) :
    ∑ p ∈ c.sites, f p ^ 2 ≤ ∑ q ∈ c.sites, c.Z f q ^ 2 := by
  obtain ⟨M, N, h⟩ := redPar_exists c.a₂ c.a₃
  obtain ⟨M', N', h'⟩ := redPar_exists c.a₄ c.a₅
  obtain ⟨ψ, e, -, hc⟩ := stark_exists_orthonormal N (m := (M : ℝ) / 2) (by positivity)
  obtain ⟨φ, e', -, hc'⟩ := stark_exists_orthonormal N' (m := (M' : ℝ) / 2) (by positivity)
  obtain ⟨h1, h2'⟩ := red_spectral h h' e e' hc hc' (red_src_sites hf)
  rw [← red_sum_eq h h' (g := fun p => c.Z f p ^ 2) fun i j hij => by
    rw [red_no_loss h h' hS2 h2 h4 hf i j hij]; ring]
  rw [h1, h2']
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  rw [mul_pow]
  refine le_mul_of_one_le_left (sq_nonneg _) ?_
  have ei : starkNode N k + starkNode N' l =
      ((2 * (k : ℕ) + 2 * (l : ℕ) + 2 - N - N' : ℤ) : ℝ) := by
    unfold starkNode; push_cast; ring
  rw [ei]
  have hne : (2 * (k : ℕ) + 2 * (l : ℕ) + 2 - N - N' : ℤ) ≠ 0 := by
    obtain ⟨r, hr⟩ := h2
    obtain ⟨s, hs⟩ := h4
    have := h.sum
    have := h.diff
    have := h'.sum
    have := h'.diff
    omega
  have := Int.one_le_abs hne
  have h3 : (1 : ℤ) ≤ (2 * (k : ℕ) + 2 * (l : ℕ) + 2 - N - N' : ℤ) ^ 2 := by
    rw [← sq_abs]; nlinarith
  exact_mod_cast h3

/-! ### The resonant node -/

/-- `∑_{k ≠ k₀} 1 / (2 (k - k₀))² ≤ 1`. -/
lemma red_sum_inv (N : ℕ) (k₀ : Fin N) :
    ∑ k ∈ univ.erase k₀, (1 / (2 * ((k : ℕ) - (k₀ : ℕ) : ℝ))) ^ 2 ≤ 1 := by
  have one : ∀ n : ℕ, ∑ i ∈ range n, (1 / (2 * ((i : ℝ) + 1))) ^ 2 ≤ 1 / 2 := by
    intro n
    have : ∀ n : ℕ, ∑ i ∈ range (n + 1), (1 / (2 * ((i : ℝ) + 1))) ^ 2 ≤
        1 / 2 - 1 / (4 * ((n : ℝ) + 1)) := by
      intro n
      induction n with
      | zero => norm_num
      | succ n ih =>
        rw [sum_range_succ]
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have : (1 / (2 * (((n + 1 : ℕ) : ℝ) + 1))) ^ 2 ≤
            1 / (4 * ((n : ℝ) + 1)) - 1 / (4 * (((n + 1 : ℕ) : ℝ) + 1)) := by
          push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity), div_pow,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hn hn, mul_nonneg (mul_nonneg hn hn) hn]
        linarith
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ n))
      fun i _ _ => sq_nonneg _).trans ((this n).trans ?_)
    have h2 : 0 ≤ 1 / (4 * ((n : ℝ) + 1)) := by positivity
    linarith
  obtain ⟨k₀, hk₀⟩ := k₀
  obtain ⟨d, rfl⟩ : ∃ d, N = k₀ + 1 + d := ⟨N - (k₀ + 1), by omega⟩
  set g : ℕ → ℝ := fun k => if k = k₀ then 0 else (1 / (2 * ((k : ℝ) - k₀))) ^ 2 with hg
  have e : ∑ k ∈ univ.erase (⟨k₀, hk₀⟩ : Fin (k₀ + 1 + d)),
      (1 / (2 * ((k : ℕ) - k₀ : ℝ))) ^ 2 = ∑ k ∈ range (k₀ + 1 + d), g k := by
    rw [← Fin.sum_univ_eq_sum_range g, ← sum_erase univ (a := (⟨k₀, hk₀⟩ : Fin (k₀ + 1 + d))) (by simp [hg])]
    refine sum_congr rfl fun k hk => ?_
    have : (k : ℕ) ≠ k₀ := fun h => (mem_erase.1 hk).1 (Fin.ext h)
    simp only [hg, this, ite_false]
  dsimp only
  rw [e, sum_range_add, sum_range_succ, ← sum_range_reflect]
  have h1 : ∑ j ∈ range k₀, g (k₀ - 1 - j) ≤ 1 / 2 := by
    refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (one k₀)
    have hj := mem_range.1 hj
    have h1 : ((k₀ - 1 - j : ℕ) : ℝ) = k₀ - 1 - j := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    simp only [hg]
    rw [ite_eq_right (by omega), h1, show 2 * ((k₀ : ℝ) - 1 - j - k₀) = -(2 * ((j : ℝ) + 1)) by ring,
      div_neg, neg_sq]
  have h2 : ∑ j ∈ range d, g (k₀ + 1 + j) ≤ 1 / 2 := by
    refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (one d)
    simp only [hg]
    rw [ite_eq_right (by omega)]
    push_cast
    rw [show 2 * ((k₀ : ℝ) + 1 + j - k₀) = 2 * ((j : ℝ) + 1) by ring]
  have h3 : g k₀ = 0 := by simp [hg]
  linarith

/-- One line of the coefficients: the entries sum to zero with signs, so the resonant one is controlled. -/
lemma red_line {N : ℕ} {s x : Fin N → ℝ} (hs : ∀ k, s k ^ 2 = 1) (h0 : ∑ k, s k * x k = 0) (t : ℤ) :
    4 / 5 * ∑ k, x k ^ 2 ≤ ∑ k : Fin N, (2 * (((k : ℕ) : ℝ) - t) * x k) ^ 2 := by
  have far : ∀ k : Fin N, ((k : ℕ) : ℤ) ≠ t → x k ^ 2 ≤ 1 / 4 * (2 * (((k : ℕ) : ℝ) - t) * x k) ^ 2 := by
    intro k hk
    have h1 := Int.one_le_abs (sub_ne_zero.2 hk)
    have h2 : (1 : ℤ) ≤ (((k : ℕ) : ℤ) - t) ^ 2 := by rw [← sq_abs]; nlinarith
    have h3 : (1 : ℝ) ≤ (((k : ℕ) : ℝ) - t) ^ 2 := by exact_mod_cast h2
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (x k))]
  by_cases hex : ∃ k₀ : Fin N, ((k₀ : ℕ) : ℤ) = t
  · obtain ⟨k₀, rfl⟩ := hex
    simp only [Int.cast_natCast] at far ⊢
    have h1 := red_sum_inv N k₀
    have e0 : s k₀ * x k₀ = -∑ k ∈ univ.erase k₀, s k * x k := by
      rw [← add_sum_erase univ _ (mem_univ k₀)] at h0; linarith
    have h2 : x k₀ ^ 2 ≤ ∑ k ∈ univ.erase k₀, (2 * (((k : ℕ) : ℝ) - (k₀ : ℕ)) * x k) ^ 2 := by
      calc x k₀ ^ 2 = (s k₀ * x k₀) ^ 2 := by rw [mul_pow, hs, one_mul]
        _ = (∑ k ∈ univ.erase k₀, (s k * (1 / (2 * (((k : ℕ) : ℝ) - (k₀ : ℕ))))) *
              (2 * (((k : ℕ) : ℝ) - (k₀ : ℕ)) * x k)) ^ 2 := by
          rw [e0, neg_sq]
          congr 1
          refine sum_congr rfl fun k hk => ?_
          have : ((k : ℕ) : ℝ) - (k₀ : ℕ) ≠ 0 := sub_ne_zero.2 fun h =>
            (mem_erase.1 hk).1 (Fin.ext (by exact_mod_cast h))
          field_simp
        _ ≤ (∑ k ∈ univ.erase k₀, (s k * (1 / (2 * (((k : ℕ) : ℝ) - (k₀ : ℕ))))) ^ 2) *
              ∑ k ∈ univ.erase k₀, (2 * (((k : ℕ) : ℝ) - (k₀ : ℕ)) * x k) ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ _ := by
          simp_rw [mul_pow (s _), hs, one_mul]
          exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) h1
    have h3 : ∑ k ∈ univ.erase k₀, x k ^ 2 ≤
        1 / 4 * ∑ k ∈ univ.erase k₀, (2 * (((k : ℕ) : ℝ) - (k₀ : ℕ)) * x k) ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum fun k hk => far k fun h => (mem_erase.1 hk).1 (Fin.ext (by exact_mod_cast h))
    rw [← add_sum_erase univ _ (mem_univ k₀), ← add_sum_erase univ (fun k : Fin N =>
      (2 * (((k : ℕ) : ℝ) - (k₀ : ℕ)) * x k) ^ 2) (mem_univ k₀)]
    have h4 : 0 ≤ (2 * (((k₀ : ℕ) : ℝ) - (k₀ : ℕ)) * x k₀) ^ 2 := sq_nonneg _
    linarith
  · rw [not_exists] at hex
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    have := far k (hex k)
    have := sq_nonneg (2 * (((k : ℕ) : ℝ) - t) * x k)
    linarith

/-- A repeated spin: `‖ψ‖² ≤ (5/4) ‖Z ψ‖²`. -/
lemma red_repeated (hS2 : Even c.S) (h23 : c.a₂ = c.a₃) (h24 : c.a₂ % 2 = c.a₄ % 2)
    (h45 : c.a₄ % 2 = c.a₅ % 2) {f : ℤ × ℤ → ℝ} (hf : ∀ p ∉ c.src, f p = 0) :
    4 / 5 * ∑ p ∈ c.sites, f p ^ 2 ≤ ∑ q ∈ c.sites, c.Z f q ^ 2 := by
  obtain ⟨M, N, h⟩ := redPar_exists c.a₂ c.a₃
  obtain ⟨M', N', h'⟩ := redPar_exists c.a₄ c.a₅
  have hsum := h.sum
  have hM : M = 0 := by have := h.diff; omega
  subst hM
  have hN := h.pos
  obtain ⟨ψ, e, ho, ⟨w, hw0, hw⟩, -⟩ := stark_eigenbasis hN (m := ((0 : ℕ) : ℝ) / 2) (by positivity)
  obtain ⟨φ, e', -, hc'⟩ := stark_exists_orthonormal N' (m := (M' : ℝ) / 2) (by positivity)
  have hc : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0 := by
    have h1 : (Matrix.of ψ) * (Matrix.of ψ)ᵀ = 1 := by
      ext k l
      rw [Matrix.one_apply, ← ho k l]; rfl
    intro i j
    have h1' : (Matrix.of ψ)ᵀ * (Matrix.of ψ) = 1 := mul_eq_one_comm.1 h1
    have h2 := congrFun (congrFun h1' i) j
    rw [Matrix.one_apply] at h2
    rw [← h2]; rfl
  have hflat : ∀ k, ψ k ⟨0, hN⟩ ^ 2 = w := fun k => by
    rw [hw k]
    have : starkDt N (((0 : ℕ) : ℝ) / 2) k = starkDq N k := by
      unfold starkDt starkDq
      have hk := k.2
      have e1 : ((0 : ℕ) : ℝ) / 2 + 1 + (k : ℕ) = ((k : ℕ) : ℝ) + 1 := by push_cast; ring
      have e2 : ((0 : ℕ) : ℝ) / 2 + N - (k : ℕ) = ((N - 1 - k : ℕ) : ℝ) + 1 := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [e1, e2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
    have h0 : starkDq N k ≠ 0 := by unfold starkDq; positivity
    rw [this, div_self h0, mul_one]
  obtain ⟨h1, h2⟩ := red_spectral h h' e e' hc hc' (red_src_sites hf)
  have he2 : Even (c.a₂ + c.a₃) := ⟨c.a₂, by omega⟩
  have he4 : Even (c.a₄ + c.a₅) := Nat.even_iff.2 (by omega)
  rw [← red_sum_eq h h' (g := fun p => c.Z f p ^ 2) fun i j hij => by
    rw [red_no_loss h h' hS2 he2 he4 hf i j hij]; ring]
  rw [h1, h2, sum_comm, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  obtain ⟨T, hT⟩ : ∃ T : ℤ, (N : ℤ) + N' - 2 - 2 * (l : ℕ) = 2 * T := by
    have := h'.sum
    have := h'.diff
    exact ⟨((N : ℤ) + N' - 2 - 2 * (l : ℕ)) / 2, by omega⟩
  have hT' : (N : ℝ) + N' - 2 - 2 * (l : ℕ) = 2 * T := by exact_mod_cast hT
  have hsw : 0 < √w := Real.sqrt_pos.2 hw0
  have key := red_line (s := fun k => ψ k ⟨0, hN⟩ / √w)
    (x := fun k => redCoef ψ φ (fun i j => f (redSite 0 M' i j)) k l)
    (fun k => by rw [div_pow, hflat, Real.sq_sqrt hw0.le, div_self hw0.ne']) ?_ T
  · refine key.trans (le_of_eq (sum_congr rfl fun k _ => ?_))
    have : starkNode N k + starkNode N' l = 2 * (((k : ℕ) : ℝ) - T) := by
      unfold starkNode; linarith
    rw [this]
  · have h3 : ∀ j : Fin N', ∑ k, ψ k ⟨0, hN⟩ * ∑ i, ψ k i * f (redSite 0 M' i j) = 0 := fun j => by
      have h4 : ∑ k, ψ k ⟨0, hN⟩ * ∑ i, ψ k i * f (redSite 0 M' i j) =
          ∑ i, (∑ k, ψ k ⟨0, hN⟩ * ψ k i) * f (redSite 0 M' i j) := by
        simp_rw [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
      rw [h4]
      simp_rw [hc]
      simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
      refine hf _ fun hm => ?_
      obtain ⟨hm, hcol⟩ := mem_filter.1 hm
      have hm := mem_gridSite.1 hm
      simp only [gridColour, decide_eq_false_iff_not] at hcol
      simp only [redSite] at hm hcol
      omega
    have h5 : ∑ k, ψ k ⟨0, hN⟩ / √w * redCoef ψ φ (fun i j => f (redSite 0 M' i j)) k l =
        (√w)⁻¹ * ∑ j, φ l j * ∑ k, ψ k ⟨0, hN⟩ * ∑ i, ψ k i * f (redSite 0 M' i j) := by
      unfold redCoef
      simp_rw [mul_sum (s := (univ : Finset (Fin N')))]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun k _ => by rw [div_eq_mul_inv]; ring
    rw [h5]
    simp_rw [h3]
    simp

end UniformGap

/-
Helper for Proposition 2.2: vectors on a window of the second chain that are orthogonal to the
eigenvectors of the `K` lowest and the `K` highest nodes.

* `window_eq_zero`: such a vector vanishes when its support lies on `K` consecutive sites of one parity;
* `finrank_windowSpace`: on a window with `w` sites of one parity the space of these vectors has the
  dimension `w - K` (natural subtraction).

The dimension does not depend on the links, only on the nodes. This gives the equality of the two
nullities of Proposition 2.2 for every order of the three spins.
-/
import ThreeSpin.RankChain

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap Polynomial

/-- `⟨i| F(J/2) |0⟩ = 0` for `deg F < i`, for every chain. -/
theorem jacobi_moment {N : ℕ} (hN : 1 ≤ N) {c : ℕ → ℝ} {ψ : Fin N → Fin N → ℝ} {μ : Fin N → ℝ}
    (h1 : ∀ k, jacobi N c *ᵥ ψ k = μ k • ψ k)
    (h3 : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0) (F : ℝ[X]) (i : Fin N)
    (hF : F.natDegree < i) : ∑ k, ψ k ⟨0, hN⟩ * ψ k i * F.eval (μ k / 2) = 0 := by
  have key : ∀ r : ℕ, ∀ i : Fin N, r < i → ∑ k, ψ k ⟨0, hN⟩ * ψ k i * (μ k / 2) ^ r = 0 := by
    intro r
    induction r with
    | zero =>
      intro i hi
      simp only [pow_zero, mul_one]
      rw [h3, ite_eq_right (fun h => by rw [← h] at hi; simp at hi)]
    | succ r ih =>
      intro i hi
      have hs : ∀ k : Fin N, μ k * ψ k i = ∑ j, jacobi N c i j * ψ k j := fun k =>
        (congrFun (h1 k) i).symm
      calc _ = ∑ k : Fin N, ∑ j, 1 / 2 * jacobi N c i j * (ψ k ⟨0, hN⟩ * ψ k j * (μ k / 2) ^ r) := by
            refine sum_congr rfl fun k _ => ?_
            rw [pow_succ]
            calc _ = 1 / 2 * (ψ k ⟨0, hN⟩ * (μ k / 2) ^ r) * (μ k * ψ k i) := by ring
              _ = _ := by rw [hs, mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ = 0 := by
            rw [sum_comm]
            refine sum_eq_zero fun j _ => ?_
            rw [← mul_sum]
            by_cases hj : r < j
            · rw [ih j hj, mul_zero]
            · have : jacobi N c i j = 0 := by
                unfold jacobi
                rw [ite_eq_right (by omega), ite_eq_right (by omega)]
              rw [this]; ring
  simp_rw [eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun r hr => ?_
  have := key r i (by have := mem_range.1 hr; omega)
  calc _ = F.coeff r * ∑ k, ψ k ⟨0, hN⟩ * ψ k i * (μ k / 2) ^ r := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ = 0 := by rw [this, mul_zero]

/-- The polynomial with the roots `± u i`, `i < K`. -/
noncomputable def pairPoly (u : ℕ → ℝ) (K : ℕ) : ℝ[X] :=
  ∏ i ∈ range K, ((X - C (u i)) * (X - C (-u i)))

lemma pairPoly_monic (u : ℕ → ℝ) (K : ℕ) : (pairPoly u K).Monic :=
  monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).mul (monic_X_sub_C _)

lemma pairPoly_natDegree (u : ℕ → ℝ) (K : ℕ) : (pairPoly u K).natDegree = 2 * K := by
  unfold pairPoly
  rw [natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).mul (monic_X_sub_C _)]
  simp only [(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _), natDegree_X_sub_C, sum_const,
    card_range, smul_eq_mul]
  ring

lemma pairPoly_eval (u : ℕ → ℝ) (K : ℕ) (x : ℝ) :
    (pairPoly u K).eval x = ∏ i ∈ range K, (x ^ 2 - u i ^ 2) := by
  unfold pairPoly
  rw [eval_prod]
  exact prod_congr rfl fun i _ => by simp; ring

/-- For `u 0 < u 1 < … < u (K - 1) < 0` a polynomial with the zeros `± u i` is divisible. -/
lemma pairPoly_dvd {u : ℕ → ℝ} {K : ℕ} (hu : ∀ i < K, u i < 0)
    (hinj : ∀ i < K, ∀ j < K, i ≠ j → u i ≠ u j) {q : ℝ[X]}
    (hq : ∀ i < K, q.eval (u i) = 0 ∧ q.eval (-u i) = 0) : pairPoly u K ∣ q := by
  have hcop : ∀ {s t : ℝ}, s ≠ t → IsCoprime (X - C s) (X - C t) := fun h =>
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h).isUnit
  refine Finset.prod_dvd_of_coprime (fun i hi j hj hij => ?_) fun i hi => ?_
  · have hi := mem_range.1 (mem_coe.1 hi)
    have hj := mem_range.1 (mem_coe.1 hj)
    have h1 := hu i hi
    have h2 := hu j hj
    have h3 := hinj i hi j hj hij
    exact ((hcop h3).mul_right (hcop (by linarith))).mul_left
      ((hcop (by linarith)).mul_right (hcop fun h => h3 (neg_injective h)))
  · have hi := mem_range.1 hi
    have h1 := hu i hi
    exact (hcop (by linarith)).mul_dvd (dvd_iff_isRoot.2 (hq i hi).1) (dvd_iff_isRoot.2 (hq i hi).2)

section Window

variable {a : ℕ} {y : ℕ → ℝ} {χ : Fin (a + 1) → Fin (a + 1) → ℝ}

/-- **Uncertainty for a chain.** A vector on `K` consecutive sites of one parity which is orthogonal to
the eigenvectors of the `K` lowest and the `K` highest nodes vanishes. -/
theorem window_eq_zero (hy : ∀ j, 1 ≤ j → j < a + 1 → y j ≠ 0)
    (h1 : ∀ k, jacobi (a + 1) y *ᵥ χ k = starkNode (a + 1) k • χ k)
    (h2 : ∀ k l, χ k ⬝ᵥ χ l = if k = l then 1 else 0)
    (h3 : ∀ i j, ∑ k, χ k i * χ k j = if i = j then 1 else 0) {K j₀ : ℕ} (hK : 2 * K ≤ a + 1)
    {φ : Fin (a + 1) → ℝ} (hs : ∀ j, φ j ≠ 0 → j₀ ≤ (j : ℕ) ∧ (j : ℕ) + 2 ≤ j₀ + 2 * K)
    (hext : ∀ l : Fin (a + 1), ((l : ℕ) < K ∨ a < l + K) → χ l ⬝ᵥ φ = 0) : φ = 0 := by
  obtain ⟨p, hp, hχ⟩ := jacobi_exists_polynomials (by omega : 1 ≤ a + 1) hy
  have hχ : ∀ k (i : Fin (a + 1)), χ k i = χ k 0 * (p i).eval (starkNode (a + 1) k / 2) :=
    fun k i => hχ _ _ (h1 k) i
  have hχ0 : ∀ k, χ k 0 ≠ 0 := fun k => jacobi_eigenvector_zero_ne (by omega) hy (h1 k) fun h => by
    have := h2 k k
    rw [h] at this; simp at this
  suffices hall : ∀ l, χ l ⬝ᵥ φ = 0 from
    funext fun i => by rw [expand_of_complete h3 φ i]; simp [hall]
  set q : ℝ[X] := ∑ j, C (φ j) * p j with hq
  have hqe : ∀ l, χ l ⬝ᵥ φ = χ l 0 * q.eval (starkNode (a + 1) l / 2) := fun l => by
    rw [hq, eval_finsetSum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hχ l j, eval_mul, eval_C]; ring
  set u : ℕ → ℝ := fun i => starkNode (a + 1) i / 2 with hu
  have hun : ∀ i, u i = i - (a : ℝ) / 2 := fun i => by
    simp only [hu, starkNode]; push_cast; ring
  have hq0 : ∀ l : Fin (a + 1), ((l : ℕ) < K ∨ a < l + K) → q.eval (u l) = 0 := fun l hl => by
    have := hext l hl
    rw [hqe] at this
    exact (mul_eq_zero.1 this).resolve_left (hχ0 l)
  have huK : ∀ i < K, u i < 0 := fun i hi => by
    have : (2 : ℝ) * i + 1 ≤ a := by exact_mod_cast (show 2 * i + 1 ≤ a by omega)
    rw [hun]; linarith
  obtain ⟨r, hr⟩ : pairPoly u K ∣ q := by
    refine pairPoly_dvd huK (fun i _ j _ hij h => hij ?_) fun i hi => ⟨hq0 ⟨i, by omega⟩ (Or.inl hi), ?_⟩
    · rw [hun, hun] at h
      exact_mod_cast (by linarith : (i : ℝ) = j)
    · have := hq0 ⟨a - i, by omega⟩ (Or.inr (by dsimp only; omega))
      convert this using 2
      rw [hun, hun, Nat.cast_sub (by omega)]; ring
  by_cases hr0 : r = 0
  · intro l; rw [hqe, hr, hr0, mul_zero, eval_zero, mul_zero]
  by_cases hφ : ∀ j, φ j = 0
  · intro l; simp [dotProduct, hφ]
  push Not at hφ
  obtain ⟨j₁, hj₁⟩ := hφ
  have hK1 : j₀ + 2 ≤ j₀ + 2 * K := by have := hs j₁ hj₁; omega
  have hdq : q.natDegree ≤ j₀ + 2 * K - 2 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    by_cases hj : φ j = 0
    · simp [hj]
    · refine (natDegree_C_mul_le _ _).trans ?_
      rw [(hp j).1]
      have := hs j hj
      omega
  have hdr : r.natDegree + 2 ≤ j₀ := by
    rw [hr, (pairPoly_monic u K).natDegree_mul' hr0, pairPoly_natDegree] at hdq
    omega
  -- the orthogonality of `q` to `r`
  have hsum : ∑ l, (-1 : ℝ) ^ K * (χ l 0 ^ 2 * (pairPoly u K).eval (u l) * r.eval (u l) ^ 2) = 0 := by
    have e : ∀ l, (-1 : ℝ) ^ K * (χ l 0 ^ 2 * (pairPoly u K).eval (u l) * r.eval (u l) ^ 2) =
        ∑ j, (-1 : ℝ) ^ K * φ j * (χ l 0 * χ l j * r.eval (u l)) := fun l => by
      have e1 := hqe l
      rw [hr, eval_mul] at e1
      calc _ = (-1 : ℝ) ^ K * χ l 0 * r.eval (u l) *
            (χ l 0 * ((pairPoly u K).eval (u l) * r.eval (u l))) := by ring
        _ = (-1 : ℝ) ^ K * χ l 0 * r.eval (u l) * ∑ j, χ l j * φ j := by rw [← e1]; rfl
        _ = _ := by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl fun l _ => e l, sum_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← mul_sum]
    by_cases hj : φ j = 0
    · rw [hj]; ring
    · have := jacobi_moment (by omega) h1 h3 r j (by have := hs j hj; omega)
      exact mul_eq_zero_of_right _ this
  have hsign : ∀ l : Fin (a + 1), ¬((l : ℕ) < K ∨ a < l + K) →
      0 < (-1 : ℝ) ^ K * (pairPoly u K).eval (u l) := fun l hl => by
    rw [pairPoly_eval, ← card_range K, ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_pos fun i hi => ?_
    have hi := mem_range.1 hi
    have h4 : (i : ℝ) + 1 ≤ l := by exact_mod_cast (show i + 1 ≤ (l : ℕ) by omega)
    have h5 : (l : ℝ) + i + 1 ≤ a := by exact_mod_cast (show (l : ℕ) + i + 1 ≤ a by omega)
    rw [hun, hun]
    nlinarith [mul_pos (show (0 : ℝ) < l - i by linarith) (show (0 : ℝ) < a - l - i by linarith)]
  intro l
  by_cases hl : (l : ℕ) < K ∨ a < l + K
  · exact hext l hl
  have hnn : ∀ l ∈ (univ : Finset (Fin (a + 1))),
      0 ≤ (-1 : ℝ) ^ K * (χ l 0 ^ 2 * (pairPoly u K).eval (u l) * r.eval (u l) ^ 2) := fun l _ => by
    by_cases hl : (l : ℕ) < K ∨ a < l + K
    · have : (pairPoly u K).eval (u l) * r.eval (u l) = 0 := by rw [← eval_mul, ← hr]; exact hq0 l hl
      exact le_of_eq (by linear_combination -((-1 : ℝ) ^ K * χ l 0 ^ 2 * r.eval (u l)) * this)
    · have := mul_nonneg (mul_nonneg (hsign l hl).le (sq_nonneg (χ l 0))) (sq_nonneg (r.eval (u l)))
      linarith
  have h0 := (sum_eq_zero_iff_of_nonneg hnn).1 hsum l (mem_univ l)
  have hrl : r.eval (u l) = 0 := by
    have e : ((-1 : ℝ) ^ K * (pairPoly u K).eval (u l) * χ l 0 ^ 2) * r.eval (u l) ^ 2 = 0 := by
      linear_combination h0
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 e).resolve_left (mul_pos (hsign l hl) (by have := hχ0 l; positivity)).ne')
  rw [hqe, hr, eval_mul]
  change χ l 0 * (_ * r.eval (u l)) = 0
  rw [hrl]; ring

/-- The vectors on the window `F` orthogonal to the eigenvectors of the `K` lowest and the `K`
highest nodes. -/
def windowSpace (χ : Fin (a + 1) → Fin (a + 1) → ℝ) (F : Finset ℕ) (K : ℕ) :
    Submodule ℝ (Fin (a + 1) → ℝ) where
  carrier := {φ | (∀ j : Fin (a + 1), (j : ℕ) ∉ F → φ j = 0) ∧
    ∀ l : Fin (a + 1), ((l : ℕ) < K ∨ a < l + K) → χ l ⬝ᵥ φ = 0}
  add_mem' := fun h h' => ⟨fun j hj => by simp [h.1 j hj, h'.1 j hj],
    fun l hl => by rw [dotProduct_add, h.2 l hl, h'.2 l hl, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => dotProduct_zero _⟩
  smul_mem' := fun c φ h => ⟨fun j hj => by simp [h.1 j hj],
    fun l hl => by rw [dotProduct_smul, h.2 l hl, smul_zero]⟩

/-- **The dimension of the window space.** -/
theorem finrank_windowSpace (hy : ∀ j, 1 ≤ j → j < a + 1 → y j ≠ 0)
    (h1 : ∀ k, jacobi (a + 1) y *ᵥ χ k = starkNode (a + 1) k • χ k)
    (h2 : ∀ k l, χ k ⬝ᵥ χ l = if k = l then 1 else 0)
    (h3 : ∀ i j, ∑ k, χ k i * χ k j = if i = j then 1 else 0) {K : ℕ} (hK : 2 * K ≤ a + 1)
    {F : Finset ℕ} {lo hi ρ : ℤ}
    (hF : ∀ j : ℕ, j ∈ F ↔ j < a + 1 ∧ lo ≤ j ∧ (j : ℤ) ≤ hi ∧ (j : ℤ) % 2 = ρ) :
    Module.finrank ℝ (windowSpace χ F K) = F.card - K := by
  refine le_antisymm ?_ ?_
  · -- the restriction to the sites beyond the first `K`
    obtain ⟨j₀, hj₀, hj₀F⟩ : ∃ j₀, (∀ j ∈ F, j₀ ≤ j) ∧ (F.Nonempty → j₀ ∈ F) := by
      by_cases h : F.Nonempty
      · exact ⟨F.min' h, fun j hj => F.min'_le j hj, fun _ => F.min'_mem h⟩
      · exact ⟨0, fun _ _ => Nat.zero_le _, fun h' => absurd h' h⟩
    set F' := F.filter fun j => j₀ + 2 * K ≤ j with hF'
    have hlt : ∀ j : F', (j : ℕ) < a + 1 := fun j => ((hF j).1 (mem_filter.1 j.2).1).1
    let R : windowSpace χ F K →ₗ[ℝ] (F' → ℝ) :=
      { toFun := fun φ j => φ.1 ⟨j, hlt j⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hR : Function.Injective R := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨φ, hφ1, hφ2⟩ h
      refine Subtype.ext (window_eq_zero hy h1 h2 h3 hK (j₀ := j₀) (fun j hj => ?_) hφ2)
      have hjF : (j : ℕ) ∈ F := by by_contra hn; exact hj (hφ1 j hn)
      have hjF' : (j : ℕ) ∉ F' := fun hn => hj (congrFun h ⟨j, hn⟩)
      have e1 := hj₀ j hjF
      have e2 := (hF _).1 hjF
      have e3 := (hF _).1 (hj₀F ⟨j, hjF⟩)
      have e4 : ¬(j₀ + 2 * K ≤ (j : ℕ)) := fun hn => hjF' (mem_filter.2 ⟨hjF, hn⟩)
      omega
    have hle := LinearMap.finrank_le_finrank_of_injective hR
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    refine hle.trans ?_
    rcases F'.eq_empty_or_nonempty with h0 | ⟨j, hj⟩
    · rw [h0]; simp
    · have hj' := mem_filter.1 hj
      have e2 := (hF _).1 hj'.1
      have e3 := (hF _).1 (hj₀F ⟨j, hj'.1⟩)
      have hsub : (range K).image (fun i => j₀ + 2 * i) ∪ F' ⊆ F := by
        intro x hx
        rcases mem_union.1 hx with hx | hx
        · obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
          have := mem_range.1 hi
          rw [hF]; push_cast; omega
        · exact (mem_filter.1 hx).1
      have hdis : Disjoint ((range K).image fun i => j₀ + 2 * i) F' := by
        rw [disjoint_left]
        rintro x hx hx'
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
        have := mem_range.1 hi
        have := (mem_filter.1 hx').2
        omega
      have hc := card_le_card hsub
      rw [card_union_of_disjoint hdis, card_image_of_injective _ fun i i' h => by
        simpa using h, card_range] at hc
      omega
  · obtain ⟨p, hp, hχ⟩ := jacobi_exists_polynomials (by omega : 1 ≤ a + 1) hy
    have hχ : ∀ k (i : Fin (a + 1)), χ k i = χ k 0 * (p i).eval (starkNode (a + 1) k / 2) :=
      fun k i => hχ _ _ (h1 k) i
    have hχ0 : ∀ k, χ k 0 ≠ 0 := fun k => jacobi_eigenvector_zero_ne (by omega) hy (h1 k) fun h => by
      have := h2 k k
      rw [h] at this; simp at this
    let E : (F → ℝ) →ₗ[ℝ] (Fin (a + 1) → ℝ) :=
      { toFun := fun φ j => if h : (j : ℕ) ∈ F then φ ⟨j, h⟩ else 0
        map_add' := fun φ φ' => by ext j; by_cases h : (j : ℕ) ∈ F <;> simp [h]
        map_smul' := fun c φ => by ext j; by_cases h : (j : ℕ) ∈ F <;> simp [h] }
    let Λ : (F → ℝ) →ₗ[ℝ] (Fin K → ℝ) :=
      { toFun := fun φ l => χ ⟨l, by omega⟩ ⬝ᵥ E φ
        map_add' := fun φ φ' => by ext l; rw [map_add, dotProduct_add]; rfl
        map_smul' := fun c φ => by ext l; rw [map_smul, dotProduct_smul]; rfl }
    have hmem : ∀ φ : LinearMap.ker Λ, E φ.1 ∈ windowSpace χ F K := by
      rintro ⟨φ, hφ⟩
      have hΛ : ∀ l : Fin K, χ ⟨l, by omega⟩ ⬝ᵥ E φ = 0 := fun l => congrFun (LinearMap.mem_ker.1 hφ) l
      have hE : ∀ j : Fin (a + 1), (j : ℕ) ∉ F → E φ j = 0 := fun j hj => dite_eq_right hj
      refine ⟨hE, fun l hl => ?_⟩
      by_cases hlK : (l : ℕ) < K
      · exact hΛ ⟨l, hlK⟩
      have hl' : a < l + K := hl.resolve_left hlK
      set l' : Fin (a + 1) := ⟨a - l, by omega⟩ with hl'd
      have hz : χ l' ⬝ᵥ E φ = 0 := hΛ ⟨a - l, by omega⟩
      have hnode : starkNode (a + 1) l = -starkNode (a + 1) l' := by
        have := starkNode_rev l.2
        rw [Nat.add_sub_cancel] at this
        rw [hl'd]; dsimp only; rw [this, neg_neg]
      have e : ∀ j, χ l j * E φ j = (-1) ^ ρ.toNat * (χ l 0 / χ l' 0) * (χ l' j * E φ j) := fun j => by
        by_cases hj : (j : ℕ) ∈ F
        · have hpj := congrArg (fun q => q.eval (starkNode (a + 1) l' / 2)) (hp j).2
          simp only [eval_comp, eval_neg, eval_X, eval_mul, eval_pow, eval_one] at hpj
          have hpar : (-1 : ℝ) ^ (j : ℕ) = (-1) ^ ρ.toNat := by
            have := (hF _).1 hj
            rw [neg_one_pow_eq_pow_mod_two, show (j : ℕ) % 2 = ρ.toNat by omega]
          rw [hχ l j, hχ l' j, hnode, neg_div, hpj, hpar]
          have := hχ0 l'
          field_simp
        · rw [hE j hj]; ring
      rw [dotProduct, sum_congr rfl fun j _ => e j, ← mul_sum]
      exact mul_eq_zero_of_right _ hz
    let I : LinearMap.ker Λ →ₗ[ℝ] windowSpace χ F K :=
      LinearMap.codRestrict _ (E.comp (LinearMap.ker Λ).subtype) hmem
    have hI : Function.Injective I := by
      rintro ⟨φ, hφ⟩ ⟨φ', hφ'⟩ h
      have h := congrArg Subtype.val h
      refine Subtype.ext (funext fun j => ?_)
      have : E φ ⟨j, ((hF _).1 j.2).1⟩ = E φ' ⟨j, ((hF _).1 j.2).1⟩ := congrFun h _
      have e : ∀ φ : F → ℝ, E φ ⟨j, ((hF _).1 j.2).1⟩ = φ j := fun φ => dite_eq_left j.2
      rwa [e, e] at this
    have hle := LinearMap.finrank_le_finrank_of_injective hI
    have hrn := LinearMap.finrank_range_add_finrank_ker Λ
    have hr := (LinearMap.range Λ).finrank_le
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hr
    omega

end Window

end ThreeSpin

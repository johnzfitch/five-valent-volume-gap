/-
Appendix H: "`q = 8 ×` the singular values of `𝖪`", for the smallest one: `8 s_min(𝖪)` is the smallest modulus of an
eigenvalue of `A = -8i(X - Y)` on the invariant space.
-/
import VolumeGap.AppHLadder
import VolumeGap.SixMain

namespace VolumeGap.AppH

open Matrix Finset

variable {n : ℕ} {e : SixSite → SpinIndex (sixSp n) → ℂ} {s : Signs}

/-- The signs `s` belong to the basis `e`: `X = i X_r` and `Y = i Y_r`. -/
def Represents (n : ℕ) (e : SixSite → SpinIndex (sixSp n) → ℂ) (s : Signs) : Prop :=
  (∀ p q : Site n, sixBr e (opX n) p.1 q.1 = Complex.I * (ladX n s p q : ℂ)) ∧
    ∀ p q : Site n, sixBr e (opY n) p.1 q.1 = Complex.I * (ladY n s p q : ℂ)

lemma expand_site (h : IsSixBasis n e) {φ : SpinIndex (sixSp n) → ℂ}
    (hφ : ∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ φ = 0) : φ = ∑ p : Site n, (star (e p.1) ⬝ᵥ φ) • e p.1 := by
  have h1 : ∑ p ∈ (sixBox n).filter (SixValid n), (star (e p) ⬝ᵥ φ) • e p =
      ∑ p : Site n, (star (e p.1) ⬝ᵥ φ) • e p.1 :=
    Finset.sum_subtype _ (fun _ => ⟨fun h => (mem_filter.1 h).2,
      fun h => mem_filter.2 ⟨IsSixBasis.mem_box h, h⟩⟩) _
  rw [← h1]
  refine (h.complete φ hφ).trans (sum_subset (filter_subset _ _) fun p hp hp' => ?_).symm
  rw [h.invalid p fun hv => hp' (mem_filter.2 ⟨hp, hv⟩), smul_zero]

lemma orth_site (h : IsSixBasis n e) (z : Site n → ℂ) (p : Site n) :
    star (e p.1) ⬝ᵥ (∑ q : Site n, z q • e q.1) = z p := by
  rw [dotProduct_sum, sum_eq_single p]
  · rw [dotProduct_smul, h.orth]; simp [p.2]
  · intro q _ hq
    rw [dotProduct_smul, h.orth, ite_eq_right fun h' => hq (Subtype.ext h'.1).symm, smul_zero]
  · exact fun h' => absurd (mem_univ _) h'

/-- The matrix of `A` in the basis `e` is `8 𝖪`. -/
theorem sixA_coeff (h : IsSixBasis n e) (hs : Represents n e s) {φ : SpinIndex (sixSp n) → ℂ}
    (hφ : ∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ φ = 0) (p : Site n) :
    star (e p.1) ⬝ᵥ (sixA n *ᵥ φ) = 8 * ∑ q : Site n, (ladK n s p q : ℂ) * (star (e q.1) ⬝ᵥ φ) := by
  have h1 : star (e p.1) ⬝ᵥ (sixA n *ᵥ φ) =
      star (e p.1) ⬝ᵥ (sixA n *ᵥ ∑ q : Site n, (star (e q.1) ⬝ᵥ φ) • e q.1) := by rw [← expand_site h hφ]
  rw [h1, mulVec_sum, dotProduct_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have h2 : star (e p.1) ⬝ᵥ (sixA n *ᵥ e q.1) = 8 * (ladK n s p q : ℂ) := by
    rw [sixA_eq, smul_mulVec, dotProduct_smul, sub_mulVec, dotProduct_sub]
    change (-8 * Complex.I) • (sixBr e (opX n) p.1 q.1 - sixBr e (opY n) p.1 q.1) = _
    rw [hs.1, hs.2, ladK, Matrix.sub_apply, smul_eq_mul]
    push_cast
    linear_combination -8 * ((ladX n s p q : ℂ) - ladY n s p q) * Complex.I_mul_I
  rw [mulVec_smul, dotProduct_smul, h2, smul_eq_mul]; ring

theorem ladK_anti (s : Signs) : (ladK n s)ᵀ = -ladK n s := by
  rw [ladK, transpose_sub, ladX_anti, ladY_anti]; abel

/-- `(true, 0, true)` is a site. -/
instance : Nonempty (Site n) := ⟨⟨(true, 0, true), Nat.zero_le n, by simp⟩⟩

/-- `8 s_min(𝖪)` is the smallest modulus of an eigenvalue of `A` on the invariant space. -/
theorem smin_spectrum (h : IsSixBasis n e) (hs : Represents n e s) :
    (∀ μ, IsInvEigenvalue (sixSp n) (sixA n) μ → 8 * smin (ladK n s) ≤ ‖μ‖) ∧
      ∃ μ, IsInvEigenvalue (sixSp n) (sixA n) μ ∧ ‖μ‖ = 8 * smin (ladK n s) := by
  set K := ladK n s with hK
  set σ := smin K with hσ
  have hσ0 : 0 ≤ σ := smin_nonneg _
  constructor
  · rintro μ ⟨ψ, hψ, hψ0, hμ⟩
    have hφ := six_mem.1 hψ
    set φ := WithLp.ofLp ψ with hφd
    have hμ' : sixA n *ᵥ φ = μ • φ := congrArg WithLp.ofLp hμ
    set c : Site n → ℂ := fun p => star (e p.1) ⬝ᵥ φ with hc
    have hc0 : ∃ p, c p ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hψ0 ((WithLp.ofLp_eq_zero 2).1 ?_)
      rw [← hφd, expand_site h hφ]
      exact sum_eq_zero fun p _ => by rw [show star (e p.1) ⬝ᵥ φ = 0 from hcon p, zero_smul]
    have eq : ∀ p, μ * c p = 8 * ∑ q, (K p q : ℂ) * c q := fun p => by
      rw [← sixA_coeff h hs hφ p, hμ', dotProduct_smul, smul_eq_mul]
    set u : Site n → ℝ := fun p => (c p).re with hu
    set w : Site n → ℝ := fun p => (c p).im with hw
    have split : ∀ p, ∑ q, (K p q : ℂ) * c q = ((K *ᵥ u) p : ℂ) + ((K *ᵥ w) p : ℂ) * Complex.I := by
      intro p
      simp only [mulVec, dotProduct]
      push_cast
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      conv_lhs => rw [← Complex.re_add_im (c q)]
      ring
    have nsq : ∀ a b : ℝ, ‖(a : ℂ) + b * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have csq : ∀ p, ‖c p‖ ^ 2 = u p ^ 2 + w p ^ 2 := fun p => by
      rw [← nsq, Complex.re_add_im]
    have tot : ‖μ‖ ^ 2 * (vnorm u ^ 2 + vnorm w ^ 2) = 64 * (vnorm (K *ᵥ u) ^ 2 + vnorm (K *ᵥ w) ^ 2) := by
      simp only [vnorm_sq]
      rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [← csq, ← nsq, ← split, ← mul_pow, ← norm_mul, eq, norm_mul, mul_pow]; norm_num
    have hpos : 0 < vnorm u ^ 2 + vnorm w ^ 2 := by
      obtain ⟨p, hp⟩ := hc0
      have h1 : 0 < ‖c p‖ ^ 2 := by have := norm_pos_iff.2 hp; positivity
      rw [csq] at h1
      have h2 := abs_le_vnorm u p
      have h3 := abs_le_vnorm w p
      have h4 : u p ^ 2 ≤ vnorm u ^ 2 := by rw [← sq_abs]; gcongr
      have h5 : w p ^ 2 ≤ vnorm w ^ 2 := by rw [← sq_abs]; gcongr
      linarith
    have l1 : (σ * vnorm u) ^ 2 ≤ vnorm (K *ᵥ u) ^ 2 := by
      have := smin_le K u; have := mul_nonneg hσ0 (vnorm_nonneg u); gcongr
    have l2 : (σ * vnorm w) ^ 2 ≤ vnorm (K *ᵥ w) ^ 2 := by
      have := smin_le K w; have := mul_nonneg hσ0 (vnorm_nonneg w); gcongr
    refine le_of_sq_le_sq ?_ (norm_nonneg μ)
    refine le_of_mul_le_mul_right ?_ hpos
    rw [tot]; nlinarith
  · obtain ⟨x, hx1, hx⟩ := exists_smin K
    rw [ladK_anti, neg_mul, neg_mulVec, ← mulVec_mulVec] at hx
    have hKK : ∀ p, (K *ᵥ (K *ᵥ x)) p = -(σ ^ 2 * x p) := fun p => by
      have := congrFun hx p
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    have hx0 : ∃ p, x p ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [show x = 0 from funext hcon] at hx1
      simp [vnorm] at hx1
    -- a complex eigenvector of `K` for `±iσ`
    obtain ⟨z, hz0, hz⟩ : ∃ z : Site n → ℂ, (∃ p, z p ≠ 0) ∧
        ∀ p, ∑ q, (K p q : ℂ) * z q = (σ * Complex.I) * z p := by
      have hsum : ∀ (p) (y : Site n → ℝ), ∑ q, (K p q : ℂ) * (y q : ℂ) = ((K *ᵥ y) p : ℂ) := fun p y => by
        simp only [mulVec, dotProduct]; push_cast; rfl
      by_cases hc : ∀ p, ((K *ᵥ x) p : ℂ) + σ * Complex.I * x p = 0
      · have h1 : ∀ p, σ * x p = 0 := fun p => by
          have := congrArg Complex.im (hc p); simpa using this
        have h2 : ∀ p, (K *ᵥ x) p = 0 := fun p => by
          have := congrArg Complex.re (hc p); simpa using this
        obtain ⟨p, hp⟩ := hx0
        have hσz : σ = 0 := (mul_eq_zero.1 (h1 p)).resolve_right hp
        refine ⟨fun p => x p, ⟨p, Complex.ofReal_ne_zero.2 hp⟩, fun p => ?_⟩
        rw [hsum, h2, hσz]; simp
      · push Not at hc
        refine ⟨fun p => ((K *ᵥ x) p : ℂ) + σ * Complex.I * x p, hc, fun p => ?_⟩
        have : ∑ q, (K p q : ℂ) * (((K *ᵥ x) q : ℂ) + σ * Complex.I * x q) =
            ∑ q, (K p q : ℂ) * ((K *ᵥ x) q : ℂ) + σ * Complex.I * ∑ q, (K p q : ℂ) * (x q : ℂ) := by
          rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun q _ => by ring
        rw [this, hsum, hsum, hKK]
        push_cast
        linear_combination -(σ : ℂ) ^ 2 * x p * Complex.I_mul_I
    set φ : SpinIndex (sixSp n) → ℂ := ∑ q : Site n, z q • e q.1 with hφ
    have hinv : ∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ φ = 0 := fun k => by
      rw [hφ, mulVec_sum]; exact sum_eq_zero fun q _ => by rw [mulVec_smul, h.inv, smul_zero]
    have hco : ∀ p : Site n, star (e p.1) ⬝ᵥ φ = z p := orth_site h z
    have hAinv : ∀ k, (∑ I, spinOn (sixSp n) I k) *ᵥ (sixA n *ᵥ φ) = 0 := fun k => by
      rw [sixA_eq, smul_mulVec, mulVec_smul, (scalarXY (n := n)).mulVec hinv k, smul_zero]
    refine ⟨8 * (σ * Complex.I), ⟨WithLp.toLp 2 φ, six_mem.2 hinv, fun h0 => ?_, ?_⟩, ?_⟩
    · obtain ⟨p, hp⟩ := hz0
      refine hp ?_
      rw [← hco p, show φ = 0 from (WithLp.toLp_eq_zero 2).1 h0, dotProduct_zero]
    · refine congrArg (WithLp.toLp 2) (?_ : sixA n *ᵥ φ = (8 * (σ * Complex.I)) • φ)
      rw [expand_site h hAinv, hφ, smul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [← hφ, sixA_coeff h hs hinv p, smul_smul]
      simp only [hco]
      rw [hz]; congr 1; ring
    · rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hσ0]; norm_num

/-- There are `2n` sites in the row `c₋` and `2n + 2` in the row `c₊`. -/
theorem card_rows : Fintype.card {p : Site n // p.1.1 = false} = 2 * n ∧
    Fintype.card {p : Site n // p.1.1 = true} = 2 * n + 2 := by
  constructor
  · rw [← Fintype.card_fin (2 * n)]
    refine Fintype.card_congr
      { toFun := fun p => ⟨if p.1.1.2.2 then 2 * p.1.1.2.1 + 1 else 2 * p.1.1.2.1 - 2, ?_⟩
        invFun := fun k => ⟨⟨(false, if (k : ℕ) % 2 = 1 then (k : ℕ) / 2 else (k : ℕ) / 2 + 1, decide ((k : ℕ) % 2 = 1)),
          ?_⟩, rfl⟩
        left_inv := ?_
        right_inv := ?_ }
    · obtain ⟨⟨⟨ρ, i, σ⟩, h1, h2⟩, h3⟩ := p
      dsimp only at h1 h2 h3 ⊢
      have := h2 h3
      cases σ <;> simp at this ⊢ <;> omega
    · have := k.2
      refine ⟨?_, fun _ => ⟨fun h => ?_, fun h => ?_⟩⟩ <;> dsimp only at * <;> split_ifs at * <;> simp_all <;> omega
    · rintro ⟨⟨⟨ρ, i, σ⟩, h1, h2⟩, h3⟩
      dsimp only at h1 h2 h3
      have := h2 h3
      subst h3
      apply Subtype.ext; apply Subtype.ext
      cases σ
      · have h4 : 1 ≤ i := by simpa using this
        have h5 : (2 * i - 2) % 2 = 0 := by omega
        have h6 : (2 * i - 2) / 2 + 1 = i := by omega
        simp [h5, h6]
      · have h5 : (2 * i + 1) % 2 = 1 := by omega
        have h6 : (2 * i + 1) / 2 = i := by omega
        simp [h5, h6]
    · intro k
      apply Fin.ext
      dsimp only
      rcases Nat.mod_two_eq_zero_or_one (k : ℕ) with h | h <;> simp [h] <;> omega
  · rw [← Fintype.card_fin (2 * n + 2)]
    refine Fintype.card_congr
      { toFun := fun p => ⟨if p.1.1.2.2 then 2 * p.1.1.2.1 + 1 else 2 * p.1.1.2.1, ?_⟩
        invFun := fun k => ⟨⟨(true, (k : ℕ) / 2, decide ((k : ℕ) % 2 = 1)), ?_⟩, rfl⟩
        left_inv := ?_
        right_inv := ?_ }
    · obtain ⟨⟨⟨ρ, i, σ⟩, h1, h2⟩, h3⟩ := p
      dsimp only at h1 ⊢
      cases σ <;> simp <;> omega
    · have := k.2
      exact ⟨by change (k : ℕ) / 2 ≤ n; omega, by simp⟩
    · rintro ⟨⟨⟨ρ, i, σ⟩, h1, h2⟩, h3⟩
      dsimp only at h3
      subst h3
      apply Subtype.ext; apply Subtype.ext
      cases σ
      · simp
      · have h5 : (2 * i + 1) % 2 = 1 := by omega
        have h6 : (2 * i + 1) / 2 = i := by omega
        simp [h5, h6]
    · intro k
      apply Fin.ext
      dsimp only
      rcases Nat.mod_two_eq_zero_or_one (k : ℕ) with h | h <;> simp [h] <;> omega

/-- There are `4n + 2` sites. -/
theorem card_site : Fintype.card (Site n) = 4 * n + 2 := by
  have h : ∀ p : Site n, ¬ p.1.1 = false ↔ p.1.1 = true := fun p => by simp
  rw [← Fintype.card_congr (Equiv.sumCompl fun p : Site n => p.1.1 = false), Fintype.card_sum, card_rows.1,
    Fintype.card_congr (Equiv.subtypeEquivRight h), card_rows.2]
  ring

/-- `dim Inv = 4n + 2`. -/
theorem finrank_inv (hn : 1 ≤ n) : Module.finrank ℂ (invariantSpace (sixSp n)) = 4 * n + 2 := by
  obtain ⟨e, h, -⟩ := exists_real_basis hn
  let f : invariantSpace (sixSp n) →ₗ[ℂ] (Site n → ℂ) :=
    { toFun := fun ψ p => star (e p.1) ⬝ᵥ WithLp.ofLp ψ.1
      map_add' := fun x y => by
        ext p; simp only [Submodule.coe_add, WithLp.ofLp_add, dotProduct_add, Pi.add_apply]
      map_smul' := fun c x => by
        ext p; simp only [Submodule.coe_smul, WithLp.ofLp_smul, dotProduct_smul, RingHom.id_apply, Pi.smul_apply] }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ψ hψ
    refine Subtype.ext ((WithLp.ofLp_eq_zero 2).1 ?_)
    rw [expand_site h (six_mem.1 ψ.2)]
    exact sum_eq_zero fun p _ => by rw [show star (e p.1) ⬝ᵥ WithLp.ofLp ψ.1 = 0 from congrFun hψ p, zero_smul]
  have hsurj : Function.Surjective f := fun z =>
    ⟨⟨WithLp.toLp 2 (∑ q : Site n, z q • e q.1), six_mem.2 fun k => by
      change _ *ᵥ (∑ q : Site n, z q • e q.1) = 0
      rw [mulVec_sum]; exact sum_eq_zero fun q _ => by rw [mulVec_smul, h.inv, smul_zero]⟩,
      funext fun p => orth_site h z p⟩
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card, card_site]

end VolumeGap.AppH

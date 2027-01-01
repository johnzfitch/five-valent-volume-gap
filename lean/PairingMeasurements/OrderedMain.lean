/-
"What the Three Pairings Measure" (`digammas.tex`), the theorem on all three pairings, second part: `ordered_products`.
-/
import PairingMeasurements.Ordered
import PairingMeasurements.SpecBox

namespace PairingMeasurements

open Matrix Finset VolumeGap ConservedQuantity ThreePairings Filter Topology

/-- A factor of an ordered product: `W_i(s)`, a function of `D_i`, or a function of `H`. -/
inductive Factor
  | W (k : Fin 3) (s : ℝ)
  | D (k : Fin 3) (f : ℝ → ℂ)
  | H (g : ℤ → ℂ)

/-- The functions of the `D_i` are continuous and bounded. -/
def Factor.Allowed : Factor → Prop
  | .D _ f => Continuous f ∧ ∃ K : ℝ, ∀ x, ‖f x‖ ≤ K
  | _ => True

/-- The operator of a factor. -/
noncomputable def Factor.op (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) : Factor → Op (spins S d b)
  | .W k s => opW (spins S d b) (bigL d b) k s
  | .D k f => matFun (Ordered.opD_herm (spins S d b) (bigL d b) k) f
  | .H g => ∑ H ∈ sectors S, g H • sector (spins S d b) H

/-- The scalar of a factor in the sector `H = h`. -/
noncomputable def Factor.val (d : Fin 4 → ℕ) (H : ℤ) : Factor → ℂ
  | .W k s => ah d k H s
  | .D k f => f (tau d k H)
  | .H g => g H

namespace Ordered

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- On the states with the index `i` the operators `A b` act as the scalars `c H` in the sectors, up to `o(1)`. -/
def Near (S : ℕ) (d : Fin 4 → ℕ) (i : ℕ) (A : (b : ℕ) → Op (spins S d b)) (c : ℤ → ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ‖act (A b) ψ - ∑ H ∈ sectors S, c H • act (sector (spins S d b) H) ψ‖ < ε

/-- `A b` is bounded and commutes with the sectors. -/
def Tame (S : ℕ) (d : Fin 4 → ℕ) (A : (b : ℕ) → Op (spins S d b)) : Prop :=
  (∃ K : ℝ, 0 ≤ K ∧ ∀ b v, ‖act (A b) v‖ ≤ K * ‖v‖) ∧ ∀ b H, Commute (A b) (sector (spins S d b) H)

section Linear

variable {a : Fin 5 → ℕ}

lemma act_sum (A : Op a) {κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ (SpinIndex a)) : act A (∑ k ∈ s, f k) = ∑ k ∈ s, act A (f k) := map_sum (toEuclideanLin A) _ _

lemma act_sub (A : Op a) (v w : EuclideanSpace ℂ (SpinIndex a)) : act A (v - w) = act A v - act A w := map_sub (toEuclideanLin A) _ _

lemma act_smul (A : Op a) (c : ℂ) (v : EuclideanSpace ℂ (SpinIndex a)) : act A (c • v) = c • act A v := map_smul (toEuclideanLin A) _ _

lemma act_move {A : Op a} {H : ℤ} (hA : Commute A (sector a H)) (v : EuclideanSpace ℂ (SpinIndex a)) : act A (act (sector a H) v) = act (sector a H) (act A v) :=
  (Word.act_mul _ _ _).symm.trans ((congrArg (fun M => act M v) hA.eq).trans (Word.act_mul _ _ _))

lemma sector_sum {s : Finset ℤ} (c : ℤ → ℂ) {H : ℤ} (hH : H ∈ s) (v : EuclideanSpace ℂ (SpinIndex a)) :
    act (sector a H) (∑ H' ∈ s, c H' • act (sector a H') v) = c H • act (sector a H) v := by
  have h0 : ∀ H', act (sector a H) (act (sector a H') v) = if H = H' then act (sector a H) v else 0 := fun H' =>
    (Word.act_mul _ _ _).symm.trans (by rw [sector_mul]; split_ifs <;> simp)
  rw [act_sum, sum_eq_single_of_mem H hH fun H' _ hne => by rw [act_smul, h0, ite_eq_right hne.symm, smul_zero], act_smul, h0, ite_eq_left rfl]

/-- The remainder of a product from the remainders of the factors. -/
lemma rest_mul {A B : Op a} (hA : ∀ H, Commute A (sector a H)) (s : Finset ℤ) (c e : ℤ → ℂ) (v : EuclideanSpace ℂ (SpinIndex a)) :
    act (A * B) v - ∑ H ∈ s, (c H * e H) • act (sector a H) v =
      act A (act B v - ∑ H ∈ s, e H • act (sector a H) v) + ∑ H ∈ s, e H • act (sector a H) (act A v - ∑ H' ∈ s, c H' • act (sector a H') v) := by
  have h3 : act (A * B) v = act A (act B v) := Word.act_mul _ _ _
  have h4 : act A (∑ H ∈ s, e H • act (sector a H) v) = ∑ H ∈ s, e H • act (sector a H) (act A v) := by
    rw [act_sum]; exact sum_congr rfl fun H _ => by rw [act_smul, act_move (hA H)]
  have h5 : ∑ H ∈ s, e H • act (sector a H) (act A v - ∑ H' ∈ s, c H' • act (sector a H') v) =
      ∑ H ∈ s, e H • act (sector a H) (act A v) - ∑ H ∈ s, (c H * e H) • act (sector a H) v := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun H hH => by rw [act_sub, sector_sum c hH, smul_sub, smul_smul, mul_comm (e H)]
  rw [h5, act_sub, h4, h3]; abel

lemma act_sumop (s : Finset ℤ) (g : ℤ → ℂ) (v : EuclideanSpace ℂ (SpinIndex a)) : act (∑ H ∈ s, g H • sector a H) v = ∑ H ∈ s, g H • act (sector a H) v := by
  simp only [act, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]

end Linear

lemma near_mul {i : ℕ} {A B : (b : ℕ) → Op (spins S d b)} {c e : ℤ → ℂ} (hA : Tame S d A) (h1 : Near S d i A c) (h2 : Near S d i B e) :
    Near S d i (fun b => A b * B b) fun H => c H * e H := by
  obtain ⟨⟨K, hK, hb⟩, hc⟩ := hA
  intro ε hε
  set G := ∑ H ∈ sectors S, ‖e H‖ with hG
  have hG0 : 0 ≤ G := sum_nonneg fun _ _ => norm_nonneg _
  filter_upwards [h1 (ε / (2 * (G + 1))) (by positivity), h2 (ε / (2 * (K + 1))) (by positivity)] with b b1 b2 ψ hψ
  rw [rest_mul (hc b)]
  refine (norm_add_le _ _).trans_lt ?_
  have g1 := (hb b _).trans (mul_le_mul_of_nonneg_left (b2 ψ hψ).le hK)
  have g2 : ‖∑ H ∈ sectors S, e H • act (sector (spins S d b) H) (act (A b) ψ - ∑ H' ∈ sectors S, c H' • act (sector (spins S d b) H') ψ)‖ ≤ G * (ε / (2 * (G + 1))) := by
    refine (norm_sum_le _ _).trans ?_
    rw [hG, sum_mul]
    refine sum_le_sum fun H _ => ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((sector_bound H _).trans (b1 ψ hψ).le) (norm_nonneg _)
  have g3 : K * (ε / (2 * (K + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have g4 : G * (ε / (2 * (G + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  linarith

lemma tame_mul {A B : (b : ℕ) → Op (spins S d b)} (hA : Tame S d A) (hB : Tame S d B) : Tame S d fun b => A b * B b := by
  obtain ⟨⟨K, hK, h1⟩, h2⟩ := hA
  obtain ⟨⟨K', hK', h3⟩, h4⟩ := hB
  refine ⟨⟨K * K', by positivity, fun b v => ?_⟩, fun b H => (h2 b H).mul_left (h4 b H)⟩
  have h : act (A b * B b) v = act (A b) (act (B b) v) := Word.act_mul _ _ _
  rw [h, mul_assoc]
  exact (h1 b _).trans (mul_le_mul_of_nonneg_left (h3 b v) hK)

/-- A vector is the sum of its parts in the sectors. -/
lemma sum_sector {b : ℕ} (hb : S ≤ b) (v : EuclideanSpace ℂ (SpinIndex (spins S d b))) : ∑ H ∈ sectors S, act (sector (spins S d b) H) v = v := by
  rw [sum_congr rfl fun H hH => StateSite.sector_pr d hb hH v]
  exact StateSite.pr_sum d hb v

lemma tendsto_inv (d : Fin 4 → ℕ) (C : ℝ) : Tendsto (fun b => C / √(bigL d b)) atTop (𝓝 0) :=
  ((Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp (Word.bigM_tendsto d))).const_div_atTop C)

lemma state_norm {b i : ℕ} {ψ : EuclideanSpace ℂ (SpinIndex (spins S d b))} (h : IsState S d b i ψ) : ‖ψ‖ = 1 := by
  rcases h with h | h <;> exact h.2.1

/-- The first order of one operator. -/
def First (S : ℕ) (d : Fin 4 → ℕ) (i : ℕ) (A : (b : ℕ) → Op (spins S d b)) (c : ℤ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ‖act (A b - ∑ H ∈ sectors S, c H • sector (spins S d b) H) ψ‖ ≤ C / √(bigL d b)

lemma near_first {i : ℕ} {A : (b : ℕ) → Op (spins S d b)} {c : ℤ → ℂ} (h : First S d i A c) : Near S d i A c := by
  obtain ⟨C, h⟩ := h
  intro ε hε
  filter_upwards [h, (tendsto_inv d C).eventually (gt_mem_nhds hε)] with b h1 h2 ψ hψ
  rw [← StateSite.act_sectors]
  exact (h1 ψ hψ).trans_lt h2

/-- A continuous bounded function of an operator that has a first order. -/
lemma near_fun {i : ℕ} {A : (b : ℕ) → Op (spins S d b)} (hA : ∀ b, (A b).IsHermitian) {t : ℤ → ℝ} (h : Near S d i A fun H => (t H : ℂ))
    (hc : ∀ b H, Commute (A b) (sector (spins S d b) H)) {f : ℝ → ℂ} (hf : Continuous f) {K : ℝ} (hK : ∀ x, ‖f x‖ ≤ K) : Near S d i (fun b => matFun (hA b) f) fun H => f (t H) := by
  intro ε hε
  set N : ℝ := ((sectors S).card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  choose C hC hC' using fun H => cont_near hf hK (t H) (ε := ε / (2 * (N + 1))) (by positivity)
  set G := ∑ H ∈ sectors S, C H with hG
  have hG0 : 0 ≤ G := sum_nonneg fun H _ => hC H
  filter_upwards [h (ε / (2 * (G + 1))) (by positivity), eventually_ge_atTop S] with b b1 b2 ψ hψ
  have hψ1 := state_norm hψ
  have e1 : act (matFun (hA b) f) ψ - ∑ H ∈ sectors S, f (t H) • act (sector (spins S d b) H) ψ =
      ∑ H ∈ sectors S, (act (matFun (hA b) f) (act (sector (spins S d b) H) ψ) - f (t H) • act (sector (spins S d b) H) ψ) := by
    rw [sum_sub_distrib, ← act_sum, sum_sector b2]
  rw [e1]
  have g1 : ∀ H ∈ sectors S, ‖act (matFun (hA b) f) (act (sector (spins S d b) H) ψ) - f (t H) • act (sector (spins S d b) H) ψ‖ ≤
      ε / (2 * (N + 1)) + C H * (ε / (2 * (G + 1))) := fun H hH => by
    refine (matFun_near (hA b) (by positivity) (hC H) (hC' H) _).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (hC H)))
    · exact mul_le_of_le_one_right (by positivity) ((sector_bound H ψ).trans_eq hψ1)
    · have e2 : act (A b) (act (sector (spins S d b) H) ψ) - (t H : ℂ) • act (sector (spins S d b) H) ψ =
          act (sector (spins S d b) H) (act (A b) ψ - ∑ H' ∈ sectors S, (t H' : ℂ) • act (sector (spins S d b) H') ψ) := by
        rw [act_sub, sector_sum (fun H => (t H : ℂ)) hH, act_move (hc b H)]
      rw [e2]
      exact (sector_bound H _).trans (b1 ψ hψ).le
  refine ((norm_sum_le _ _).trans (sum_le_sum g1)).trans_lt ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← hN, ← hG]
  have g3 : G * (ε / (2 * (G + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]; nlinarith
  have g4 : N * (ε / (2 * (N + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  linarith

lemma near_factor {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {x : Factor} (hx : x.Allowed) :
    Near S d i (fun b => x.op S d b) fun H => x.val d H := by
  match x, hx with
  | .W k s, _ =>
    obtain ⟨C, h⟩ := StateSite.order_one_state hp hr |s|
    exact near_first ⟨C, h.mono fun b h ψ hψ => ((h ψ hψ).2.2.2 k).2 s ⟨neg_abs_le s, le_abs_self s⟩⟩
  | .D k f, ⟨hf, K, hK⟩ =>
    obtain ⟨C, h⟩ := StateSite.order_one_state hp hr 0
    exact near_fun (fun b => opD_herm (spins S d b) (bigL d b) k) (near_first ⟨C, h.mono fun b h ψ hψ => ((h ψ hψ).2.2.2 k).1⟩) (fun b H => opD_comm _ k H) hf hK
  | .H g, _ =>
    intro ε hε
    refine Eventually.of_forall fun b ψ _ => ?_
    change ‖act (∑ H ∈ sectors S, g H • sector (spins S d b) H) ψ - ∑ H ∈ sectors S, g H • act (sector (spins S d b) H) ψ‖ < ε
    rw [act_sumop, sub_self, norm_zero]; exact hε

lemma tame_factor {x : Factor} (hx : x.Allowed) : Tame S d fun b => x.op S d b := by
  match x, hx with
  | .W k s, _ => exact ⟨⟨1, zero_le_one, fun b v => by rw [one_mul]; exact opW_bound _ k s v⟩, fun b H => opW_comm _ k s H⟩
  | .D k f, ⟨_, K, hK⟩ =>
    exact ⟨⟨K, (norm_nonneg _).trans (hK 0), fun b v => matFun_bound _ ((norm_nonneg _).trans (hK 0)) hK v⟩, fun b H => matFun_commute _ (opD_comm _ k H).eq f⟩
  | .H g, _ =>
    refine ⟨⟨∑ H ∈ sectors S, ‖g H‖, sum_nonneg fun _ _ => norm_nonneg _, fun b v => ?_⟩, fun b H => ?_⟩
    · change ‖act (∑ H ∈ sectors S, g H • sector (spins S d b) H) v‖ ≤ _
      rw [act_sumop, sum_mul]
      refine (norm_sum_le _ _).trans (sum_le_sum fun H _ => ?_)
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (sector_bound H v) (norm_nonneg _)
    · refine Commute.sum_left _ _ _ fun H' _ => Commute.smul_left ?_ _
      change sector _ H' * sector _ H = sector _ H * sector _ H'
      rw [sector_mul, sector_mul]
      by_cases h : H' = H
      · rw [h]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

lemma near_word {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) :
    ∀ w : List Factor, (∀ x ∈ w, x.Allowed) → Near S d i (fun b => (w.map (Factor.op S d b)).prod) fun H => (w.map (Factor.val d H)).prod
  | [], _ => by
    intro ε hε
    filter_upwards [eventually_ge_atTop S] with b hb ψ _
    have h1 : act (1 : Op (spins S d b)) ψ = ψ := Word.act_one ψ
    simp only [List.map_nil, List.prod_nil, one_smul]
    rw [h1, sum_sector hb, sub_self, norm_zero]; exact hε
  | x :: w, h => by
    simp only [List.map_cons, List.prod_cons]
    exact near_mul (tame_factor (h x (by simp))) (near_factor hp hr (h x (by simp))) (near_word hp hr w fun y hy => h y (by simp [hy]))

/-- The expectation from the action in the sectors and the weights of the sectors. -/
lemma mean_near {a : Fin 5 → ℕ} {A : Op a} {c : ℤ → ℂ} {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ‖ψ‖ = 1) {R : ℤ} (hR : 0 < R) (h1 : R ∈ sectors S) (h2 : -R ∈ sectors S) {δ : ℝ}
    (g1 : |‖act (sector a R) ψ‖ ^ 2 - 1 / 2| ≤ δ) (g2 : |‖act (sector a (-R)) ψ‖ ^ 2 - 1 / 2| ≤ δ)
    (g3 : ∑ H ∈ (sectors S).filter (fun H : ℤ => H ≠ R ∧ H ≠ -R), ‖act (sector a H) ψ‖ ^ 2 ≤ δ) :
    ‖inner ℂ ψ (act A ψ) - (c R + c (-R)) / 2‖ ≤ ‖act A ψ - ∑ H ∈ sectors S, c H • act (sector a H) ψ‖ + 3 * (∑ H ∈ sectors S, ‖c H‖) * δ := by
  set G := ∑ H ∈ sectors S, ‖c H‖ with hG
  have hδ : 0 ≤ δ := (abs_nonneg _).trans g1
  have hle : ∀ H ∈ sectors S, ‖c H‖ ≤ G := fun H hH => single_le_sum (f := fun H => ‖c H‖) (fun _ _ => norm_nonneg _) hH
  have e1 : inner ℂ ψ (act A ψ) = inner ℂ ψ (act A ψ - ∑ H ∈ sectors S, c H • act (sector a H) ψ) + ∑ H ∈ sectors S, c H * ((‖act (sector a H) ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sub_right, inner_sum, sum_congr rfl fun H _ => by rw [inner_smul_right, sector_inner]]; ring
  have e2 : ∀ F : ℤ → ℂ, ∑ H ∈ sectors S, F H = F R + F (-R) + ∑ H ∈ (sectors S).filter (fun H : ℤ => H ≠ R ∧ H ≠ -R), F H := fun F => by
    rw [← sum_filter_add_sum_filter_not (sectors S) (fun H : ℤ => H ≠ R ∧ H ≠ -R), add_comm]
    congr 1
    have e : (sectors S).filter (fun H : ℤ => ¬(H ≠ R ∧ H ≠ -R)) = {R, -R} := by
      ext H
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, h⟩; by_contra h'; exact h ⟨fun x => h' (Or.inl x), fun x => h' (Or.inr x)⟩
      · rintro (rfl | rfl)
        · exact ⟨h1, fun h => h.1 rfl⟩
        · exact ⟨h2, fun h => h.2 rfl⟩
    rw [e, sum_pair (by omega)]
  have hm : ∀ H ∈ sectors S, ∀ x : ℝ, |x - 1 / 2| ≤ δ → ‖c H * ((x : ℝ) : ℂ) - c H / 2‖ ≤ G * δ := fun H hH x hx => by
    rw [show c H * ((x : ℝ) : ℂ) - c H / 2 = c H * ((x - 1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_mul, Complex.norm_real]
    exact mul_le_mul (hle H hH) hx (norm_nonneg _) ((norm_nonneg _).trans (hle H hH))
  have e3 : inner ℂ ψ (act A ψ) - (c R + c (-R)) / 2 = inner ℂ ψ (act A ψ - ∑ H ∈ sectors S, c H • act (sector a H) ψ) +
      (c R * ((‖act (sector a R) ψ‖ ^ 2 : ℝ) : ℂ) - c R / 2) + (c (-R) * ((‖act (sector a (-R)) ψ‖ ^ 2 : ℝ) : ℂ) - c (-R) / 2) +
        ∑ H ∈ (sectors S).filter (fun H : ℤ => H ≠ R ∧ H ≠ -R), c H * ((‖act (sector a H) ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [e1, e2 fun H => c H * ((‖act (sector a H) ψ‖ ^ 2 : ℝ) : ℂ)]; ring
  have g4 : ‖∑ H ∈ (sectors S).filter (fun H : ℤ => H ≠ R ∧ H ≠ -R), c H * ((‖act (sector a H) ψ‖ ^ 2 : ℝ) : ℂ)‖ ≤ G * δ := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun H => G * ‖act (sector a H) ψ‖ ^ 2) fun H hH => ?_).trans ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (hle H (mem_filter.1 hH).1) (by positivity)
    · rw [← mul_sum]; exact mul_le_mul_of_nonneg_left g3 ((norm_nonneg _).trans (hle R h1))
  have g5 : ‖inner ℂ ψ (act A ψ - ∑ H ∈ sectors S, c H • act (sector a H) ψ)‖ ≤ ‖act A ψ - ∑ H ∈ sectors S, c H • act (sector a H) ψ‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) ψ (act A ψ - ∑ H ∈ sectors S, c H • act (sector a H) ψ)
    rwa [hψ, one_mul] at this
  rw [e3]
  refine (norm_add₄_le).trans ?_
  linarith [hm R h1 _ g1, hm (-R) h2 _ g2]

end Ordered

/-- **All three pairings, ordered products.** On a state every ordered product of operators `W_i(s)`, of bounded continuous functions of the `D_i` and of functions of `H` acts, up to `o(1)`, as
the product of the scalars of its factors in each sector `H = h`; its expectation tends to the average of these products at `h = r` and `h = -r`. -/
theorem ordered_products {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r)
    {w : List Factor} (hw : ∀ x ∈ w, x.Allowed) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      ‖act (w.map (Factor.op S d b)).prod ψ - ∑ H ∈ sectors S, (w.map (Factor.val d H)).prod • act (sector (spins S d b) H) ψ‖ < ε ∧
        ‖inner ℂ ψ (act (w.map (Factor.op S d b)).prod ψ) - ((w.map (Factor.val d r.1)).prod + (w.map (Factor.val d (-(r.1 : ℤ)))).prod) / 2‖ < ε := by
  obtain ⟨C, h⟩ := StateSite.order_one_state hp hr 0
  set G := ∑ H ∈ sectors S, ‖(w.map (Factor.val d H)).prod‖ with hG
  have hL : Tendsto (bigL d) atTop atTop := Real.tendsto_log_atTop.comp (Word.bigM_tendsto d)
  have h0 : Tendsto (fun b => 3 * G * (C / bigL d b)) atTop (𝓝 0) := by simpa using (hL.const_div_atTop C).const_mul (3 * G)
  have hR : (0 : ℤ) < r.1 := by exact_mod_cast hr.1.1
  have hm : ∀ H : ℤ, H = r.1 ∨ H = -r.1 → H ∈ sectors S := fun H hH => PairingMeasurements.Spec.record_sector hr.1 hH
  filter_upwards [Ordered.near_word hp hr w hw (ε / 2) (half_pos hε), h, h0.eventually (gt_mem_nhds (half_pos hε))] with b b1 b2 b3 ψ hψ
  obtain ⟨g1, g2, g3, -⟩ := b2 ψ hψ
  have h1 := b1 ψ hψ
  have h2 := Ordered.mean_near (A := (w.map (Factor.op S d b)).prod) (c := fun H => (w.map (Factor.val d H)).prod) (Ordered.state_norm hψ) hR (hm _ (Or.inl rfl)) (hm _ (Or.inr rfl)) g1 g2 g3
  exact ⟨h1.trans (half_lt_self hε), h2.trans_lt (by linarith)⟩

end PairingMeasurements

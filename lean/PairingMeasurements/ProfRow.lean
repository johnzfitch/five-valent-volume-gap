/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: a state times a function of the point of the grid that vanishes above a fixed row: the limits, at the scale
`2 log M`, of the square of its norm and of the first two moments of `((J₁ + J₅)² - c) / b` (`norm_lim`, `mean_lim`, `square_lim`).
-/
import PairingMeasurements.ProfLink

namespace PairingMeasurements.Prof

open Matrix VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave Filter Topology Finset PairingMeasurements.StateSite

variable {i : ℕ}

/-- A sum over the grid as a sum over the rows. -/
lemma row_sum {E : Type*} [AddCommMonoid E] {b T : ℕ} (G : ℤ × ℤ → E) (hG : ∀ s, s ∉ Gs (spins 2 0 b) → G s = 0) (hT : ∀ s : ℤ × ℤ, 2 * (T : ℤ) ≤ s.1 → G s = 0) :
    ∑ p : Gs (spins 2 0 b), G p.1 = ∑ l ∈ range T, (G (pt l (l - 1)) + G (pt l l) + G (pt l (l + 1))) := by
  classical
  let f : ℕ × ℤ → ℤ × ℤ := fun q => pt q.1 (q.1 + q.2)
  have hf : Function.Injective f := fun q q' h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change 2 * (q.1 : ℤ) = 2 * q'.1 at h1
    change 2 * ((q.1 : ℤ) + q.2) = 2 * (q'.1 + q'.2) at h2
    exact Prod.ext (by omega) (by omega)
  have e1 : ∀ l ∈ range T, G (pt l (l - 1)) + G (pt l l) + G (pt l (l + 1)) = ∑ j ∈ ({-1, 0, 1} : Finset ℤ), G (f (l, j)) := fun l _ => by
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton, ← add_assoc]
    change _ = G (pt l (l + -1)) + G (pt l (l + 0)) + G (pt l (l + 1))
    rw [add_zero, ← sub_eq_add_neg]
  rw [sum_congr rfl e1, ← sum_product' (range T) ({-1, 0, 1} : Finset ℤ) fun l j => G (f (l, j)), ← sum_image (f := G) (g := f) fun q _ q' _ h => hf h, sum_coe_sort (Gs (spins 2 0 b)) G]
  refine sum_congr_of_eq_on_inter (fun s hs hs' => ?_) (fun s _ hs' => hG s hs') fun _ _ _ => rfl
  by_contra hne
  refine hs' (mem_image.2 ?_)
  have h1 : s.1 < 2 * (T : ℤ) := by
    by_contra h; exact hne (hT s (by omega))
  obtain ⟨l, k, rfl⟩ : ∃ l k, s = pt l k := by
    have h2 := mem_gridSite.1 hs
    have e0 : spins 2 0 b 0 = 2 := rfl
    have e3 : spins 2 0 b 1 = b := rfl
    have e4 : spins 2 0 b 2 = b := rfl
    have e5 : spins 2 0 b 3 = b := rfl
    have e6 : spins 2 0 b 4 = b := rfl
    rw [e0, e3, e4, e5, e6] at h2
    exact ⟨s.1 / 2, s.2 / 2, Prod.ext (by unfold pt; dsimp only; omega) (by unfold pt; dsimp only; omega)⟩
  obtain ⟨⟨h3, h4⟩, -⟩ := grid_iff.1 hs
  rw [abs_le] at h3
  change 2 * l < _ at h1
  refine ⟨(l.toNat, k - l), mem_product.2 ⟨mem_range.2 (by dsimp only; omega), by
    simp only [mem_insert, mem_singleton]; omega⟩, ?_⟩
  change pt l.toNat (l.toNat + (k - l)) = pt l k
  rw [Int.toNat_of_nonneg (by omega)]; congr 1; ring

/-- A state times a function on the grid. -/
noncomputable def cut (κ : ℤ × ℤ → ℝ) (x : St i) : EuclideanSpace ℂ (Gs (spins 2 0 x.1)) := WithLp.toLp 2 fun p => (κ p.1 : ℂ) * coord x p

/-- The operator `(J₁ + J₅)² - c` on it. -/
noncomputable def cutY (κ : ℤ × ℤ → ℝ) (x : St i) (s : ℤ × ℤ) : ℂ := by
  classical exact if s ∈ Gs (spins 2 0 x.1) then ((xm (spins 2 0 x.1) s s - casR x.1 : ℝ) : ℂ) * (κ s * fld x s) -
    ((gridD 2 x.1 x.1 (s.1, s.2 + 2) / (s.2 + 2) : ℝ) : ℂ) * (κ (s.1, s.2 + 2) * fld x (s.1, s.2 + 2)) - ((gridD 2 x.1 x.1 s / s.2 : ℝ) : ℂ) * (κ (s.1, s.2 - 2) * fld x (s.1, s.2 - 2)) else 0

lemma fld_on (x : St i) (p : Gs (spins 2 0 x.1)) : fld x p.1 = coord x p := dite_eq_left p.2

lemma cut_cas (κ : ℤ × ℤ → ℝ) (x : St i) : toEuclideanLin (pairCas (spins 2 0 x.1) 0 4) (iso x.1 (cut κ x)) - (casR x.1 : ℂ) • iso x.1 (cut κ x) =
    iso x.1 (WithLp.toLp 2 fun p => cutY κ x p.1) := by
  rw [iso_cas, ← map_smul, ← map_sub]
  congr 1
  ext p
  change ∑ r : Gs (spins 2 0 x.1), (xm (spins 2 0 x.1) p.1 r.1 : ℂ) * ((κ r.1 : ℂ) * coord x r) - (casR x.1 : ℂ) * ((κ p.1 : ℂ) * coord x p) = cutY κ x p.1
  have h := xm_apply (spins 2 0 x.1) (fun s => (κ s : ℂ) * fld x s) p (by
    by_cases h : (p.1.1, p.1.2 + 2) ∈ Gs (spins 2 0 x.1)
    · exact Or.inl h
    · exact Or.inr (by rw [fld_off h, mul_zero])) (by
    by_cases h : (p.1.1, p.1.2 - 2) ∈ Gs (spins 2 0 x.1)
    · exact Or.inl h
    · exact Or.inr (by rw [fld_off h, mul_zero]))
  simp only [fld_on] at h
  rw [h]
  unfold cutY
  rw [ite_eq_left p.2, fld_on]
  have e0 : spins 2 0 x.1 0 = 2 := rfl
  have e3 : spins 2 0 x.1 3 = x.1 := rfl
  have e4 : spins 2 0 x.1 4 = x.1 := rfl
  rw [e0, e3, e4]
  push_cast
  ring

/-- The weights of the limiting eigenvectors. -/
noncomputable def bd (l : ℕ) : ℝ := √((l + 1) / (2 * l + 1))

@[inherit_doc bd]
noncomputable def bu (l : ℕ) : ℝ := √(l / (2 * l + 1))

variable {ζ : St i → ℂ} (hζ : ∀ l : ℕ,
    Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt l (l + 1)))) (Fl i) (𝓝 ((1 / √((l : ℝ) + 1) : ℝ) : ℂ)) ∧
    Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt (l + 1) l))) (Fl i) (𝓝 ((1 / √((l : ℝ) + 1) : ℝ) : ℂ)) ∧
    Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * fld x (pt (l + 1) (l + 1)))) (Fl i) (𝓝 0))

lemma dl (l k : ℤ) : Tendsto (fun x : St i => (((xm (spins 2 0 x.1) (pt l k) (pt l k) - casR x.1) / x.1 : ℝ) : ℂ)) (Fl i) (𝓝 0) := by
  have := (Complex.continuous_ofReal.tendsto _).comp (lim_base (i := i) (diag_lim l k))
  rwa [Complex.ofReal_zero] at this

lemma lu (n : ℕ) : Tendsto (fun x : St i => ((gridD 2 x.1 x.1 (pt n (n + 1)) / (2 * ((n : ℝ) + 1)) / x.1 : ℝ) : ℂ)) (Fl i) (𝓝 (bu n : ℂ)) :=
  (Complex.continuous_ofReal.tendsto _).comp (lim_base (i := i) (link_up n))

lemma lm (n : ℕ) : Tendsto (fun x : St i => ((gridD 2 x.1 x.1 (pt (n + 1) (n + 1)) / (2 * ((n : ℝ) + 1)) / x.1 : ℝ) : ℂ)) (Fl i) (𝓝 (bd (n + 1) : ℂ)) := by
  have := (Complex.continuous_ofReal.tendsto _).comp (lim_base (i := i) (link_mid n))
  have e : bd (n + 1) = √((n + 2) / (2 * n + 3)) := by unfold bd; congr 1; push_cast; ring
  rw [e]; exact this

lemma pt_far {b : ℕ} {l k : ℤ} (h : 1 < |l - k|) : pt l k ∉ Gs (spins 2 0 b) := fun hs => absurd (grid_iff.1 hs).1.1 (not_le.2 h)

include hζ in
lemma y_dn (κ : ℤ × ℤ → ℝ) (l : ℕ) : Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * (cutY κ x (pt l (l - 1)) / x.1))) (Fl i) (𝓝 0) := by
  classical
  rcases l with - | n
  · refine tendsto_const_nhds.congr fun x => ?_
    unfold cutY
    rw [ite_eq_right (by rw [grid_iff]; rintro ⟨⟨h1, h2⟩, -⟩; push_cast at h2), zero_div, mul_zero, mul_zero]
  · have a1 := (dl (i := i) (n + 1 : ℕ) ((n + 1 : ℕ) - 1)).mul ((row_dn hζ (n + 1)).const_mul (κ (pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)) : ℂ))
    have a2 := (lm (i := i) n).mul ((row_mid hζ (n + 1)).const_mul (κ (pt (n + 1 : ℕ) (n + 1 : ℕ)) : ℂ))
    have a3 := a1.sub a2
    rw [zero_mul, mul_zero, mul_zero, sub_zero] at a3
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 a3)
    refine Eventually.of_forall fun x => ?_
    unfold cutY
    split_ifs with hs
    · refine le_of_eq (congrArg norm ?_)
      have e1 : ((pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)).1, (pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)).2 + 2) = pt (n + 1 : ℕ) (n + 1 : ℕ) := by unfold pt; dsimp only; congr 1; ring
      have e2 : fld x ((pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)).1, (pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)).2 - 2) = 0 := by
        have : ((pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)).1, (pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)).2 - 2) = pt (n + 1 : ℕ) ((n + 1 : ℕ) - 2) := by unfold pt; dsimp only; congr 1; ring
        rw [this]
        exact fld_off (pt_far (by rw [show ((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) - 2) = 2 by ring]; norm_num))
      have e3 : ((pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)).2 : ℝ) + 2 = 2 * ((n : ℝ) + 1) := by unfold pt; push_cast; ring
      rw [e1, e2, e3]
      push_cast
      ring
    · rw [zero_div, mul_zero, mul_zero, norm_zero]; exact norm_nonneg _

include hζ in
lemma y_up (κ : ℤ × ℤ → ℝ) (l : ℕ) : Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * (cutY κ x (pt l (l + 1)) / x.1))) (Fl i) (𝓝 0) := by
  classical
  have a1 := (dl (i := i) l (l + 1)).mul ((row_up hζ l).const_mul (κ (pt l (l + 1)) : ℂ))
  have a2 := (lu (i := i) l).mul ((row_mid hζ l).const_mul (κ (pt l l) : ℂ))
  have a3 := a1.sub a2
  rw [zero_mul, mul_zero, mul_zero, sub_zero] at a3
  refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.1 a3)
  refine Eventually.of_forall fun x => ?_
  unfold cutY
  split_ifs with hs
  · refine le_of_eq (congrArg norm ?_)
    have e1 : ((pt l (l + 1)).1, (pt l (l + 1)).2 - 2) = pt l l := by unfold pt; dsimp only; congr 1; ring
    have e2 : fld x ((pt l (l + 1)).1, (pt l (l + 1)).2 + 2) = 0 := by
      have : ((pt l (l + 1)).1, (pt l (l + 1)).2 + 2) = pt l (l + 2) := by unfold pt; dsimp only; congr 1
      rw [this]
      exact fld_off (pt_far (by rw [show (l : ℤ) - (l + 2) = -2 by ring]; norm_num))
    have e3 : ((pt l (l + 1)).2 : ℝ) = 2 * ((l : ℝ) + 1) := by unfold pt; push_cast; ring
    rw [e1, e2, e3]
    push_cast
    ring
  · rw [zero_div, mul_zero, mul_zero, norm_zero]; exact norm_nonneg _

include hζ in
lemma y_mid (κ : ℤ × ℤ → ℝ) (l : ℕ) : Tendsto (fun x => (rt x.1 : ℂ) * (ζ x * (cutY κ x (pt l l) / x.1))) (Fl i)
    (𝓝 ((-(bd l * (κ (pt l (l - 1)) * lo l) + bu l * (κ (pt l (l + 1)) * hi l)) : ℝ) : ℂ)) := by
  classical
  rcases l with - | n
  · have e : (-(bd 0 * (κ (pt (0 : ℕ) ((0 : ℕ) - 1)) * lo 0) + bu 0 * (κ (pt (0 : ℕ) ((0 : ℕ) + 1)) * hi 0)) : ℝ) = 0 := by unfold lo bu; simp
    rw [e, Complex.ofReal_zero]
    refine tendsto_const_nhds.congr fun x => ?_
    unfold cutY
    rw [ite_eq_right (by rw [grid_iff]; rintro ⟨⟨h1, h2⟩, -⟩; push_cast at h2), zero_div, mul_zero, mul_zero]
  · have a1 := (dl (i := i) (n + 1 : ℕ) (n + 1 : ℕ)).mul ((row_mid hζ (n + 1)).const_mul (κ (pt (n + 1 : ℕ) (n + 1 : ℕ)) : ℂ))
    have a2 := (lu (i := i) (n + 1)).mul ((row_up hζ (n + 1)).const_mul (κ (pt (n + 1 : ℕ) ((n + 1 : ℕ) + 1)) : ℂ))
    have a3 := (lm (i := i) n).mul ((row_dn hζ (n + 1)).const_mul (κ (pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)) : ℂ))
    have a4 := (a1.sub a2).sub a3
    have e : (0 : ℂ) * ((κ (pt (n + 1 : ℕ) (n + 1 : ℕ)) : ℂ) * 0) - (bu (n + 1) : ℂ) * ((κ (pt (n + 1 : ℕ) ((n + 1 : ℕ) + 1)) : ℂ) * (hi (n + 1) : ℂ)) -
        (bd (n + 1) : ℂ) * ((κ (pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)) : ℂ) * (lo (n + 1) : ℂ)) =
        ((-(bd (n + 1) * (κ (pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1)) * lo (n + 1)) + bu (n + 1) * (κ (pt (n + 1 : ℕ) ((n + 1 : ℕ) + 1)) * hi (n + 1))) : ℝ) : ℂ) := by push_cast; ring
    rw [e] at a4
    refine a4.congr' ?_
    filter_upwards [ev_base (eventually_ge_atTop (n + 1))] with x hx
    unfold cutY
    rw [ite_eq_left (by rw [grid_iff]; refine ⟨⟨by simp, by omega⟩, by omega, by omega⟩)]
    have e1 : ((pt (n + 1 : ℕ) (n + 1 : ℕ)).1, (pt (n + 1 : ℕ) (n + 1 : ℕ)).2 + 2) = pt (n + 1 : ℕ) ((n + 1 : ℕ) + 1) := by unfold pt; dsimp only; congr 1
    have e2 : ((pt (n + 1 : ℕ) (n + 1 : ℕ)).1, (pt (n + 1 : ℕ) (n + 1 : ℕ)).2 - 2) = pt (n + 1 : ℕ) ((n + 1 : ℕ) - 1) := by unfold pt; dsimp only; congr 1; ring
    have e3 : ((pt (n + 1 : ℕ) (n + 1 : ℕ)).2 : ℝ) + 2 = 2 * (((n + 1 : ℕ) : ℝ) + 1) := by unfold pt; push_cast; ring
    have e4 : ((pt (n + 1 : ℕ) (n + 1 : ℕ)).2 : ℝ) = 2 * ((n : ℝ) + 1) := by unfold pt; push_cast; ring
    rw [e1, e2, e3, e4]
    push_cast
    ring

end PairingMeasurements.Prof

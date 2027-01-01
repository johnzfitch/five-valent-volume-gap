/-
"Two Reflections at Fixed Common Spin", the high end: the raising operator acts on the waves by constants (`CAP.md`, Section 4).
-/
import TwoReflections.RightWaves

namespace TwoReflections.Right.Ode

open Complex Set Filter Topology Sph Polynomial

variable {k : ℝ} {al be : ℕ}

/-- The wave of the solution `psi al be`. -/
noncomputable def ws (al be : ℕ) (A B : ℝ → ℂ) (p t : ℝ) (n : ℕ) : ℂ :=
  A p * cexp ((-1 : ℝ) * (I * p * t)) * xe be al n + B p * cexp ((1 : ℝ) * (I * p * t)) * xe al be n

def Wav (k : ℝ) (al be : ℕ) (A B : ℝ → ℂ) : Prop := ∀ N n, Cl (1 / 2) N fun p t => psi al be k p t n - ws al be A B p t n

theorem xe_raise (j i n : ℕ) : (xe (j + 1) (i + 1) n : ℂ) = sh (sh fun m => (xe j i m : ℂ)) n - xe j i n := by
  have e : ((X + 1 : ℂ[X]) ^ (j + 1)) * (X - 1) ^ (i + 1) = X * (X * ((X + 1 : ℂ[X]) ^ j * (X - 1) ^ i)) - (X + 1 : ℂ[X]) ^ j * (X - 1) ^ i := by ring
  have h : (fun m => (xe j i m : ℂ)) = ((X + 1 : ℂ[X]) ^ j * (X - 1) ^ i).coeff := funext fun m => (xe_eq j i m).symm
  rw [← xe_eq, e, coeff_sub, coeff_sh, coeff_sh, h, xe_eq]

theorem xe_swap (j i n : ℕ) : xe i j n = (-1) ^ (j + i + n) * xe j i n := by
  have h : ∀ f : ℤ[X], (f.comp (-X)).coeff n = (-1) ^ n * f.coeff n := fun f => by
    rw [show (-X : ℤ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff]; ring
  have e : (((X + 1 : ℤ[X]) ^ j) * (X - 1) ^ i).comp (-X) = C ((-1) ^ (j + i)) * (((X + 1 : ℤ[X]) ^ i) * (X - 1) ^ j) := by
    simp only [mul_comp, pow_comp, add_comp, sub_comp, X_comp, one_comp, map_pow, map_neg, map_one]
    rw [show (-X + 1 : ℤ[X]) = -1 * (X - 1) by ring, show (-X - 1 : ℤ[X]) = -1 * (X + 1) by ring, mul_pow, mul_pow, pow_add]; ring
  have h1 := h (((X + 1 : ℤ[X]) ^ j) * (X - 1) ^ i)
  rw [e, coeff_C_mul] at h1
  have s : ((-1 : ℤ) ^ (j + i)) * (-1) ^ (j + i) = 1 := by rw [← mul_pow]; simp
  rw [xe, xe, pow_add _ (j + i)]
  linear_combination ((-1 : ℤ) ^ (j + i)) * h1 - (((X + 1 : ℤ[X]) ^ i) * (X - 1) ^ j).coeff n * s

/-- The first step: `J = r`. -/
theorem wav_base {S : ℕ} (hS : 1 ≤ S) {α β : ℝ → ℂ} (h : ∀ N, ∀ j ≤ S, Cl (1 / 2) N (fun p t => mono k p j (S - j) t - wv S α β j p t)) : Wav k S 0 α β := by
  intro N n
  have hs : ∀ (s : Finset ℕ) (f : ℕ → ℝ → ℝ → ℂ), (∀ j ∈ s, Cl (1 / 2) N (f j)) → Cl (1 / 2) N fun p t => ∑ j ∈ s, f j p t := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simpa using cl_zero (1 / 2) N
    | insert i s hi ih =>
      intro hf
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  refine (hs (Finset.range (S + 1)) (fun j p t => ((S.choose j : ℂ) * xe j (S - j) n) * (mono k p j (S - j) t - wv S α β j p t)) fun j hj =>
    (h N j (by have := Finset.mem_range.1 hj; omega)).num_mul _).congr fun p _ t _ => ?_
  simp only [mul_sub]
  rw [Finset.sum_sub_distrib, ← psi_mono]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) (fun j hj hj0 => by
    have := Finset.mem_range.1 hj
    rw [wv, ite_eq_right hj0, ite_eq_right (by omega), mul_zero]), wv, wv, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl, ws]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self]; push_cast; ring

theorem norm_two_zz (S : ℕ) (p : ℝ) : ‖(2 * zz S p)⁻¹‖ ≤ 1 := by
  have h1 : 1 ≤ ‖zz S p‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [zz_re']; have : (0 : ℝ) ≤ S := by positivity
    linarith
  rw [norm_inv, norm_mul, Complex.norm_ofNat]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- The algebra of the raising operator at `t = ∞`: on any sequence it is `(U² - 1) (∂ - 1 - S / 2)`. -/
theorem raise_inf (S : ℕ) (a : ℕ → ℂ) (n : ℕ) : -(1 / 2 : ℂ) * (sh (sh (sZ S a)) n + sZ S a n) - sh (sP S a) n = -(S / 2 : ℂ) * (sh (sh a) n - a n) := by
  rcases n with _ | _ | _ | n <;> simp only [sh, sP, sV, sU, sZ] <;> push_cast <;> ring

/-- **One step of raising.** -/
theorem Wav.raise {A B : ℝ → ℂ} {K : ℝ} (hA : ∀ p ∈ Ioc (0 : ℝ) 1, ‖A p‖ ≤ K) (hB : ∀ p ∈ Ioc (0 : ℝ) 1, ‖B p‖ ≤ K) (h : Wav k al be A B)
    (hk : cexp (-(I * k * ((2 * Real.pi : ℝ) : ℂ))) * (-1) ^ (al + be) = 1) :
    Wav k (al + 1) (be + 1) (fun p => -(1 / 2) * ((1 + ((al + be : ℕ) : ℂ) / 2 + I * p) / zz (al + be) p) * A p) (fun p => -(1 / 2) * B p) := by
  intro N n
  set S := al + be with hS
  -- the derivative of the wave
  let w' : ℝ → ℝ → ℕ → ℂ := fun p t n => -(I * p) * (A p * cexp ((-1 : ℝ) * (I * p * t)) * xe be al n) + I * p * (B p * cexp ((1 : ℝ) * (I * p * t)) * xe al be n)
  have hw' : ∀ p t n, HasDerivAt (fun t => ws al be A B p t n) (w' p t n) t := fun p t n => by
    refine ((((hasDerivAt_exp_wave (-1) p t).const_mul (A p)).mul_const (xe be al n : ℂ)).fun_add
      (((hasDerivAt_exp_wave 1 p t).const_mul (B p)).mul_const (xe al be n : ℂ))).congr_deriv ?_
    simp only [w']; push_cast; ring
  have hd' : ∀ n, Cl (1 / 2) N fun p t => psiT al be k p t n - w' p t n := fun n =>
    (h (N + 1) n).der fun p _ t _ => (hasDerivAt_psi p n t).fun_sub (hw' p t n)
  have hws : ∀ n, Cl 0 N fun p t => ws al be A B p t n := fun n => by
    refine ((((cl_wave (-1) (by simp) N).const_mul hA).num_mul (xe be al n : ℂ)).add (((cl_wave 1 (by simp) N).const_mul hB).num_mul (xe al be n : ℂ))).congr fun p _ t _ => ?_
    rw [ws]; ring
  have ha : ∀ n, Cl 0 N fun p t => psi al be k p t n := fun n => (((h N n).weak (by norm_num : (0 : ℝ) ≤ 1 / 2)).add (hws n)).congr fun p _ t _ => by ring
  -- shifts
  have hsh : ∀ {w : ℝ} {a : ℝ → ℝ → ℕ → ℂ}, (∀ n, Cl w N fun p t => a p t n) → ∀ n, Cl w N fun p t => sh (a p t) n := fun {w a} h n => by
    rcases n with _ | n
    · exact cl_zero w N
    · exact h n
  have hZ : ∀ n, Cl 0 N fun p t => sZ S (psi al be k p t) n := fun n => (ha n).num_mul _
  have hP : ∀ n, Cl 0 N fun p t => sP S (psi al be k p t) n := fun n =>
    (hsh (a := fun p t => sV S (psi al be k p t)) (fun n => (ha n).num_mul _) n).sub (((ha (n + 1)).num_mul (n + 1)).congr fun p _ t _ => by rw [sU]; ring)
  obtain ⟨T1, T2, T3⟩ := cl_hyp N
  have half : ∀ {f g : ℝ → ℝ → ℂ}, Cl (1 / 2) N f → Cl 0 N g → Cl (1 / 2) N fun p t => f p t * g p t := fun hf hg => by
    have := hf.mul hg; rwa [add_zero] at this
  have D : ∀ {w : ℝ} {a : ℝ → ℝ → ℕ → ℂ}, (∀ n, Cl w N fun p t => a p t n) → Cl w N fun p t => sh (sh (a p t)) n - a p t n := fun h => (hsh (hsh h) n).sub (h n)
  have s1 := D (a := fun p t n => psiT al be k p t n - w' p t n) hd'
  have s2 := (D (a := fun p t n => psi al be k p t n - ws al be A B p t n) (h N)).num_mul (1 + S / 2 : ℂ)
  have s3 := half T1 (D (a := fun p t => psi al be k p t) ha)
  have s4 := half T3 (((hsh (hsh ha) n).add (ha n)).num_mul (k : ℂ))
  have s5 := half T2 (((hsh (hsh hZ) n).add (hZ n)).num_mul (1 / 2 : ℂ))
  have s6 := half T1 (hsh hP n)
  refine (((((s1.sub s2).sub s3).add s4).sub s5).sub s6 |>.const_mul (c := fun p => (2 * zz S p)⁻¹) (K := 1) fun p _ => norm_two_zz S p).congr fun p _ t ht => ?_
  have hz := zz_ne S p
  have hr := psi_raise (k := k) (al := al) (be := be) hk p ht n
  have hi := raise_inf S (psi al be k p t) n
  rw [← hS] at hr
  have e1 : ∀ (u v : ℕ → ℂ), sh (sh fun n => u n - v n) n = sh (sh u) n - sh (sh v) n := fun u v => by rcases n with _ | _ | n <;> simp [sh]
  have e2 : sh (sh (w' p t)) n = -(I * p) * (A p * cexp ((-1 : ℝ) * (I * p * t)) * sh (sh fun m => (xe be al m : ℂ)) n) + I * p * (B p * cexp ((1 : ℝ) * (I * p * t)) * sh (sh fun m => (xe al be m : ℂ)) n) := by
    rcases n with _ | _ | n <;> simp [sh, w']
  have e3 : sh (sh (ws al be A B p t)) n = A p * cexp ((-1 : ℝ) * (I * p * t)) * sh (sh fun m => (xe be al m : ℂ)) n + B p * cexp ((1 : ℝ) * (I * p * t)) * sh (sh fun m => (xe al be m : ℂ)) n := by
    rcases n with _ | _ | n <;> simp [sh, ws]
  have e6 : ∀ A' B' : ℝ → ℂ, ws (al + 1) (be + 1) A' B' p t n = A' p * cexp ((-1 : ℝ) * (I * p * t)) * (sh (sh fun m => (xe be al m : ℂ)) n - xe be al n) +
      B' p * cexp ((1 : ℝ) * (I * p * t)) * (sh (sh fun m => (xe al be m : ℂ)) n - xe al be n) := fun A' B' => by rw [ws, xe_raise, xe_raise]
  rw [show psi (al + 1) (be + 1) k p t n = (2 * zz S p)⁻¹ * (2 * zz S p * psi (al + 1) (be + 1) k p t n) by field_simp, hr, e6]
  have e4 : -(1 / 2) * ((1 + (S : ℂ) / 2 + I * p) / zz S p) = (2 * zz S p)⁻¹ * -(1 + (S : ℂ) / 2 + I * p) := by field_simp
  have e5 : (-(1 / 2) : ℂ) = (2 * zz S p)⁻¹ * -zz S p := by field_simp
  rw [e4, e1, e1, e2, e3, show (-(1 / 2) : ℂ) * B p = (2 * zz S p)⁻¹ * -zz S p * B p by rw [← e5]]
  simp only [w', ws, zz]
  generalize (2 * (1 + (S : ℂ) / 2 - I * p))⁻¹ = q
  linear_combination (-q) * hi

end TwoReflections.Right.Ode

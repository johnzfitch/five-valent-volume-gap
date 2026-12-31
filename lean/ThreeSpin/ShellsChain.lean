/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Section 6.3: the integer chains of the checker
compute the links `h (i + 1) / h i` of the monic orthogonal polynomials.
-/
import ThreeSpin.ShellsRow

namespace ThreeSpin.Sh

open Finset

/-! ### Sums over the nonnegative nodes -/

theorem half_succ (b : ℕ) : half (b + 2) = half b ++ [b + 2] := by
  unfold half
  rw [show (b + 2) / 2 + 1 = b / 2 + 1 + 1 by omega, List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil, Nat.add_mod_right]
  congr 2
  omega

theorem mem_half {b x : ℕ} (h : x ∈ half b) : x ≤ b ∧ x % 2 = b % 2 := by
  unfold half at h
  simp only [List.mem_map, List.mem_range] at h
  omega

theorem dbl_cast (x w : ℕ) : ((dbl x w : ℕ) : ℚ) = (dbl x 1 : ℕ) * w := by
  cases x <;> simp [dbl]

theorem dbl_pos (x : ℕ) : 0 < dbl x 1 := by cases x <;> simp [dbl]

theorem sum_half (f : ℤ → ℚ) : ∀ b : ℕ, (∀ x : ℕ, x ≤ b → x % 2 = b % 2 → f (-x) = f x) →
    ∑ x ∈ nodes b, f x = ((half b).map fun x : ℕ => ((dbl x 1 : ℕ) : ℚ) * f x).sum := by
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hf
    rw [sum_nodes]
    match b, ih, hf with
    | 0, _, _ => simp [half, dbl]
    | 1, _, hf =>
      have := hf 1 (by omega) rfl
      simp only [sum_range_succ, range_zero, sum_empty, half, dbl]
      norm_num at this ⊢
      rw [this]; ring
    | b + 2, ih, hf =>
      have h1 := ih b (by omega) fun x h1 h2 => hf x (by omega) (by omega)
      have h2 := hf (b + 2) le_rfl rfl
      rw [half_succ, List.map_append, List.sum_append, ← h1, sum_nodes, sum_range_succ, sum_range_succ']
      have e1 : ∀ i ∈ range (b + 1), f (2 * ((i + 1 : ℕ) : ℤ) - ((b + 2 : ℕ) : ℤ)) = f (2 * (i : ℤ) - b) := by
        intro i _; congr 1; push_cast; ring
      rw [sum_congr rfl e1]
      have e2 : 2 * ((0 : ℕ) : ℤ) - ((b + 2 : ℕ) : ℤ) = -((b + 2 : ℕ) : ℤ) := by push_cast; ring
      have e3 : 2 * ((b + 1 + 1 : ℕ) : ℤ) - ((b + 2 : ℕ) : ℤ) = ((b + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [e2, e3, h2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dbl]
      push_cast
      ring

/-! ### Lists that represent functions on the nodes -/

/-- `l` lists the values of `f` at `xs`. -/
def RepZ (xs : List ℕ) (l : List ℤ) (f : ℕ → ℚ) : Prop := l.map (fun z : ℤ => (z : ℚ)) = xs.map f
def RepN (xs : List ℕ) (l : List ℕ) (f : ℕ → ℚ) : Prop := l.map (fun z : ℕ => (z : ℚ)) = xs.map f

theorem sq_cast (q : ℤ) : ((sq q : ℕ) : ℚ) = (q : ℚ) ^ 2 := by
  cases q with
  | ofNat n => simp [sq, pow_two]
  | negSucc n => simp only [sq, Nat.mul_eq, Int.cast_negSucc]; push_cast; ring

theorem nrm_rep {ω f : ℕ → ℚ} : ∀ (xs ws : List ℕ) (qs : List ℤ), RepN xs ws ω → RepZ xs qs f →
    ((nrm ws qs : ℕ) : ℚ) = (xs.map fun x => ω x * f x ^ 2).sum := by
  intro xs
  induction xs with
  | nil => intro ws qs h1 h2; cases ws <;> simp_all [RepN, nrm]
  | cons x xs ih =>
    intro ws qs h1 h2
    cases ws with
    | nil => simp [RepN] at h1
    | cons w ws =>
      cases qs with
      | nil => simp [RepZ] at h2
      | cons q qs =>
        simp only [RepN, RepZ, List.map_cons, List.cons.injEq] at h1 h2
        have e : nrm (w :: ws) (q :: qs) = w * sq q + nrm ws qs := rfl
        rw [e, Nat.cast_add, Nat.cast_mul, sq_cast, ih _ _ h1.2 h2.2, List.map_cons, List.sum_cons, h1.1, h2.1]

theorem sumN_rep {ω : ℕ → ℚ} : ∀ (xs ws : List ℕ), RepN xs ws ω → ((sumN ws : ℕ) : ℚ) = (xs.map ω).sum := by
  intro xs
  induction xs with
  | nil => intro ws h1; cases ws <;> simp_all [RepN, sumN]
  | cons x xs ih =>
    intro ws h1
    cases ws with
    | nil => simp [RepN] at h1
    | cons w ws =>
      simp only [RepN, List.map_cons, List.cons.injEq] at h1
      have e : sumN (w :: ws) = w + sumN ws := rfl
      rw [e, Nat.cast_add, ih _ h1.2, List.map_cons, List.sum_cons, h1.1]

theorem mulLN_rep {ω f : ℕ → ℚ} : ∀ (xs ws qs : List ℕ), RepN xs ws ω → RepN xs qs f →
    RepN xs (mulLN ws qs) (fun x => ω x * f x) := by
  intro xs
  induction xs with
  | nil => intro ws qs h1 h2; cases ws <;> simp_all [RepN, mulLN]
  | cons x xs ih =>
    intro ws qs h1 h2
    cases ws with
    | nil => simp [RepN] at h1
    | cons w ws =>
      cases qs with
      | nil => simp [RepN] at h2
      | cons q qs =>
        simp only [RepN, List.map_cons, List.cons.injEq] at h1 h2
        have e : mulLN (w :: ws) (q :: qs) = (w * q) :: mulLN ws qs := rfl
        have := ih _ _ h1.2 h2.2
        simp only [RepN] at this
        simp only [RepN, e, List.map_cons, this, Nat.cast_mul, h1.1, h2.1]

/-- a longer first list does not matter -/
theorem mulLN_append (l l' : List ℕ) : ∀ ys : List ℕ, ys.length ≤ l.length → mulLN (l ++ l') ys = mulLN l ys := by
  induction l with
  | nil =>
    intro ys h
    have : ys = [] := List.length_eq_zero_iff.1 (by simpa using h)
    subst this
    cases l' <;> rfl
  | cons x l ih =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys =>
      have e : mulLN (x :: l ++ l') (y :: ys) = (x * y) :: mulLN (l ++ l') ys := rfl
      have e' : mulLN (x :: l) (y :: ys) = (x * y) :: mulLN l ys := rfl
      rw [e, e', ih _ (by simpa using h)]

theorem comb2_eq (e f : ℕ) (q p : ℤ) : comb2 e f q p = e * q - f * p := by
  cases q <;> cases p <;>
    simp only [comb2, Int.subNatNat_eq_coe, Int.negOfNat_eq, Nat.mul_eq, Nat.add_eq, Int.ofNat_eq_natCast,
      Int.negSucc_eq, Nat.succ_eq_add_one] <;> push_cast <;> ring

theorem stepL_rep {f g : ℕ → ℚ} (e c : ℕ) : ∀ (xs : List ℕ) (qs ps : List ℤ), RepZ xs qs f → RepZ xs ps g →
    RepZ xs (stepL e c xs qs ps) (fun x => e * x * f x - c * g x) := by
  intro xs
  induction xs with
  | nil => intro qs ps _ _; rfl
  | cons x xs ih =>
    intro qs ps h1 h2
    cases qs with
    | nil => simp [RepZ] at h1
    | cons q qs =>
      cases ps with
      | nil => simp [RepZ] at h2
      | cons p ps =>
        simp only [RepZ, List.map_cons, List.cons.injEq] at h1 h2
        have e' : stepL e c (x :: xs) (q :: qs) (p :: ps) = comb2 (e * x) c q p :: stepL e c xs qs ps := rfl
        have := ih _ _ h1.2 h2.2
        simp only [RepZ] at this
        simp only [RepZ, e', List.map_cons, this, comb2_eq, ← h1.1, ← h2.1]
        push_cast; rfl

/-! ### The links -/

/-- `l` lists the links `norm (i + 1) / norm i`, `norm (i + 2) / norm (i + 1)`, … -/
def LinksOK (norm : ℕ → ℚ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | i, w :: l => norm (i + 1) * w.2 = w.1 * norm i ∧ (0 < w.1 → LinksOK norm (i + 1) l)

theorem chain_length (xs W : List ℕ) : ∀ n p q e H, (chain xs W n p q e H).length = n := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro p q e H
    have E : ∃ w p' q' e' H', chain xs W (n + 1) p q e H = w :: chain xs W n p' q' e' H' := by
      simp only [chain, fN_eq, fL_eq]
      exact ⟨_, _, _, _, _, rfl⟩
    obtain ⟨w, p', q', e', H', E⟩ := E
    rw [E, List.length_cons, ih]

theorem chain_sound {xs W : List ℕ} {ω norm : ℕ → ℚ} {Pf : ℕ → ℕ → ℚ} (hW : RepN xs W ω)
    (hn : ∀ i, norm i = (xs.map fun x => ω x * Pf i x ^ 2).sum)
    (hP : ∀ i x, Pf (i + 2) x = x * Pf (i + 1) x - norm (i + 1) / norm i * Pf i x) :
    ∀ n i p q (e H0 : ℕ) (α : ℚ), 0 < α → 0 < e → 0 < norm i → RepZ xs p (fun x => α * Pf i x) →
      RepZ xs q (fun x => α * e * Pf (i + 1) x) → (H0 : ℚ) = α ^ 2 * norm i →
      LinksOK norm i (chain xs W n p q e H0) := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro i p q e H0 α hα he hi hp hq hH
    set H := nrm W q with hHd
    set G := e * e * H0 with hG
    set g := Nat.gcd H G with hg
    set wn := H / g with hwn
    set wd := G / g with hwd
    set gg := Nat.gcd wd e with hgg
    have E : chain xs W (n + 1) p q e H0 = (wn, wd) ::
        chain xs W n q (stepL (wd / gg) (wn * (e / gg)) xs q p) (wd / gg) H := by
      simp only [chain, fN_eq, fL_eq]
      rfl
    have heq : (0 : ℚ) < e := by exact_mod_cast he
    have hHq : (H : ℚ) = (α * e) ^ 2 * norm (i + 1) := by
      rw [hHd, nrm_rep xs W q hW hq, hn, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      ring
    have hGq : (G : ℚ) = (α * e) ^ 2 * norm i := by
      rw [hG]; push_cast; rw [hH]; ring
    have hG0 : 0 < G := by
      have : (0 : ℚ) < G := by rw [hGq]; positivity
      exact_mod_cast this
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hG0
    have h1 : (wn : ℚ) * g = H := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left H G)
    have h2 : (wd : ℚ) * g = G := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right H G)
    have hgq : (0 : ℚ) < g := by exact_mod_cast hg0
    have hrel : norm (i + 1) * wd = wn * norm i := by
      have h3 : (g * (α * e) ^ 2) * (norm (i + 1) * wd) = (g * (α * e) ^ 2) * (wn * norm i) := by
        calc _ = ((α * e) ^ 2 * norm (i + 1)) * (wd * g) := by ring
          _ = (wn * g) * ((α * e) ^ 2 * norm i) := by rw [h2, ← hHq, h1, ← hGq]
          _ = _ := by ring
      exact mul_left_cancel₀ (by positivity) h3
    rw [E]
    refine ⟨hrel, fun hpos => ?_⟩
    have hpos : (0 : ℚ) < wn := by exact_mod_cast hpos
    have hwd0 : (0 : ℚ) < wd := by
      have : (0 : ℚ) < wd * g := by rw [h2]; exact_mod_cast hG0
      exact pos_of_mul_pos_left this hgq.le
    have hn1 : 0 < norm (i + 1) := by
      have : 0 < norm (i + 1) * wd := by rw [hrel]; positivity
      exact pos_of_mul_pos_left this hwd0.le
    have hgg0 : 0 < gg := Nat.gcd_pos_of_pos_right _ he
    have hggq : (0 : ℚ) < gg := by exact_mod_cast hgg0
    have h4 : ((wd / gg : ℕ) : ℚ) * gg = wd := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left wd e)
    have h5 : ((e / gg : ℕ) : ℚ) * gg = e := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right wd e)
    have h6 : (0 : ℚ) < ((wd / gg : ℕ) : ℚ) := by
      have : (0 : ℚ) < ((wd / gg : ℕ) : ℚ) * gg := by rw [h4]; exact hwd0
      exact pos_of_mul_pos_left this hggq.le
    refine ih (i + 1) q _ (wd / gg) H (α * e) (by positivity) (by exact_mod_cast h6) hn1 hq ?_ hHq
    have hs := stepL_rep (wd / gg) (wn * (e / gg)) xs q p hq hp
    unfold RepZ at hs ⊢
    rw [hs]
    refine List.map_congr_left fun x _ => ?_
    have h7 : ((wn * (e / gg) : ℕ) : ℚ) = ((wd / gg : ℕ) : ℚ) * e * (norm (i + 1) / norm i) := by
      rw [Nat.cast_mul, ← mul_div_assoc, eq_div_iff hi.ne']
      refine mul_right_cancel₀ hggq.ne' ?_
      calc _ = (((e / gg : ℕ) : ℚ) * gg) * (wn * norm i) := by ring
        _ = (((wd / gg : ℕ) : ℚ) * gg) * e * norm (i + 1) := by rw [h5, ← hrel, h4]; ring
        _ = _ := by ring
    rw [h7, hP]
    ring

theorem links_sound {xs W : List ℕ} {ω norm : ℕ → ℚ} {Pf : ℕ → ℕ → ℚ} (hW : RepN xs W ω)
    (hn : ∀ i, norm i = (xs.map fun x => ω x * Pf i x ^ 2).sum)
    (hP : ∀ i x, Pf (i + 2) x = x * Pf (i + 1) x - norm (i + 1) / norm i * Pf i x)
    (h0 : ∀ x, Pf 0 x = 1) (h1 : ∀ x, Pf 1 x = x) (hpos : 0 < norm 0) (n : ℕ) :
    LinksOK norm 0 (links xs W n) := by
  have hone : RepZ xs (ones xs) (fun x => 1 * Pf 0 x) := by
    unfold RepZ ones; simp [h0]
  refine chain_sound hW hn hP n 0 _ _ 1 _ 1 one_pos one_pos hpos hone ?_ ?_
  · unfold RepZ; simp [h1]
  · rw [nrm_rep xs W _ hW hone, hn]; simp

/-! ### The orthogonal polynomials -/

theorem monicOP_rec (N : Finset ℤ) (W : ℤ → ℚ) (i : ℕ) (x : ℤ) : monicOP N W (i + 2) x =
    x * monicOP N W (i + 1) x - normOP N W (i + 1) / normOP N W i * monicOP N W i x := rfl

theorem monicOP_neg (N : Finset ℤ) (W : ℤ → ℚ) (x : ℤ) : ∀ i, monicOP N W i (-x) = (-1) ^ i * monicOP N W i x ∧
    monicOP N W (i + 1) (-x) = (-1) ^ (i + 1) * monicOP N W (i + 1) x := by
  intro i
  induction i with
  | zero => constructor <;> simp [monicOP]
  | succ i ih =>
    refine ⟨ih.2, ?_⟩
    rw [monicOP_rec, monicOP_rec, ih.1, ih.2]
    push_cast; ring

/-- The checked links for a weight that is even on the nodes. -/
theorem links_op {b : ℕ} {W : ℤ → ℚ} {l : List ℕ} (hev : ∀ x : ℕ, x ≤ b → x % 2 = b % 2 → W (-x) = W x)
    (hl : RepN (half b) l fun x => (dbl x 1 : ℕ) * W x) (hpos : 0 < normOP (nodes b) W 0) (n : ℕ) :
    LinksOK (normOP (nodes b) W) 0 (links (half b) l n) := by
  refine links_sound (Pf := fun i x => monicOP (nodes b) W i x) hl (fun i => ?_) (fun i x => ?_)
    (fun x => rfl) (fun x => by simp [monicOP]) hpos n
  · unfold normOP
    rw [sum_half _ b]
    · congr 1
      refine List.map_congr_left fun x _ => ?_
      ring
    · intro x h1 h2
      rw [hev x h1 h2, (monicOP_neg _ _ _ i).1, mul_pow, ← pow_mul, mul_comm i 2, pow_mul]
      norm_num
  · rw [monicOP_rec]; simp

end ThreeSpin.Sh

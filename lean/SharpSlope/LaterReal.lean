/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: what the tests of `LaterCode` say on
real numbers. Each named intermediate value of the program `prog` is a field of `Vals`.
-/
import SharpSlope.LaterSound

namespace SharpSlope.Later

section steps
variable {a b : ℝ} {k : ℝ → Prop}
theorem e_add (h : rlOps.add a b k) : k (a + b) := h
theorem n_add (h : rlOps.add a b k) : ∃ y, y = a + b ∧ k y := ⟨_, rfl, h⟩
theorem e_sub (h : rlOps.sub a b k) : k (a - b) := h
theorem n_sub (h : rlOps.sub a b k) : ∃ y, y = a - b ∧ k y := ⟨_, rfl, h⟩
theorem e_mul (h : rlOps.mul a b k) : k (a * b) := h
theorem n_mul (h : rlOps.mul a b k) : ∃ y, y = a * b ∧ k y := ⟨_, rfl, h⟩
theorem e_sq (h : rlOps.sq a k) : k (a ^ 2) := h
theorem n_sq (h : rlOps.sq a k) : ∃ y, y = a ^ 2 ∧ k y := ⟨_, rfl, h⟩
theorem e_inv (h : rlOps.inv a k) : k (a⁻¹) := h
theorem n_inv (h : rlOps.inv a k) : ∃ y, y = a⁻¹ ∧ k y := ⟨_, rfl, h⟩
theorem e_sqrt (h : rlOps.sqrt a k) : k (√a) := h
theorem n_sqrt (h : rlOps.sqrt a k) : ∃ y, y = √a ∧ k y := ⟨_, rfl, h⟩
theorem e_addc {m : ℤ} (h : rlOps.addc m a k) : k (a + m) := h
theorem n_addc {m : ℤ} (h : rlOps.addc m a k) : ∃ y, y = a + m ∧ k y := ⟨_, rfl, h⟩
theorem e_subc {m : ℤ} (h : rlOps.subc m a k) : k (m - a) := h
theorem n_subc {m : ℤ} (h : rlOps.subc m a k) : ∃ y, y = m - a ∧ k y := ⟨_, rfl, h⟩
theorem e_mulc {m : ℕ} (h : rlOps.mulc m a k) : k (m * a) := h
theorem n_mulc {m : ℕ} (h : rlOps.mulc m a k) : ∃ y, y = m * a ∧ k y := ⟨_, rfl, h⟩
theorem e_divc {m : ℕ} (h : rlOps.divc m a k) : k (a / (m + 1)) := h
theorem n_divc {m : ℕ} (h : rlOps.divc m a k) : ∃ y, y = a / (m + 1) ∧ k y := ⟨_, rfl, h⟩
end steps

/-- The named values of the program `prog` at `(n, x, z)`, and its tests. -/
structure Vals (fb : Bool) (n x z : ℝ) where
  (a y y2 x2 w nw h a2 ia2 d0 d dm0 dm n1 b2 b e2 e ib2 l w1 L e1 q1 b1 b3 b7 s3 e30 e3 Q A hn hn1 v V aa g nQ V2 ag
    pg p p_ sh ish ad l0 G J F C K W r r1 vm V1 vv H vF vvm WV Vm D0 D1 D2 I0 V3 S1 S2 S0 FJ N1 N0 : ℝ)
  q_a : a = (n * x)
  q_y : y = (z ^ 2)
  q_y2 : y2 = (y ^ 2)
  q_x2 : x2 = (x ^ 2)
  q_w : w = (x2 * y2)
  q_nw : nw = (n * w)
  q_h : h = (a + ((1 : ℤ) : ℝ))
  q_a2 : a2 = (a + ((2 : ℤ) : ℝ))
  q_ia2 : ia2 = (a2)⁻¹
  q_d0 : d0 = ((((2 : ℤ) : ℝ) - nw) * ia2)
  q_d : d = (d0 / (((1 : ℕ) : ℝ) + 1))
  q_dm0 : dm0 = ((((2 : ℤ) : ℝ) - nw) * ((((2 : ℤ) : ℝ) - a))⁻¹)
  q_dm : dm = (dm0 / (((1 : ℕ) : ℝ) + 1))
  q_n1 : n1 = (((1 : ℤ) : ℝ) - n)
  q_b2 : b2 = (√n1)
  q_b : b = (√b2)
  q_e2 : e2 = (√(((1 : ℤ) : ℝ) - nw))
  q_e : e = (√e2)
  q_ib2 : ib2 = (b2)⁻¹
  q_l : l = (e2 * ib2)
  q_w1 : w1 = (((1 : ℤ) : ℝ) - w)
  q_L : L = (w1 * ((n1 * (l + ((1 : ℤ) : ℝ))))⁻¹)
  q_e1 : e1 = (e + ((1 : ℤ) : ℝ))
  q_q1 : q1 = (w * ((e1 + e2) * ((e1 * (e2 + ((1 : ℤ) : ℝ))))⁻¹))
  q_b1 : b1 = (b + ((1 : ℤ) : ℝ))
  q_b3 : b3 = (b2 * b)
  q_b7 : b7 = (b3 * n1)
  q_s3 : s3 = (b1 + b2)
  q_e30 : e30 = (e * e2)
  q_e3 : e3 = (e30)⁻¹
  q_Q : Q = ((q1 + (((n1 * s3) + (s3 + b3)) * (((b1 * (b2 + ((1 : ℤ) : ℝ))) * b7))⁻¹)) * e3)
  pos1 : 0 < Q
  q_A : A = (((((2 : ℤ) : ℝ) - ((n1 * w) + n)) + (y2 * h)) * ia2)
  q_hn : hn = (n / (((1 : ℕ) : ℝ) + 1))
  q_hn1 : hn1 = (hn + ((1 : ℤ) : ℝ))
  q_v : v = ((A + (y * (√((n - ((hn1 ^ 2) * w)) + ((2 : ℤ) : ℝ))))) / (((1 : ℕ) : ℝ) + 1))
  q_V : V = (x * v)
  q_aa : aa = (a ^ 2)
  q_g : g = ((((((3 : ℤ) : ℝ) - (aa / (((1 : ℕ) : ℝ) + 1))) * y2) + (((n1 * w) + n) + ((-2 : ℤ) : ℝ))) * ((((4 : ℤ)
    : ℝ) - aa))⁻¹)
  q_nQ : nQ = (n * Q)
  q_V2 : V2 = (((2 : ℕ) : ℝ) * V)
  q_ag : ag = ((((1 : ℤ) : ℝ) - a) * g)
  q_pg : pg = (ag * (((nQ * ((V2 - ((a * x) * g)) + ((1 : ℤ) : ℝ))) / (((1 : ℕ) : ℝ) + 1)) + ((1 : ℤ) : ℝ)))
  q_p : p = ((v * ((Q * (v - n)) + ((-2 : ℤ) : ℝ))) - pg)
  q_p_ : p_ = ((Q * (((v + v) - n) - (a * ag))) + ((-2 : ℤ) : ℝ))
  q_sh : sh = (√h)
  q_ish : ish = (sh)⁻¹
  q_ad : ad = (a * d)
  q_l0 : l0 = (l * ((((1 : ℤ) : ℝ) - ad))⁻¹)
  q_G : G = ((l0 * ish) * (((sh + ((1 : ℤ) : ℝ)))⁻¹ - ((dm - d) * ((((1 : ℤ) : ℝ) - (a * dm)))⁻¹)))
  pos2 : 0 < G
  q_J : J = (l0 * d)
  q_F : F = (L + (x * J))
  q_C : C = ((((20 : ℕ) : ℝ) * (z * ish)) / (((2 : ℕ) : ℝ) + 1))
  q_K : K = (Q * h)
  q_W : W = (C * K)
  q_r : r = ((C * p) - G)
  q_r1 : r1 = (C * p_)
  q_vm : vm = (v - (n * d))
  q_V1 : V1 = (V + ((1 : ℤ) : ℝ))
  q_vv : vv = (v + vm)
  q_H : H = ((x * vv) + V1)
  q_vF : vF = (vm * F)
  q_vvm : vvm = (v * vm)
  q_WV : WV = (W * V1)
  q_Vm : Vm = (((1 : ℤ) : ℝ) - V)
  q_D0 : D0 = (((V1 * (V1 * J)) + (Vm * vF)) + (WV * vvm))
  q_D1 : D1 = (((((2 : ℕ) : ℝ) * (x * (V1 * J))) + (((ad - V2) + ((1 : ℤ) : ℝ)) * F)) + (W * ((x * vvm) + (V1 *
    vv))))
  q_D2 : D2 = ((W * H) - (x * L))
  q_I0 : I0 = (vF + (Vm * J))
  q_V3 : V3 = (((3 : ℕ) : ℝ) * V)
  q_S1 : S1 = (v * (V3 + ((2 : ℤ) : ℝ)))
  q_S2 : S2 = (V3 + ((1 : ℤ) : ℝ))
  q_S0 : S0 = ((v ^ 2) * V1)
  q_FJ : FJ = (F * J)
  q_N1 : N1 = ((((W * ((S1 * I0) + (S0 * L))) + (((4 : ℕ) : ℝ) * FJ)) + (r * D1)) + (r1 * D0))
  pos3 : 0 < N1
  pos4 : 0 < ((((K * (((S2 * I0) + (S1 * L)) - (G * H))) + (p * D2)) + (p_ * D1)) + (Q * D0))
  pos5 : 0 < (((K * (((r * x) + (x * I0)) + (S2 * L))) + (p_ * D2)) + (Q * D1))
  pos6 : 0 < ((p_ * x) + (Q * H))
  q_N0 : N0 = (((r * D0) + (((4 : ℕ) : ℝ) * (v * FJ))) + (W * (S0 * I0)))
  fin0 : fb = false → 0 < N0
  fin1 : fb = true → 0 < ((C * ((((nQ * v) * V1) + pg) + (((2 : ℕ) : ℝ) * v))) + G) ∧ 0 < (((C * ((((nQ * v) * V1) +
    pg) + (((2 : ℕ) : ℝ) * v))) + G) * ((W * vvm) + I0)) ∧ 0 < (N0 + (((((C * ((((nQ * v) * V1) + pg) + (((2 : ℕ) :
    ℝ) * v))) + G) * ((W * vvm) + I0)) * (((((20 : ℕ) : ℝ) * (x * A)) - (((19 : ℕ) : ℝ) * V)) + ((-1 : ℤ) : ℝ))) /
    (((99 : ℕ) : ℝ) + 1))) ∧ 0 < (N1 - ((((19 : ℕ) : ℝ) * ((((C * ((((nQ * v) * V1) + pg) + (((2 : ℕ) : ℝ) * v))) +
    G) * ((W * vvm) + I0)) * x)) / (((99 : ℕ) : ℝ) + 1)))

set_option maxHeartbeats 800000 in
theorem vals {fb : Bool} {n x z : ℝ} (hyp : prog rlOps fb n x z) : Nonempty (Vals fb n x z) := by
  unfold prog at hyp
  obtain ⟨a, q_a, hyp⟩ := n_mul hyp
  obtain ⟨y, q_y, hyp⟩ := n_sq hyp
  obtain ⟨y2, q_y2, hyp⟩ := n_sq hyp
  obtain ⟨x2, q_x2, hyp⟩ := n_sq hyp
  obtain ⟨w, q_w, hyp⟩ := n_mul hyp
  obtain ⟨nw, q_nw, hyp⟩ := n_mul hyp
  obtain ⟨h, q_h, hyp⟩ := n_addc hyp
  replace hyp := e_subc hyp
  obtain ⟨a2, q_a2, hyp⟩ := n_addc hyp
  obtain ⟨ia2, q_ia2, hyp⟩ := n_inv hyp
  obtain ⟨d0, q_d0, hyp⟩ := n_mul hyp
  obtain ⟨d, q_d, hyp⟩ := n_divc hyp
  replace hyp := e_subc hyp
  replace hyp := e_inv hyp
  obtain ⟨dm0, q_dm0, hyp⟩ := n_mul hyp
  obtain ⟨dm, q_dm, hyp⟩ := n_divc hyp
  obtain ⟨n1, q_n1, hyp⟩ := n_subc hyp
  obtain ⟨b2, q_b2, hyp⟩ := n_sqrt hyp
  obtain ⟨b, q_b, hyp⟩ := n_sqrt hyp
  replace hyp := e_subc hyp
  obtain ⟨e2, q_e2, hyp⟩ := n_sqrt hyp
  obtain ⟨e, q_e, hyp⟩ := n_sqrt hyp
  obtain ⟨ib2, q_ib2, hyp⟩ := n_inv hyp
  obtain ⟨l, q_l, hyp⟩ := n_mul hyp
  replace hyp := e_addc hyp
  replace hyp := e_mul hyp
  replace hyp := e_inv hyp
  obtain ⟨w1, q_w1, hyp⟩ := n_subc hyp
  obtain ⟨L, q_L, hyp⟩ := n_mul hyp
  obtain ⟨e1, q_e1, hyp⟩ := n_addc hyp
  replace hyp := e_addc hyp
  replace hyp := e_mul hyp
  replace hyp := e_inv hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  obtain ⟨q1, q_q1, hyp⟩ := n_mul hyp
  obtain ⟨b1, q_b1, hyp⟩ := n_addc hyp
  replace hyp := e_addc hyp
  replace hyp := e_mul hyp
  obtain ⟨b3, q_b3, hyp⟩ := n_mul hyp
  obtain ⟨b7, q_b7, hyp⟩ := n_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_inv hyp
  obtain ⟨s3, q_s3, hyp⟩ := n_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  obtain ⟨e30, q_e30, hyp⟩ := n_mul hyp
  obtain ⟨e3, q_e3, hyp⟩ := n_inv hyp
  obtain ⟨Q, q_Q, hyp⟩ := n_mul hyp
  obtain ⟨pos1, hyp⟩ := hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_subc hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  obtain ⟨A, q_A, hyp⟩ := n_mul hyp
  obtain ⟨hn, q_hn, hyp⟩ := n_divc hyp
  obtain ⟨hn1, q_hn1, hyp⟩ := n_addc hyp
  replace hyp := e_sq hyp
  replace hyp := e_mul hyp
  replace hyp := e_sub hyp
  replace hyp := e_addc hyp
  replace hyp := e_sqrt hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  obtain ⟨v, q_v, hyp⟩ := n_divc hyp
  obtain ⟨V, q_V, hyp⟩ := n_mul hyp
  obtain ⟨aa, q_aa, hyp⟩ := n_sq hyp
  replace hyp := e_divc hyp
  replace hyp := e_subc hyp
  replace hyp := e_mul hyp
  replace hyp := e_addc hyp
  replace hyp := e_add hyp
  replace hyp := e_subc hyp
  replace hyp := e_inv hyp
  obtain ⟨g, q_g, hyp⟩ := n_mul hyp
  obtain ⟨nQ, q_nQ, hyp⟩ := n_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  obtain ⟨V2, q_V2, hyp⟩ := n_mulc hyp
  replace hyp := e_sub hyp
  replace hyp := e_addc hyp
  replace hyp := e_mul hyp
  replace hyp := e_divc hyp
  replace hyp := e_addc hyp
  replace hyp := e_subc hyp
  obtain ⟨ag, q_ag, hyp⟩ := n_mul hyp
  obtain ⟨pg, q_pg, hyp⟩ := n_mul hyp
  replace hyp := e_sub hyp
  replace hyp := e_mul hyp
  replace hyp := e_addc hyp
  replace hyp := e_mul hyp
  obtain ⟨p, q_p, hyp⟩ := n_sub hyp
  replace hyp := e_add hyp
  replace hyp := e_sub hyp
  replace hyp := e_mul hyp
  replace hyp := e_sub hyp
  replace hyp := e_mul hyp
  obtain ⟨p_, q_p_, hyp⟩ := n_addc hyp
  obtain ⟨sh, q_sh, hyp⟩ := n_sqrt hyp
  obtain ⟨ish, q_ish, hyp⟩ := n_inv hyp
  obtain ⟨ad, q_ad, hyp⟩ := n_mul hyp
  replace hyp := e_subc hyp
  replace hyp := e_inv hyp
  obtain ⟨l0, q_l0, hyp⟩ := n_mul hyp
  replace hyp := e_addc hyp
  replace hyp := e_inv hyp
  replace hyp := e_sub hyp
  replace hyp := e_mul hyp
  replace hyp := e_subc hyp
  replace hyp := e_inv hyp
  replace hyp := e_mul hyp
  replace hyp := e_sub hyp
  replace hyp := e_mul hyp
  obtain ⟨G, q_G, hyp⟩ := n_mul hyp
  obtain ⟨pos2, hyp⟩ := hyp
  obtain ⟨J, q_J, hyp⟩ := n_mul hyp
  replace hyp := e_mul hyp
  obtain ⟨F, q_F, hyp⟩ := n_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_mulc hyp
  obtain ⟨C, q_C, hyp⟩ := n_divc hyp
  obtain ⟨K, q_K, hyp⟩ := n_mul hyp
  obtain ⟨W, q_W, hyp⟩ := n_mul hyp
  replace hyp := e_mul hyp
  obtain ⟨r, q_r, hyp⟩ := n_sub hyp
  obtain ⟨r1, q_r1, hyp⟩ := n_mul hyp
  replace hyp := e_mul hyp
  obtain ⟨vm, q_vm, hyp⟩ := n_sub hyp
  obtain ⟨V1, q_V1, hyp⟩ := n_addc hyp
  obtain ⟨vv, q_vv, hyp⟩ := n_add hyp
  replace hyp := e_mul hyp
  obtain ⟨H, q_H, hyp⟩ := n_add hyp
  obtain ⟨vF, q_vF, hyp⟩ := n_mul hyp
  obtain ⟨vvm, q_vvm, hyp⟩ := n_mul hyp
  obtain ⟨WV, q_WV, hyp⟩ := n_mul hyp
  obtain ⟨Vm, q_Vm, hyp⟩ := n_subc hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  obtain ⟨D0, q_D0, hyp⟩ := n_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_mulc hyp
  replace hyp := e_sub hyp
  replace hyp := e_addc hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  obtain ⟨D1, q_D1, hyp⟩ := n_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  obtain ⟨D2, q_D2, hyp⟩ := n_sub hyp
  replace hyp := e_mul hyp
  obtain ⟨I0, q_I0, hyp⟩ := n_add hyp
  obtain ⟨V3, q_V3, hyp⟩ := n_mulc hyp
  replace hyp := e_addc hyp
  obtain ⟨S1, q_S1, hyp⟩ := n_mul hyp
  obtain ⟨S2, q_S2, hyp⟩ := n_addc hyp
  replace hyp := e_sq hyp
  obtain ⟨S0, q_S0, hyp⟩ := n_mul hyp
  obtain ⟨FJ, q_FJ, hyp⟩ := n_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_mulc hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  obtain ⟨N1, q_N1, hyp⟩ := n_add hyp
  obtain ⟨pos3, hyp⟩ := hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_sub hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  obtain ⟨pos4, hyp⟩ := hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  obtain ⟨pos5, hyp⟩ := hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_add hyp
  obtain ⟨pos6, hyp⟩ := hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  replace hyp := e_mulc hyp
  replace hyp := e_add hyp
  replace hyp := e_mul hyp
  replace hyp := e_mul hyp
  obtain ⟨N0, q_N0, hyp⟩ := n_add hyp
  cases fb
  · obtain ⟨pos7, hyp⟩ := hyp
    exact ⟨⟨a, y, y2, x2, w, nw, h, a2, ia2, d0, d, dm0, dm, n1, b2, b, e2, e, ib2, l, w1, L, e1, q1, b1, b3, b7, s3, e30,
      e3, Q, A, hn, hn1, v, V, aa, g, nQ, V2, ag, pg, p, p_, sh, ish, ad, l0, G, J, F, C, K, W, r, r1, vm, V1, vv,
      H, vF, vvm, WV, Vm, D0, D1, D2, I0, V3, S1, S2, S0, FJ, N1, N0, q_a, q_y, q_y2, q_x2, q_w, q_nw, q_h, q_a2,
      q_ia2, q_d0, q_d, q_dm0, q_dm, q_n1, q_b2, q_b, q_e2, q_e, q_ib2, q_l, q_w1, q_L, q_e1, q_q1, q_b1, q_b3,
      q_b7, q_s3, q_e30, q_e3, q_Q, pos1, q_A, q_hn, q_hn1, q_v, q_V, q_aa, q_g, q_nQ, q_V2, q_ag, q_pg, q_p, q_p_,
      q_sh, q_ish, q_ad, q_l0, q_G, pos2, q_J, q_F, q_C, q_K, q_W, q_r, q_r1, q_vm, q_V1, q_vv, q_H, q_vF, q_vvm,
      q_WV, q_Vm, q_D0, q_D1, q_D2, q_I0, q_V3, q_S1, q_S2, q_S0, q_FJ, q_N1, pos3, pos4, pos5, pos6, q_N0, fun _ =>
      pos7, fun h => absurd h (by simp)⟩⟩
  · replace hyp := e_mul hyp
    replace hyp := e_mul hyp
    replace hyp := e_add hyp
    replace hyp := e_mulc hyp
    replace hyp := e_add hyp
    replace hyp := e_mul hyp
    replace hyp := e_add hyp
    obtain ⟨pos8, hyp⟩ := hyp
    replace hyp := e_mul hyp
    replace hyp := e_add hyp
    replace hyp := e_mul hyp
    obtain ⟨pos9, hyp⟩ := hyp
    replace hyp := e_mul hyp
    replace hyp := e_mulc hyp
    replace hyp := e_mulc hyp
    replace hyp := e_sub hyp
    replace hyp := e_addc hyp
    replace hyp := e_mul hyp
    replace hyp := e_divc hyp
    replace hyp := e_add hyp
    obtain ⟨pos10, hyp⟩ := hyp
    replace hyp := e_mul hyp
    replace hyp := e_mulc hyp
    replace hyp := e_divc hyp
    replace hyp := e_sub hyp
    obtain ⟨pos11, hyp⟩ := hyp
    exact ⟨⟨a, y, y2, x2, w, nw, h, a2, ia2, d0, d, dm0, dm, n1, b2, b, e2, e, ib2, l, w1, L, e1, q1, b1, b3, b7, s3, e30,
      e3, Q, A, hn, hn1, v, V, aa, g, nQ, V2, ag, pg, p, p_, sh, ish, ad, l0, G, J, F, C, K, W, r, r1, vm, V1, vv,
      H, vF, vvm, WV, Vm, D0, D1, D2, I0, V3, S1, S2, S0, FJ, N1, N0, q_a, q_y, q_y2, q_x2, q_w, q_nw, q_h, q_a2,
      q_ia2, q_d0, q_d, q_dm0, q_dm, q_n1, q_b2, q_b, q_e2, q_e, q_ib2, q_l, q_w1, q_L, q_e1, q_q1, q_b1, q_b3,
      q_b7, q_s3, q_e30, q_e3, q_Q, pos1, q_A, q_hn, q_hn1, q_v, q_V, q_aa, q_g, q_nQ, q_V2, q_ag, q_pg, q_p, q_p_,
      q_sh, q_ish, q_ad, q_l0, q_G, pos2, q_J, q_F, q_C, q_K, q_W, q_r, q_r1, q_vm, q_V1, q_vv, q_H, q_vF, q_vvm,
      q_WV, q_Vm, q_D0, q_D1, q_D2, q_I0, q_V3, q_S1, q_S2, q_S0, q_FJ, q_N1, pos3, pos4, pos5, pos6, q_N0, fun h =>
      absurd h (by simp), fun _ => ⟨pos8, pos9, pos10, pos11⟩⟩⟩

end SharpSlope.Later

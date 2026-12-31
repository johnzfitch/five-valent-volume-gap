/-
"The Volume Gap at Five-Valent Vertices", Appendix F (`appE_jtwo.tex`): the polynomial inequalities behind the ratio
conditions and the scalar sums of Lemma F.5. In shift variables every coefficient is nonnegative (generated).
-/
import Mathlib.Tactic

namespace VolumeGap

lemma poly_c1 {l u : ℝ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    16*(2+u+3+l)*(2*(2+u)+3) ≤ 5*((2+u+3+l)-2)*(((2+u)+4)*((2+u+3+l)+(2+u)+2)) := by
  have h : 0 ≤
    5*l^2*u + 30*l^2 + 15*l*u^2 + 118*l*u + 248*l + 10*u^3 + 103*u^2 + 313*u + 250 := by positivity
  refine le_of_sub_nonneg (h.trans (le_of_eq ?_))
  ring

lemma poly_c1b {l : ℝ} (hl : 0 ≤ l) :
    16*(5+l)*(2*1+3) ≤ 5*((5+l)-2)*((1+4)*((5+l)+1+2)) := by
  have h : 0 ≤
    25*l^2 + 195*l + 200 := by positivity
  refine le_of_sub_nonneg (h.trans (le_of_eq ?_))
  ring

lemma poly_s1 {m u : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) :
    (m+1+u)*(((m+1+u)+2)^2-(m+2)^2)*(2*(m+1+u)+5) ≤ ((m+1+u)+3)*(((m+1+u)+1)^2-(m)^2)*(2*(m+1+u)+3) := by
  have h : 0 ≤
    4*m^3 + 12*m^2*u + 32*m^2 + 8*m*u^2 + 54*m*u + 73*m + 9*u^2 + 45*u + 45 := by positivity
  refine le_of_sub_nonneg (h.trans (le_of_eq ?_))
  ring

lemma poly_s1z {u : ℝ} (hu : 0 ≤ u) :
    (u)*(((u)+2)^2-(0)^2)*(2*(u)+5) ≤ ((u)+3)*(((u)+1)^2-(0)^2)*(2*(u)+3) := by
  have h : 0 ≤
    1*u^2 + 7*u + 9 := by positivity
  refine le_of_sub_nonneg (h.trans (le_of_eq ?_))
  ring

lemma poly_s2 {m u : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) :
    (((m+1+u)+1)^2-(m+1)^2)*((m+1+u)+3)*(2*(m+1+u)+5) ≤ (((m+1+u)+3)^2-((m+1)+1)^2)*((m+1+u)+1)*(2*(m+1+u)+3) := by
  have h : 0 ≤
    4*m^3 + 4*m^2*u + 24*m^2 + 2*m*u^2 + 18*m*u + 47*m + 2*u^3 + 12*u^2 + 31*u + 36 := by positivity
  refine le_of_sub_nonneg (h.trans (le_of_eq ?_))
  ring

lemma poly_s3n {d l u : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ l) (hu : 0 ≤ u) :
    ((3+u+1+l)^2-(3+u)^2)*((3+u+1+l+2+d)^2-(3+u)^2)*(2*(3+u)^2) ≤ ((3+u+1+l)^2-((3+u)-1)^2)*((3+u+1+l+2+d)^2-((3+u)+1)^2)*(2*(3+u)^2+1) := by
  have h : 0 ≤
    1*d^2*l^2 + 2*d^2*l*u + 8*d^2*l + 4*d^2*u^3 + 34*d^2*u^2 + 100*d^2*u + 102*d^2 + 2*d*l^3 + 6*d*l^2*u +
      28*d*l^2 + 8*d*l*u^3 + 72*d*l*u^2 + 240*d*l*u + 300*d*l + 8*d*u^4 + 116*d*u^3 + 608*d*u^2 +
      1404*d*u + 1224*d + 1*l^4 + 4*l^3*u + 20*l^3 + 24*l^2*u + 92*l^2 + 8*l*u^3 + 72*l*u^2 + 264*l*u +
      376*l + 8*u^4 + 112*u^3 + 574*u^2 + 1316*u + 1158 := by positivity
  refine le_of_sub_nonneg (h.trans (le_of_eq ?_))
  ring

set_option maxHeartbeats 800000 in
lemma poly_s3m {m u x : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    ((m+3+x+u)^2-4)*((m+3+x+u)^2-(m+2+x)^2)*((m+3+x+u)^2-(m)^2)*(2*(m+3+x+u)^2+1) ≤ ((m+3+x+u)^2-1)*(((m+3+x+u)-1)^2-(m)^2)*(((m+3+x+u)+1)^2-(m+2+x)^2)*(2*(m+3+x+u)^2) := by
  have h : 0 ≤
    8*m^6*x + 8*m^6 + 40*m^5*u*x + 40*m^5*u + 44*m^5*x^2 + 172*m^5*x + 128*m^5 + 80*m^4*u^2*x +
      96*m^4*u^2 + 180*m^4*u*x^2 + 716*m^4*u*x + 584*m^4*u + 100*m^4*x^3 + 678*m^4*x^2 + 1420*m^4*x +
      874*m^4 + 80*m^3*u^3*x + 124*m^3*u^3 + 280*m^3*u^2*x^2 + 1178*m^3*u^2*x + 1128*m^3*u^2 +
      320*m^3*u*x^3 + 2206*m^3*u*x^2 + 4836*m^3*u*x + 3332*m^3*u + 120*m^3*x^4 + 1152*m^3*x^3 +
      4010*m^3*x^2 + 5966*m^3*x + 3184*m^3 + 40*m^2*u^4*x + 81*m^2*u^4 + 200*m^2*u^3*x^2 + 908*m^2*u^3*x +
      1020*m^2*u^3 + 360*m^2*u^2*x^3 + 2561*m^2*u^2*x^2 + 5984*m^2*u^2*x + 4666*m^2*u^2 + 280*m^2*u*x^4 +
      2722*m^2*u*x^3 + 9754*m^2*u*x^2 + 15372*m^2*u*x + 9140*m^2*u + 80*m^2*x^5 + 988*m^2*x^4 +
      4790*m^2*x^3 + 11419*m^2*x^2 + 13480*m^2*x + 6411*m^2 + 8*m*u^5*x + 22*m*u^5 + 60*m*u^4*x^2 +
      296*m*u^4*x + 382*m*u^4 + 160*m*u^3*x^3 + 1176*m*u^3*x^2 + 2920*m*u^3*x + 2516*m*u^3 +
      200*m*u^2*x^4 + 1972*m*u^2*x^3 + 7284*m*u^2*x^2 + 12140*m*u^2*x + 7900*m*u^2 + 120*m*u*x^5 +
      1490*m*u*x^4 + 7336*m*u*x^3 + 18060*m*u*x^2 + 22600*m*u*x + 11794*m*u + 28*m*x^6 + 420*m*x^5 +
      2590*m*x^4 + 8436*m*x^3 + 15444*m*x^2 + 15328*m*x + 6618*m + 1*u^6 + 4*u^5*x^2 + 22*u^5*x + 34*u^5 +
      20*u^4*x^3 + 148*u^4*x^2 + 382*u^4*x + 357*u^4 + 40*u^3*x^4 + 392*u^3*x^3 + 1460*u^3*x^2 +
      2516*u^3*x + 1748*u^3 + 40*u^2*x^5 + 493*u^2*x^4 + 2428*u^2*x^3 + 6070*u^2*x^2 + 7900*u^2*x +
      4409*u^2 + 20*u*x^6 + 298*u*x^5 + 1834*u*x^4 + 6020*u*x^3 + 11300*u*x^2 + 11794*u*x + 5502*u +
      4*x^7 + 70*x^6 + 518*x^5 + 2109*x^4 + 5148*x^3 + 7664*x^2 + 6618*x + 2637 := by positivity
  refine le_of_sub_nonneg (h.trans (le_of_eq ?_))
  ring

lemma poly_s3m0 {u : ℝ} (hu : 0 ≤ u) :
    ((3+u)^2-4)*((3+u)^2-(0)^2)*((3+u)^2-(0)^2)*(2*(3+u)^2+1) ≤ ((3+u)^2-1)*(((3+u)-1)^2-(0)^2)*(((3+u)+1)^2-(0)^2)*(2*(3+u)^2) := by
  have h : 0 ≤
    1*u^6 + 18*u^5 + 145*u^4 + 660*u^3 + 1753*u^2 + 2526*u + 1521 := by positivity
  refine le_of_sub_nonneg (h.trans (le_of_eq ?_))
  ring

lemma poly_s3m1 {u : ℝ} (hu : 0 ≤ u) :
    ((3+u)^2-4)*((3+u)^2-(1)^2)*((3+u)^2-(0)^2)*(2*(3+u)^2+1) ≤ ((3+u)^2-1)*(((3+u)-1)^2-(0)^2)*(((3+u)+1)^2-(1)^2)*(2*(3+u)^2) := by
  have h : 0 ≤
    1*u^6 + 22*u^5 + 198*u^4 + 932*u^3 + 2417*u^2 + 3270*u + 1800 := by positivity
  refine le_of_sub_nonneg (h.trans (le_of_eq ?_))
  ring

lemma poly_s4 {m u : ℝ} (hm : 0 ≤ m) (hu : 0 ≤ u) :
    ((m+2+u)^2-(m+1)^2)*(((m+2+u)-1)*(2*(m+2+u)+3)^2) ≤ (((m+2+u)+1)^2-(m)^2)*(((m+2+u)+2)*(2*(m+2+u)-1)^2) := by
  have h : 0 ≤
    16*m^4 + 48*m^3*u + 128*m^3 + 52*m^2*u^2 + 280*m^2*u + 344*m^2 + 24*m*u^3 + 196*m*u^2 + 508*m*u +
      400*m + 4*u^4 + 44*u^3 + 177*u^2 + 302*u + 177 := by positivity
  refine le_of_sub_nonneg (h.trans (le_of_eq ?_))
  ring

lemma poly_s5 {u : ℝ} (hu : 0 ≤ u) :
    ((2+u)+1+2)*(2*((2+u)+1)-1)^2*(((2+u)-1)*(2*(2+u)+3)^2)*((2+u)+1)^2 ≤ ((2+u)+2)*(2*(2+u)-1)^2*(((2+u)+1-1)*(2*((2+u)+1)+3)^2)*(((2+u)+1)^2+1) := by
  have h : 0 ≤
    32*u^4 + 384*u^3 + 1804*u^2 + 3912*u + 3195 := by positivity
  refine le_of_sub_nonneg (h.trans (le_of_eq ?_))
  ring

end VolumeGap

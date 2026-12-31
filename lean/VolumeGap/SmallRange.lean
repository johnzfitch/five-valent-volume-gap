/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: every tuple with a common spin
`3 ≤ j₁ ≤ 19` and outer spins at most `19` satisfies `q ≥ 4.5579607`. The proof is an elimination in integers for the Gram matrix
of one colour class (`SmallRangeCode`), which the kernel evaluates for all tuples that need it (`SmallRangeKernel1` to
`SmallRangeKernel83`); the other tuples have a spin `1/2`, three small legs, or a closed colour class (`SmallRangeFree`).
-/
import VolumeGap.SmallRangeCover
import VolumeGap.SmallRangeKernel1
import VolumeGap.SmallRangeKernel2
import VolumeGap.SmallRangeKernel3
import VolumeGap.SmallRangeKernel4
import VolumeGap.SmallRangeKernel5
import VolumeGap.SmallRangeKernel6
import VolumeGap.SmallRangeKernel7
import VolumeGap.SmallRangeKernel8
import VolumeGap.SmallRangeKernel9
import VolumeGap.SmallRangeKernel10
import VolumeGap.SmallRangeKernel11
import VolumeGap.SmallRangeKernel12
import VolumeGap.SmallRangeKernel13
import VolumeGap.SmallRangeKernel14
import VolumeGap.SmallRangeKernel15
import VolumeGap.SmallRangeKernel16
import VolumeGap.SmallRangeKernel17
import VolumeGap.SmallRangeKernel18
import VolumeGap.SmallRangeKernel19
import VolumeGap.SmallRangeKernel20
import VolumeGap.SmallRangeKernel21
import VolumeGap.SmallRangeKernel22
import VolumeGap.SmallRangeKernel23
import VolumeGap.SmallRangeKernel24
import VolumeGap.SmallRangeKernel25
import VolumeGap.SmallRangeKernel26
import VolumeGap.SmallRangeKernel27
import VolumeGap.SmallRangeKernel28
import VolumeGap.SmallRangeKernel29
import VolumeGap.SmallRangeKernel30
import VolumeGap.SmallRangeKernel31
import VolumeGap.SmallRangeKernel32
import VolumeGap.SmallRangeKernel33
import VolumeGap.SmallRangeKernel34
import VolumeGap.SmallRangeKernel35
import VolumeGap.SmallRangeKernel36
import VolumeGap.SmallRangeKernel37
import VolumeGap.SmallRangeKernel38
import VolumeGap.SmallRangeKernel39
import VolumeGap.SmallRangeKernel40
import VolumeGap.SmallRangeKernel41
import VolumeGap.SmallRangeKernel42
import VolumeGap.SmallRangeKernel43
import VolumeGap.SmallRangeKernel44
import VolumeGap.SmallRangeKernel45
import VolumeGap.SmallRangeKernel46
import VolumeGap.SmallRangeKernel47
import VolumeGap.SmallRangeKernel48
import VolumeGap.SmallRangeKernel49
import VolumeGap.SmallRangeKernel50
import VolumeGap.SmallRangeKernel51
import VolumeGap.SmallRangeKernel52
import VolumeGap.SmallRangeKernel53
import VolumeGap.SmallRangeKernel54
import VolumeGap.SmallRangeKernel55
import VolumeGap.SmallRangeKernel56
import VolumeGap.SmallRangeKernel57
import VolumeGap.SmallRangeKernel58
import VolumeGap.SmallRangeKernel59
import VolumeGap.SmallRangeKernel60
import VolumeGap.SmallRangeKernel61
import VolumeGap.SmallRangeKernel62
import VolumeGap.SmallRangeKernel63
import VolumeGap.SmallRangeKernel64
import VolumeGap.SmallRangeKernel65
import VolumeGap.SmallRangeKernel66
import VolumeGap.SmallRangeKernel67
import VolumeGap.SmallRangeKernel68
import VolumeGap.SmallRangeKernel69
import VolumeGap.SmallRangeKernel70
import VolumeGap.SmallRangeKernel71
import VolumeGap.SmallRangeKernel72
import VolumeGap.SmallRangeKernel73
import VolumeGap.SmallRangeKernel74
import VolumeGap.SmallRangeKernel75
import VolumeGap.SmallRangeKernel76
import VolumeGap.SmallRangeKernel77
import VolumeGap.SmallRangeKernel78
import VolumeGap.SmallRangeKernel79
import VolumeGap.SmallRangeKernel80
import VolumeGap.SmallRangeKernel81
import VolumeGap.SmallRangeKernel82
import VolumeGap.SmallRangeKernel83

namespace VolumeGap

namespace SmallRange

lemma c6 : Chk 6 := chk_of o1_6
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c7 : Chk 7 := chk_of (o1_7 |>.append o2_7)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c8 : Chk 8 := chk_of o3_8
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c9 : Chk 9 := chk_of (o3_9 |>.append o4_9 |>.append o5_9)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c10 : Chk 10 := chk_of (o5_10 |>.append o6_10)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c11 : Chk 11 := chk_of (o6_11 |>.append o7_11 |>.append o8_11)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c12 : Chk 12 := chk_of (o8_12 |>.append o9_12)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c13 : Chk 13 := chk_of (o9_13 |>.append o10_13 |>.append o11_13)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c14 : Chk 14 := chk_of (o11_14 |>.append o12_14)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c15 : Chk 15 := chk_of (o12_15 |>.append o13_15 |>.append o14_15 |>.append o15_15)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c16 : Chk 16 := chk_of (o15_16 |>.append o16_16)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c17 : Chk 17 := chk_of (o17_17 |>.append o18_17 |>.append o19_17 |>.append o20_17)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c18 : Chk 18 := chk_of (o20_18 |>.append o21_18)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c19 : Chk 19 := chk_of (o21_19 |>.append o22_19 |>.append o23_19 |>.append o24_19 |>.append o25_19)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c20 : Chk 20 := chk_of (o25_20 |>.append o26_20)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c21 : Chk 21 := chk_of (o26_21 |>.append o27_21 |>.append o28_21 |>.append o29_21 |>.append o30_21)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c22 : Chk 22 := chk_of (o30_22 |>.append o31_22)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c23 : Chk 23 := chk_of (o31_23 |>.append o32_23 |>.append o33_23 |>.append o34_23 |>.append o35_23)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c24 : Chk 24 := chk_of (o35_24 |>.append o36_24 |>.append o37_24)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c25 : Chk 25 := chk_of (o37_25 |>.append o38_25 |>.append o39_25 |>.append o40_25 |>.append o41_25)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c26 : Chk 26 := chk_of (o41_26 |>.append o42_26 |>.append o43_26)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c27 : Chk 27 := chk_of (o43_27 |>.append o44_27 |>.append o45_27 |>.append o46_27 |>.append o47_27)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c28 : Chk 28 := chk_of (o48_28 |>.append o49_28 |>.append o50_28)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c29 : Chk 29 := chk_of (o50_29 |>.append o51_29 |>.append o52_29 |>.append o53_29 |>.append o54_29)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c30 : Chk 30 := chk_of (o54_30 |>.append o55_30 |>.append o56_30)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c31 : Chk 31 := chk_of (o56_31 |>.append o57_31 |>.append o58_31 |>.append o59_31 |>.append o60_31)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c32 : Chk 32 := chk_of (o60_32 |>.append o61_32 |>.append o62_32 |>.append o63_32)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c33 : Chk 33 := chk_of (o63_33 |>.append o64_33 |>.append o65_33 |>.append o66_33 |>.append o67_33)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c34 : Chk 34 := chk_of (o67_34 |>.append o68_34 |>.append o69_34)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c35 : Chk 35 := chk_of (o69_35 |>.append o70_35 |>.append o71_35 |>.append o72_35 |>.append o73_35 |>.append o74_35)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c36 : Chk 36 := chk_of (o74_36 |>.append o75_36 |>.append o76_36)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
lemma c37 : Chk 37 := chk_of (o76_37 |>.append o77_37 |>.append o78_37 |>.append o79_37 |>.append o80_37)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) fun _ => by decide +kernel
lemma c38 : Chk 38 := chk_of (o81_38 |>.append o82_38 |>.append o83_38)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)

end SmallRange

open SmallRange in
/-- **Theorem 6.1 (h), all spins at most `19`.** The arguments are the doubled spins, the outer ones in any order; a tuple of the
wrong parity or with an empty region has the empty matrix. -/
theorem small_range {S a b c d : ℕ} (hS : 6 ≤ S) (hS' : S ≤ 38) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : a ≤ 38 ∧ b ≤ 38 ∧ c ≤ 38 ∧ d ≤ 38) : GapAtLeast (gridMatrix 2 2 S a b c d) 4.5579607 := by
  refine gp_all ?_ hS ha hb hc hd h
  interval_cases S
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38

end VolumeGap

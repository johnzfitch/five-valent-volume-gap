/-
"Square-root growth in the five-spin crossover", Section 9: the runs of the program, part 2 of 3 (generated). Each
statement is one evaluation by the kernel.
-/
import SquareRootGrowth.CertCode
import SquareRootGrowth.CertTab1
import SquareRootGrowth.CertTab2
import SquareRootGrowth.CertTab3
import SquareRootGrowth.CertTab4

namespace SquareRootGrowth.Cert

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

theorem run5 : cell 6561 50 8 9419588158802421600
    203373823307491694298584650015743897026358386421645339786686638624995210112
    197697658093150787949584395414508593229002076332602506972950010644021922266996218824286050912768
    tab5 = true := by decide +kernel
theorem join5 : jn 6 8 tab4 tab5 = true := by decide +kernel
theorem len5 : tab5.length ≤ 72 := by decide +kernel
theorem run6 : cell 6561 58 8 9419588158802421600
    291526208691343901710002228030154675612530460339049246038714754792479113728
    191081604403779725920032111608189278165822630237184831493019534868791743260792166692231082724352
    tab6 = true := by decide +kernel
theorem join6 : jn 8 8 tab5 tab6 = true := by decide +kernel
theorem len6 : tab6.length ≤ 72 := by decide +kernel
theorem run7 : cell 6561 66 10 9419588158802421600
    402245715294154975689659541013896167727118751177728902858318728762449377856
    296715665651020776022682717368955040114218861504422026978854453957732947156147341580561449267584
    tab7 = true := by decide +kernel
theorem join7 : jn 8 10 tab6 tab7 = true := by decide +kernel
theorem len7 : tab7.length ≤ 72 := by decide +kernel
theorem run8 : cell 6561 76 14 9419588158802421600
    552354924614310060296497691005957802719297472412757226665201671483033811456
    582214744640789995037416174557660579181551578640820819714451109996175153075893308107003692826816
    tab8 = true := by decide +kernel
theorem join8 : jn 10 14 tab7 tab8 = true := by decide +kernel
theorem len8 : tab8.length ≤ 72 := by decide +kernel
theorem run9 : cell 6561 90 18 9419588158802421600
    755326878909163152786597260750179062721380387487199859118040929358180799552
    985891543899124319626780314734687707677133220626618067564871039988626553817347246016932424511936
    tab9 = true := by decide +kernel
theorem join9 : jn 14 18 tab8 tab9 = true := by decide +kernel
theorem len9 : tab9.length ≤ 72 := by decide +kernel

end SquareRootGrowth.Cert

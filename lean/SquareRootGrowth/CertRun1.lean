/-
"Square-root growth in the five-spin crossover", Section 9: the runs of the program, part 1 of 3 (generated). Each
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

theorem run0 : cell 6561 20 6 9419588158802421600
    12555759873381416093441743694353061539704492437289047253706488590127744
    7924873278033432163932574112972215741640352157220038693889989132948124543019836672058395854368
    tab0 = true := by decide +kernel
theorem join0 : jn 1 6 [] tab0 = true := by decide +kernel
theorem len0 : tab0.length ≤ 72 := by decide +kernel
theorem run1 : cell 6561 26 6 9419588158802421600
    4545095536379834841506482277530680386370380215241572880030695377933366848
    111734566448550651300038995703553849064393512902718644853019707035414960729336177133352744711200
    tab1 = true := by decide +kernel
theorem join1 : jn 6 6 tab0 tab1 = true := by decide +kernel
theorem len1 : tab1.length ≤ 72 := by decide +kernel
theorem run2 : cell 6561 32 6 9419588158802421600
    34859482738924150828524829000850075765057349188868833129256654183838084096
    101070165138928765175528819550254057915074226306527573138127667233021997893061321783938283612768
    tab2 = true := by decide +kernel
theorem join2 : jn 6 6 tab1 tab2 = true := by decide +kernel
theorem len2 : tab2.length ≤ 72 := by decide +kernel
theorem run3 : cell 6561 38 6 9419588158802421600
    76315409146501979084985878693308505972479178874529096107633708219596338560
    123117431434050384998092337561943103470971157967228502272185757784804900099086471291194793623264
    tab3 = true := by decide +kernel
theorem join3 : jn 6 6 tab2 tab3 = true := by decide +kernel
theorem len3 : tab3.length ≤ 72 := by decide +kernel
theorem run4 : cell 6561 44 6 9419588158802421600
    129304000822181154125509726367689666293956088848452602856766495517437182080
    115596660363149413478329012733092035808823635355298088260295088597460492385630661371445953714752
    tab4 = true := by decide +kernel
theorem join4 : jn 6 6 tab3 tab4 = true := by decide +kernel
theorem len4 : tab4.length ≤ 72 := by decide +kernel

end SquareRootGrowth.Cert

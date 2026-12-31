/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: the boxes, part 4 of 8 (generated).
Each statement is one evaluation of the checker `chk` by the kernel.
-/
import SharpSlope.LaterCover

namespace SharpSlope.Later

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem p22 : Ok 68719476736 68719476736 274877906944 274877906944 944892805120 85899345920 := chk_sound
  (.z (.n (.x (.z (.n (.x .a .a) .a) (.n .a .a)) (.z (.n (.x .a .a) (.x .a .a)) (.n .a .a))) (.x (.z (.n .a .a) (.n
  .a .a)) (.z (.n .a .a) (.n .a .a)))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a
  .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))))) (by decide +kernel)
theorem p23 : Ok 68719476736 68719476736 824633720832 274877906944 944892805120 85899345920 := chk_sound
  (.z (.n (.x (.z (.n (.x .a (.z .a .a)) (.x .a .b)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x (.z .b .a) (.z (.n (.x
  .a .b) (.x .a .b)) (.n (.x .a .b) (.x .a .a)))) (.x (.z .a .a) (.z (.n .b .b) (.n .b .b)))) (.n (.x (.z .a .a) (.z
  (.n (.x .a .b) (.x .a .a)) (.n (.x .a .a) (.x .a .a)))) (.x (.z .a .a) (.z (.n .b .a) (.n .b .a)))))) (.x (.z (.n
  (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x (.z .a .a) (.z (.n .b .a) (.n .a .a))) (.x (.z .a
  .a) (.z .b .b))) (.n (.x (.z .a .a) (.z (.n .a .a) (.n .a .e))) (.x (.z .a .a) .e))))) (.n (.x (.z (.n (.x .a .a)
  (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x (.z .a .a) (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x
  .a .a)))) (.x (.z .a .a) (.z (.n .b .a) (.n (.x .a .a) .a)))) (.n (.x (.z .a .a) (.z (.n (.x .a .a) (.x .a .a))
  (.n (.x .a .a) (.x .a .a)))) (.x (.z .a .a) (.z (.n (.x .a .a) .e) (.n (.x .a .e) .e)))))) (.x (.z (.n (.x .a .a)
  (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x (.z .a .a) (.z (.n .a .e) .e)) (.x (.z .a .e) .e)) (.n (.x (.z
  .a .a) .e) .e))))) (by decide +kernel)
theorem p24 : Ok 206158430208 68719476736 549755813888 549755813888 944892805120 85899345920 := chk_sound
  (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a
  .a) (.n .a .a)))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a))
  (.z (.n .a .a) (.n .a .a))))) (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x
  (.z .a .a) .e) (.x (.z .a .e) .e)) (.n (.x (.z .a .e) .e) .e))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a)
  (.x .a .e))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .e))) .e) (.x (.z (.n (.x .a .e)
  (.x .a .e)) (.n (.x .a .e) (.x .a .e))) .e)))) (by decide +kernel)
theorem p25 : Ok 343597383680 68719476736 549755813888 549755813888 773094113280 85899345920 := chk_sound
  (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .a) (.x .a .a)) (.n (.x
  .a .a) (.x .a .a)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .a) (.x .a (.z
  .a .a))) (.n (.x .a .a) (.x .a .a))))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n (.x .a .a) (.x .a .a)) (.n .a
  .a))) (.x (.z (.n .a (.x .a .a)) (.n .a .a)) (.z (.n (.x .a .a) (.x .a .a)) (.n .a .a))))) (.z (.n (.x (.z (.n (.x
  .b (.z .a .a)) (.x .b (.z .a .a))) (.n (.x .a (.z .a .a)) (.x .a (.z .a .a)))) (.z (.n (.x (.z .a .a) (.z .b .b))
  (.x (.z .a .a) (.z .b .b))) (.n (.x (.z .a .a) (.z .b .e)) (.x (.z .a .a) .e)))) (.x (.z (.n (.x (.z .a .a) (.z .a
  .a)) (.x (.z .a .a) (.z .a .a))) (.n (.x .a (.z .a .a)) (.x (.z .a .a) (.z .a .a)))) (.z (.n (.x (.z .a .a) (.z .b
  .e)) (.x (.z .a .a) (.z .b .e))) (.n (.x (.z .a .a) .e) (.x (.z .a .e) .e))))) (.n (.x (.z (.n (.x .a .b) (.x .a
  .b)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x (.z .a .a) .e) (.x (.z .a .e) .e)) .e)) (.x (.z (.n (.x .a (.z .a
  .a)) (.x .a (.z .a .a))) (.n (.x .a .a) (.x .a .a))) .e)))) (by decide +kernel)
theorem p26 : Ok 481036337152 68719476736 549755813888 549755813888 773094113280 85899345920 := chk_sound
  (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a (.z .a .a))) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a (.z .a .a)) (.x
  (.z .a .a) (.z .a .a))) (.n (.x .a .a) (.x .a .a)))) (.x (.z (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a
  .a))) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a .a))) (.n (.x .a (.z .a
  .a)) (.x (.z .a .a) (.z .a .a)))))) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n .a .a)) (.z (.n (.x .a .a) (.x .a
  .a)) (.n (.x .a .a) (.x .a .a)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n .a (.x .a .a))) (.z (.n (.x .a .a) (.x .a
  .a)) (.n (.x .a .a) (.x .a .a)))))) (.z (.n (.x (.z (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a .a))) (.n
  (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a .a)))) (.z (.n (.x (.z .b .b) .e) (.x (.z (.n .a .a) (.n .a .a))
  .e)) (.n (.x (.z .a .e) .e) .e))) (.x (.z (.n (.x (.z .a .a) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) .a)
  (.z (.n .a .b) (.n .a .a)))) (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z (.n .a .a) .a)))) (.z (.n (.x (.z
  (.n .a .b) .e) .e) (.x (.z (.n (.x .a .e) (.x .a .e)) .e) .e)) .e))) (.n (.x (.z (.n (.x .a (.z .a .a)) (.x .a (.z
  .a .e))) (.n (.x .a .e) (.x .a .e))) .e) (.x (.z (.n (.x (.z .a .a) (.z .a .e)) (.x (.z .a .a) .e)) (.n (.x .a .e)
  (.x .a .e))) .e)))) (by decide +kernel)
theorem p27 : Ok 412316860416 137438953472 549755813888 549755813888 944892805120 85899345920 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n
  .a .a) (.n .a .a)))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a))
  (.z (.n .a .a) (.n .a .a))))) (.z (.n (.x (.z (.n (.x .a .a) (.x .a .e)) (.n (.x .a .e) (.x .a .e))) .e) (.x (.z
  (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e))) .e)) (.n (.x (.z (.n (.x .a .e) (.x .a .e)) .e) .e) .e)))
  (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a (.x .a .a)) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z
  (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a
  (.x .a .a)))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .e)))))) (.z (.n
  (.x (.z (.n (.x .a .e) (.x .a .e)) .e) .e) (.x (.z (.n (.x .a .e) .e) .e) .e)) .e))) (by decide +kernel)
theorem p28 : Ok 137438953472 137438953472 549755813888 549755813888 1116691496960 85899345920 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n
  .a .a) (.n .a .a)))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a))
  (.z (.n .a .a) (.n .a .a))))) (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x
  (.z .a .a) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z .a .a) (.z (.n (.x .a .e) .e) .e)))
  (.n (.x (.z .a .a) .e) (.x (.z .a .a) .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .e))) .e))
  (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x (.z .a .a) .e) .e) .e)) (.x (.z (.n
  (.x .a .a) (.x .a .e)) (.n (.x .a .e) (.x .a .e))) .e)))) (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a
  .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a)))) (.n (.x (.z (.n .a .a) (.n .a .a))
  (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n (.x .a .a) (.x .a .a)))))) (.z (.n
  (.x (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e))) .e) (.x (.z (.n (.x .a .e) .e) .e) .e)) (.n (.x (.z
  (.n (.x .a .e) .e) .e) .e) .e)))) (by decide +kernel)

end SharpSlope.Later

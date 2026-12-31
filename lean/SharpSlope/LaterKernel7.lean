/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: the boxes, part 7 of 8 (generated).
Each statement is one evaluation of the checker `chk` by the kernel.
-/
import SharpSlope.LaterCover

namespace SharpSlope.Later

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem p44 : Ok 481036337152 68719476736 549755813888 549755813888 2147483648000 85899345920 := chk_sound
  (.x (.z (.n (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) .e) (.x (.z (.n .a .a) (.n .a .a)) .e)) (.n (.x (.z (.n .a
  .a) (.n .a .a)) .e) (.x (.z (.n .a .a) (.n .a (.x .a .a))) .e))) .e) (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a))
  .e) (.x (.z (.n .a .a) (.n .a .a)) .e)) (.n (.x (.z (.n .a (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n
  (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e)) (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a))
  (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z
  (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x
  .a .a))) .e))) .e) (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x
  .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a
  .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e))) .e) (by decide +kernel)
theorem p45 : Ok 343597383680 68719476736 549755813888 549755813888 2319282339840 85899345920 := chk_sound
  (.x (.z (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a)
  (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a)))
  .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e) (.x (.z (.n (.x (.z (.n (.x .a .a)
  (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))
  (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x
  .a .a) (.x .a .a))) .e))) .e)) (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)
  (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x
  .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e) (.x (.z (.n (.x
  (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a)
  (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a)
  (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e))) .e) (by decide +kernel)
theorem p46 : Ok 481036337152 68719476736 549755813888 549755813888 2319282339840 85899345920 := chk_sound
  (.x (.z (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a)
  (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a)))
  .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e) (.x (.z (.n (.x (.z (.n (.x .a .a)
  (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))
  (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x
  .a .a) (.x .a .a))) .e))) .e)) (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)
  (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x
  .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e) (.x (.z (.n (.x
  (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a)
  (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a)
  (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e))) .e) (by decide +kernel)
theorem p47 : Ok 68719476736 68719476736 274877906944 274877906944 2448131358720 42949672960 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n
  (.x .a .e) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a
  .e)) (.n (.x .a .e) (.x .a .e))))) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x
  .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z
  (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))))) .e) (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n
  (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a
  .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n
  (.x .a .e) .e) (.n (.x .a .e) .e))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e)) (by decide +kernel)
theorem p48 : Ok 68719476736 68719476736 274877906944 274877906944 2534030704640 42949672960 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n
  (.x .a .e) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a
  .e)) (.n (.x .a .e) (.x .a .e))))) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x
  .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z
  (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))))) .e) (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n
  (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) .e) (.n (.x .a .e) .e))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a
  .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a
  .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e)) (by decide +kernel)
theorem p49 : Ok 68719476736 68719476736 824633720832 274877906944 2491081031680 85899345920 := chk_sound
  .e (by decide +kernel)
theorem p50 : Ok 206158430208 68719476736 549755813888 549755813888 2491081031680 85899345920 := chk_sound
  (.x (.z (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a)
  (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a)))
  .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e) (.x (.z (.n (.x (.z (.n (.x .a .a)
  (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))
  (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x
  .a .a) (.x .a .a))) .e))) .e)) (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)
  (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x
  .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e) (.x (.z (.n (.x
  (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a)
  (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a)
  (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e))) .e) (by decide +kernel)

end SharpSlope.Later

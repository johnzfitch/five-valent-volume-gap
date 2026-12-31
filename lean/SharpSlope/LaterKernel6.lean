/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: the boxes, part 6 of 8 (generated).
Each statement is one evaluation of the checker `chk` by the kernel.
-/
import SharpSlope.LaterCover

namespace SharpSlope.Later

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem p36 : Ok 137438953472 137438953472 549755813888 549755813888 1975684956160 85899345920 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x (.z .a .a)
  .e)) (.n (.x (.z .a .a) .e) (.x (.z .a .e) .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a)))
  .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x (.z .a .e) .e) .e) .e)) (.x
  (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a (.z .a .a)))) .e))) .e) (.x (.z (.n (.x (.z (.n (.x .a .a)
  (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a (.z .a .a)) (.x .a (.z
  .a .a)))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a (.z .a .a))) (.n (.x .a (.z .a .a)) (.x .a (.z .a .a)))) .e) (.x
  (.z (.n (.x .a (.z .a .a)) (.x .a (.z .a .a))) (.n (.x .a (.z .a .a)) (.x .a .e))) .e))) .e)) (by decide +kernel)
theorem p37 : Ok 412316860416 137438953472 549755813888 549755813888 1889785610240 171798691840 := chk_sound
  (.z (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x
  .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a (.z .a
  .a)))) .e) (.x (.z (.n (.x .a .a) (.x .a (.z .a .a))) (.n (.x .a (.z .a .e)) (.x .a .e))) .e))) .e) (.x (.z (.n
  (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a (.z .a .a)) (.x .a .e))) .e) (.x (.z (.n (.x .a (.z .a .e)) (.x .a
  .e)) (.n (.x .a .e) (.x .a .e))) .e)) (.n (.x (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e))) .e) (.x
  (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e))) .e))) .e)) (.n (.x (.z (.n (.x (.z (.n (.x .a (.z .a
  .a)) (.x .a (.z .a .e))) (.n (.x .a (.z .a .a)) (.x .a .e))) .e) (.x (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e)
  (.x .a .e))) .e)) (.n (.x (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e))) .e) (.x (.z (.n (.x .a .e)
  (.x .a .e)) (.n (.x (.z .a .a) .e) (.x (.z .a .a) .e))) .e))) .e) (.x (.z (.n (.x (.z (.n (.x .a .e) (.x .a .e))
  (.n (.x .a .e) (.x .a .e))) .e) (.x (.z (.n (.x .a .e) (.x .a .e)) (.n (.x (.z .a .a) .e) (.x (.z .a .a) .e)))
  .e)) (.n (.x (.z (.n (.x (.z .a .a) .e) (.x (.z .a .a) .e)) (.n (.x (.z .a .a) .e) (.x (.z .a (.n .a .a)) .e)))
  .e) (.x (.z (.n (.x (.z .a .a) .e) (.x (.z .a (.n .a .a)) .e)) (.n (.x (.z (.n .a .a) (.n .a .a)) .e) (.x (.z (.n
  .a .a) (.n .a .a)) .e))) .e))) .e))) (by decide +kernel)
theorem p38 : Ok 137438953472 137438953472 549755813888 549755813888 2147483648000 85899345920 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a (.z .a .a)))) .e) (.x (.z (.n (.x .a (.z
  .a .a)) (.x .a (.z .a .a))) (.n (.x .a (.z .a .a)) (.x .a (.z .a .a)))) .e)) (.n (.x (.z (.n (.x .a (.z .a .a))
  (.x (.z .a .a) (.z .a .a))) (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a .a)))) .e) (.x (.z (.n (.x (.z .a
  .a) (.z .a .a)) (.x (.z .a .a) (.z .a .a))) (.n (.x (.z .a (.n .a .a)) (.z .a (.n .a .a))) (.x (.z (.n .a .a) (.n
  .a .a)) (.z (.n .a .a) (.n .a .a))))) .e))) .e) (.x (.z (.n (.x (.z (.n (.x .a (.z .a .a)) (.x .a (.z .a .a))) (.n
  (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a (.n .a .e))))) .e) (.x (.z (.n (.x .a (.z .a .e)) (.x (.z .a .a)
  .e)) (.n (.x (.z .a .a) .e) (.x (.z .a .a) .e))) .e)) (.n (.x (.z (.n (.x (.z .a .a) (.z (.n .a .a) (.n .a .a)))
  (.x (.z .a (.n .a .a)) (.z (.n .a .e) .e))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .e))) (.x (.z
  (.n .a .a) (.n .a .a)) .e))) .e) (.x (.z (.n (.x (.z .a (.n .a .a)) .e) (.x (.z (.n .a .a) (.n .a .a)) .e)) (.n
  (.x (.z (.n .a .a) (.n .a (.x .a .a))) .e) (.x (.z (.n .a .a) (.n (.x .a .a) (.x .a .a))) .e))) .e))) .e)) (by decide +kernel)
theorem p39 : Ok 68719476736 68719476736 274877906944 274877906944 2276332666880 42949672960 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z .a .a)) (.x (.z (.n .a .a) (.n .a .a)) (.z .a (.n .a .a)))) (.n
  (.x (.z (.n .a .a) (.n (.x .a .a) (.x .a .a))) (.z .a (.n .a .a))) (.x (.z (.n .a (.x .a .a)) (.n (.x .a .a) (.x
  .a .a))) (.z (.n .a .a) (.n .a .a))))) .e) (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a)))
  (.x (.z (.n .a .a) (.n (.x .a .a) (.x .a .a))) (.z (.n .a (.x .a .e)) (.n (.x .a .e) (.x .a .e))))) (.n (.x (.z
  (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n .a (.x .a .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z
  (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a
  .e)))))) .e)) (by decide +kernel)
theorem p40 : Ok 68719476736 68719476736 274877906944 274877906944 2362232012800 42949672960 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n .a .a) (.n .a (.x .a .e))))
  (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n .a (.x .a .e)) (.n (.x .a .e) (.x .a
  .e))))) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x
  .a .e) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e))
  (.n (.x .a .e) (.x .a .e)))))) .e) (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z
  (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a
  .a))) (.z (.n (.x .a .e) .e) (.n (.x .a .e) .e)))) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a
  .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a
  .a) (.x .a .a))) .e))) .e)) (by decide +kernel)
theorem p41 : Ok 68719476736 68719476736 824633720832 274877906944 2319282339840 85899345920 := chk_sound
  .e (by decide +kernel)
theorem p42 : Ok 206158430208 68719476736 549755813888 549755813888 2319282339840 85899345920 := chk_sound
  (.x (.z (.n (.x (.z (.n (.x (.z (.n .a .a) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) .e) .e)) (.x (.z (.n (.x
  .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a
  .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e) (.x (.z (.n (.x (.z (.n (.x .a
  .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a)))
  .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n
  (.x .a .a) (.x .a .a))) .e))) .e)) (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a)))
  .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n
  (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e) (.x (.z (.n
  (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a
  .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a
  .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e))) .e) (by decide +kernel)
theorem p43 : Ok 343597383680 68719476736 549755813888 549755813888 2147483648000 85899345920 := chk_sound
  (.x (.z (.n (.x (.z (.n (.x (.z .a .a) .e) (.x (.z .a .a) .e)) (.n (.x (.z .a (.n .a .a)) .e) (.x (.z (.n .a .a)
  (.n .a .a)) .e))) .e) (.x (.z (.n (.x (.z .a .a) .e) (.x (.z .a (.n .a .a)) .e)) (.n (.x (.z (.n .a .a) (.n .a
  .a)) .e) (.x (.z (.n .a .a) (.n .a .a)) .e))) .e)) (.n (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) .e) (.x (.z (.n
  .a .a) (.n .a .a)) .e)) (.n (.x (.z (.n .a (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x
  .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e) (.x (.z (.n (.x (.z (.n .a .a) (.n (.x .a .a) (.x .a .a))) .e) (.x
  (.z (.n .a (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x
  .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e))) .e) (by decide +kernel)

end SharpSlope.Later

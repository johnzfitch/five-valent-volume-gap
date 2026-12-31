/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: the boxes, part 5 of 8 (generated).
Each statement is one evaluation of the checker `chk` by the kernel.
-/
import SharpSlope.LaterCover

namespace SharpSlope.Later

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem p29 : Ok 137438953472 137438953472 549755813888 549755813888 1288490188800 85899345920 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n
  .a .a) (.n (.x .a .a) (.x .a .a))))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a (.x .a .a)) (.n (.x .a .a) (.x
  .a .a)))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a)))))) (.z (.n (.x
  (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a (.z .a .e)) (.x .a .e))) .e) (.x (.z (.n (.x .a .e) .e) (.n (.x .a .e)
  .e)) .e)) (.n (.x (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e))) .e) .e))) (.x (.z (.n (.x (.z (.n .a
  .a) (.n .a .a)) (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .e)))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n
  (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e))))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n (.x .a .a) (.x .a
  .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z (.n .a .a) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e))
  (.n (.x .a .e) (.x .a .e)))))) .e)) (by decide +kernel)
theorem p30 : Ok 412316860416 137438953472 549755813888 549755813888 1116691496960 85899345920 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n
  .a .a) (.n (.x .a .a) (.x .a .e))))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n (.x .a .a) (.x .a .e)) (.n (.x .a
  .e) (.x .a .e)))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))))) .e)
  (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n (.x .a .a) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z (.n
  .a .a) (.n .a .a)) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e))))) (.n (.x (.z (.n .a .a) (.n .a .a))
  (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z (.n .a (.x .a .a)) (.n (.x .a .a) (.x .a .a)))
  (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))))) .e)) (by decide +kernel)
theorem p31 : Ok 412316860416 137438953472 549755813888 549755813888 1288490188800 85899345920 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z
  (.n .a .a) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e))))) (.n (.x (.z
  (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e))))
  (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) .e)))) .e) (.x (.z
  (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e)
  .e))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) .e))) (.n (.x
  (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a)
  (.x .a .a))) .e))) .e)) (by decide +kernel)
theorem p32 : Ok 137438953472 137438953472 549755813888 549755813888 1460288880640 85899345920 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n .a .a) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x
  .a .a)))) (.x (.z (.n .a (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .a) (.x .a .e)) (.n (.x .a .a) (.x
  .a .e))))) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .a) (.x .a .a)) (.n
  (.x .a .a) (.x .a .a)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a
  .e)) (.n (.x .a .e) (.x .a .e)))))) (.z (.n (.x (.z (.n (.x .a .e) .e) .e) .e) .e) .e)) (.x (.z (.n (.x (.z (.n
  (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))) (.x
  (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a
  .e))))) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n (.x
  .a .e) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) .e) .e))))
  .e)) (by decide +kernel)
theorem p33 : Ok 137438953472 137438953472 549755813888 549755813888 1632087572480 85899345920 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .a) (.x .a .a)) (.n
  (.x .a .a) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a
  .e)) (.n (.x .a .e) (.x .a .e))))) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x
  .a .e) (.x .a .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z
  (.n (.x .a .e) (.x .a .e)) (.n (.x .a .e) .e))))) .e) (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a
  .a) (.x .a .a))) (.z (.n (.x .a .e) .e) .e)) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))
  (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x
  .a .a) (.x .a .a))) .e))) .e)) (by decide +kernel)
theorem p34 : Ok 412316860416 137438953472 549755813888 549755813888 1546188226560 171798691840 := chk_sound
  (.z (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) .e) .e)) (.x
  (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a
  .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e) (.x (.z (.n (.x (.z
  (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x
  .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a
  .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e)) (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x
  .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a
  .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e) (.x
  (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n
  (.x .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n
  (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a (.z .a .a)))) .e))) .e))) (by decide +kernel)
theorem p35 : Ok 137438953472 137438953472 549755813888 549755813888 1803886264320 85899345920 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a .e)) (.n
  (.x .a .e) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) .e) (.n
  (.x .a .e) .e)))) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .e) (.x .a
  .e)) (.n (.x .a .e) (.x .a .e)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e) (.x (.z
  (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x
  .a .a) (.x .a .a))) .e)) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e) (.x (.z (.n (.x .a
  .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) .e))) .e)) (by decide +kernel)

end SharpSlope.Later

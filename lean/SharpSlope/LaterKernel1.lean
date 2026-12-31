/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: the boxes, part 1 of 8 (generated).
Each statement is one evaluation of the checker `chk` by the kernel.
-/
import SharpSlope.LaterCover

namespace SharpSlope.Later

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem p1 : Ok 137438953472 137438953472 549755813888 549755813888 171798691840 171798691840 := chk_sound
  (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a
  .a) (.x .a .a)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x (.z .a .a) .a))) (.z (.n (.x .a .a) (.x .a
  .a)) (.n (.x .a .a) (.x .a .a))))) (.n (.x (.z (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a .a))) (.n (.x
  (.z (.n .a .a) (.n .a .a)) (.z .b (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z .a (.n .a .a))))) (.z (.n (.x
  (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a .a))) (.n (.x (.z .b (.n .a .a)) (.z .b (.n .a .a))) (.x (.z .a .b)
  (.z .a (.n .a .a)))))) (.x (.z (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a .a))) (.n (.x (.z (.n .a .a)
  (.n .a .a)) (.z .a (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z .a (.n .a .a))))) (.z (.n (.x (.z .a .a) .a)
  (.x (.z .a .a) .a)) (.n (.x (.z .a .b) (.z .a .b)) (.x (.z .a .b) (.z .a .a))))))) (by decide +kernel)
theorem p2 : Ok 412316860416 137438953472 549755813888 549755813888 171798691840 171798691840 := chk_sound
  (.z (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x (.z .a .a) .a) (.x (.z .a .a) .a))) (.z (.n (.x .a .a) (.x .a
  .a)) (.n (.x .a .a) (.x .a .a)))) (.x (.z (.n (.x .a .a) (.x (.z .a .a) .a)) (.n (.x (.z .a .a) .a) (.x (.z .a .a)
  (.z .a .a)))) (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x (.z .a .a) .a))))) (.n (.x (.z (.n (.x (.z .a .a)
  (.z .a .a)) (.x (.z .a (.n .a .a)) (.z .a .a))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z .a (.n .a .a))) (.x (.z (.n
  .a .a) (.n .a .a)) (.z .a (.n .a .a))))) (.z (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a .a))) (.n (.x
  (.z .a (.n .a .a)) (.z .a .a)) (.x (.z .a (.n .a .a)) (.z .a (.n .a .a)))))) (.x (.z (.n (.x (.z .a (.n .a .a))
  (.z .a .a)) (.x (.z (.n .a .a) (.n .a .a)) (.z .a (.n .a .a)))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a)
  (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))))) (.z (.n (.x (.z .a .a) (.z .a .a)) (.x
  (.z .a (.n .a .a)) (.z .a (.n .a .a)))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n
  .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a)))))))) (by decide +kernel)
theorem p3 : Ok 68719476736 68719476736 549755813888 549755813888 429496729600 85899345920 := chk_sound
  (.x (.z (.n (.x (.z (.n .a .a) (.n (.x .a .a) (.x .a .a))) (.z (.n .a .a) (.n .b .a))) (.x (.z (.n .a .a) (.n .a
  .a)) (.z (.n .a .a) (.n .a .a)))) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x (.z .a (.n .a .a)) (.z .a (.n .a
  .a))) (.x (.z .a .a) (.z .a .a)))) (.z (.n (.x .a .b) (.x .a .a)) (.n (.x .b .b) (.x .b .b)))) (.x (.z (.n (.x .a
  .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a)))))) (.z (.n
  (.x (.z (.n .a .a) (.n .b .a)) (.z (.n .a .a) (.n .b .b))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a
  .a)))) (.n (.x (.z (.n .b .b) (.n (.x .b .b) (.x .b .b))) (.z (.n .b .b) (.n (.x .b .b) .b))) (.x (.z (.n .b .b)
  (.n (.x .a .b) (.x .a .a))) (.z (.n .b .b) (.n .b .b)))))) (by decide +kernel)
theorem p4 : Ok 206158430208 68719476736 549755813888 549755813888 429496729600 85899345920 := chk_sound
  (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a
  .a) (.n .a .a)))) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n .b .b) (.n (.x .a .a)
  (.x .a .a)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n .a .a) (.n (.x .a .a) (.x .a
  .a)))))) (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n
  .a .a) (.n .a .a)))) (.n (.x (.z (.n .a .a) (.n .b .b)) (.z (.n .a .a) (.n .b .b))) (.x (.z (.n .a .a) (.n .b .b))
  (.z (.n .a .a) (.n .b .b)))))) (by decide +kernel)
theorem p5 : Ok 68719476736 68719476736 274877906944 274877906944 558345748480 42949672960 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z .a (.n .a .a)) (.z .a (.n .a
  .a)))) (.n (.x (.z (.n .a .a) (.n (.x .a .a) .a)) (.z (.n .a .a) (.n (.x .a .a) .a))) (.x (.z (.n .a .a) (.n .a
  .a)) (.z (.n .a .a) (.n .a .a))))) (.z (.n (.x (.z .b .b) (.z .b .b)) (.x (.z .a .b) .b)) (.n (.x (.z (.n .b .a)
  (.n .b .a)) (.z .b .b)) (.x (.z .b .b) (.z .b .b))))) (.x (.z (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a
  .a))) (.n (.x (.z (.n .a .a) (.n .a .a)) (.z .a (.n .a .a))) (.x (.z .a .a) (.z .a .a)))) (.z (.n (.x (.z .a .a)
  .b) (.x .b .b)) (.n (.x (.z .a .b) (.z .b .b)) (.x (.z .a .a) .b))))) (by decide +kernel)
theorem p6 : Ok 68719476736 68719476736 274877906944 274877906944 644245094400 42949672960 := chk_sound
  (.n (.x (.z (.n (.x (.z (.n (.x .a .a) .a) (.n (.x .a .a) .a)) (.z (.n (.x .a .a) .a) (.n (.x .a .a) .a))) (.x (.z
  (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a)))) (.n (.x (.z (.n (.x .a .a) .a) (.n .a .a)) (.z (.n (.x .a .a)
  .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))))) (.z (.n (.x (.z (.n .b .b) (.n .b
  .b)) (.z (.n .b .b) (.n .b .b))) (.x (.z (.n .a .a) (.n .a .a)) (.z .b .b))) (.n (.x (.z (.n .b .a) (.n .b .a))
  (.z (.n .b .b) (.n .b .b))) (.x (.z (.n .a .a) (.n .a .a)) (.z .b .b))))) (.x (.z (.n (.x (.z (.n .a .a) (.n .a
  .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z .a .a) (.z .a .a))) (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a
  .a)))) (.z (.n (.x (.z .b .b) (.z .b .b)) (.x (.z .a .a) (.z .a .a))) (.n (.x (.z .b .a) (.z .b .b)) (.x (.z .a
  .a) (.z .a .a)))))) (by decide +kernel)
theorem p7 : Ok 68719476736 68719476736 824633720832 274877906944 601295421440 85899345920 := chk_sound
  (.z (.n (.x (.z (.n (.x .b .b) (.x .b .b)) (.n (.x (.z .b .b) (.z .b .b)) (.x (.z .b .b) (.z .b .b)))) (.z (.n (.x
  .b .b) (.x .b .b)) (.n (.x (.z .b .b) (.z .b .b)) (.x .b .b)))) (.x (.z (.n (.x .b .b) (.x .b .b)) (.n (.x .b .b)
  (.x .b .b))) (.z (.n (.x .b .b) (.x .b .b)) (.n (.x .b .b) (.x .b .b))))) (.n (.x (.z (.n (.x (.z .b .b) (.z .b
  .b)) (.x (.z .b .b) (.z .b .b))) (.n (.x (.z .b .b) (.z .b .b)) (.x (.z .b .b) (.z .b .b)))) (.z (.n (.x (.z .b
  .b) (.z .b .b)) (.x (.z .b .b) (.z .b .b))) (.n (.x (.z .b (.n .b .b)) (.z (.n .b .b) (.n .b .b))) (.x (.z .b .b)
  (.z .b (.n .b .b)))))) (.x (.z (.n (.x (.z .b .b) (.z .b .b)) (.x (.z .a .b) (.z .b .b))) (.n (.x (.z .b .b) (.z
  .b .b)) (.x (.z .b .a) (.z .b .b)))) (.z (.n (.x (.z .b .b) (.z .b .b)) (.x (.z .b .b) (.z .b .b))) (.n (.x (.z .b
  .b) (.z .b .b)) (.x (.z .b .b) (.z .b .b))))))) (by decide +kernel)

end SharpSlope.Later

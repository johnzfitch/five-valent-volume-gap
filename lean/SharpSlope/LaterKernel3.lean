/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: the boxes, part 3 of 8 (generated).
Each statement is one evaluation of the checker `chk` by the kernel.
-/
import SharpSlope.LaterCover

namespace SharpSlope.Later

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem p15 : Ok 481036337152 68719476736 824633720832 274877906944 558345748480 42949672960 := chk_sound
  (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .b .b) (.x (.z .a .a) (.z .a .a)))) (.z (.n (.x .a .a) (.x .b .b))
  (.n (.x .b (.z .a .a)) (.x (.z .a .a) (.z .a .b))))) (.x (.z (.n (.x .b .b) (.x (.z .a .a) (.z .a .a))) (.n (.x
  (.z .a .a) (.z .a .b)) (.x (.z .b (.n .a .a)) (.z .b (.n .a .a))))) (.z (.n (.x .b .b) (.x (.z .a .b) (.z .a .b)))
  (.n (.x (.z .b .b) (.z .b (.n .a .a))) (.x (.z .b (.n .a .b)) (.z (.n .a .a) (.n .b .b))))))) (by decide +kernel)
theorem p16 : Ok 481036337152 68719476736 824633720832 274877906944 644245094400 42949672960 := chk_sound
  (.n (.x (.z (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a .b))) (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a
  .a) (.z .b .b)))) (.z (.n (.x (.z .a .b) (.z .b .b)) (.x (.z .b .b) (.z .b (.n .a .a)))) (.n (.x (.z .b .b) (.z
  (.n .a .a) (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .b) .e))))) (.x (.z (.n (.x (.z .b .b) (.z .b
  (.n .a .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .b)))) (.n (.x (.z .b .a) (.z (.n .a .a) (.n .a
  .a))) (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .b) (.n .a .b))))) (.z (.n (.x (.z (.n .a .a) (.n .a .b)) (.z (.n
  .a .b) (.n .b .b))) (.x (.z (.n .b .b) (.n .b (.x .a .b))) (.z (.n .b (.x .b .b)) (.n (.x .a .e) (.x .b .e)))))
  (.n (.x (.z (.n .a .b) (.n .a .b)) (.z (.n .b (.x .a .e)) .e)) (.x (.z (.n (.x .a .a) (.x .a .b)) (.n (.x .a .a)
  (.x .a .e))) (.z (.n (.x .b .e) .e) .e)))))) (by decide +kernel)
theorem p17 : Ok 68719476736 68719476736 274877906944 274877906944 773094113280 85899345920 := chk_sound
  (.z (.n (.x (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z (.n .a .a) (.n .a .a))) (.x (.z .a .a) (.z .a .a))) (.n (.x
  (.z .a .a) (.z .a .a)) (.x (.z .a .a) (.z .a .a)))) (.z (.n (.x (.z (.n .a .a) (.n .a .a)) (.z .b .b)) (.x (.z .b
  .a) (.z .b .b))) (.n (.x (.z .a .a) (.z .b .a)) (.x (.z .a .a) (.z .a .a))))) (.x (.z (.n (.x (.z .a .a) (.z .a
  .a)) (.x (.z .a .a) (.z .a .a))) (.n (.x .a (.z .a .a)) (.x .a .a))) (.z (.n (.x (.z .a .a) (.z .a .a)) (.x (.z .a
  .a) (.z .a .a))) (.n (.x (.z .a .a) (.z .a .a)) (.x .a .b))))) (.n (.x (.z (.n (.x .a (.z .a .a)) (.x .a .a)) (.n
  (.x .a .a) (.x .a .a))) (.z (.n (.x (.z .a .a) (.z .a .a)) (.x .a .b)) (.n (.x .a .a) (.x .a .a)))) (.x (.z (.n
  (.x .a .a) (.x .a .a)) (.n (.x .a .a) .a)) (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a)))))) (by decide +kernel)
theorem p18 : Ok 68719476736 68719476736 824633720832 274877906944 730144440320 42949672960 := chk_sound
  (.n (.x (.z (.n (.x (.z .b .b) (.z .b .b)) (.x (.z .b .b) (.z .b .b))) (.n (.x (.z .b .b) (.z .b .b)) (.x (.z .b
  .a) (.z .b .b)))) (.z (.n (.x (.z (.n .b .b) (.n .b .b)) (.z (.n .b .b) (.n (.x .b .b) .b))) (.x (.z .b .b) (.z
  (.n .b .b) (.n .b .b)))) (.n (.x (.z (.n .b .b) (.n .b .b)) (.z (.n (.x .b .b) .b) (.n (.x .b .b) (.x .b .b))))
  (.x (.z .b .b) (.z (.n .b .b) (.n .b .b)))))) (.x (.z (.n (.x (.z .b .b) (.z .b .b)) (.x (.z .a .a) (.z .b .b)))
  (.n (.x (.z .a .a) (.z .b .b)) (.x (.z .a .a) (.z .a .a)))) (.z (.n (.x (.z .b .b) (.z .b (.n .b .b))) (.x (.z .b
  .b) (.z .b .b))) (.n (.x (.z .b .b) (.z (.n .b .b) (.n .b .b))) (.x (.z .b .b) (.z .b .b)))))) (by decide +kernel)
theorem p19 : Ok 68719476736 68719476736 824633720832 274877906944 816043786240 42949672960 := chk_sound
  (.n (.x (.z (.n (.x (.z .b .a) (.z .b .b)) (.x (.z .a .a) (.z .b .a))) (.n (.x .b (.z .a .a)) (.x .b (.z .a .a))))
  (.z (.n (.x (.z (.n .b .b) (.n .b .b)) (.z (.n (.x .b .b) (.x .b .b)) (.n (.x .b .b) (.x .b .b)))) (.x (.z .b .b)
  (.z (.n .b .b) (.n .b .b)))) (.n (.x (.z .b .b) (.z (.n (.x .b .b) (.x .b .b)) (.n (.x .b .b) (.x .a .b)))) (.x
  (.z .b .b) (.z (.n .b .b) (.n .b .b)))))) (.x (.z (.n (.x .b (.z .a .a)) (.x .b (.z .a .a))) (.n (.x .a (.z .a
  .a)) (.x .a .b))) (.z (.n (.x (.z .b .b) (.z (.n .b .b) (.n .b .b))) (.x (.z .b .a) (.z (.n .b .b) (.n .b .a))))
  (.n (.x (.z .a .a) (.z (.n .b .b) (.n .b .b))) (.x (.z .a .a) (.z (.n .a .a) (.n .a .a))))))) (by decide +kernel)
theorem p20 : Ok 206158430208 68719476736 274877906944 274877906944 773094113280 85899345920 := chk_sound
  (.z (.n (.x (.z (.n (.x (.z .a .a) (.z .a .a)) (.x .a .a)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x (.z .a .a) (.z
  .a .a)) (.x (.z .a .a) .b)) (.n (.x .a .a) (.x .a .a)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a
  .a))) (.z (.n (.x .a .b) (.x .a .a)) (.n (.x .a .a) (.x .a .a))))) (.n (.x (.z (.n (.x .a .a) (.x .a .a)) (.n .a
  .a)) (.z (.n (.x .a .a) (.x .a .a)) (.n (.x .a .a) (.x .a .a)))) (.x (.z (.n (.x .a .a) (.x .a .a)) (.n .a .a))
  (.z (.n (.x .a .a) (.x .a .a)) (.n .a .a))))) (by decide +kernel)
theorem p21 : Ok 206158430208 68719476736 824633720832 274877906944 773094113280 85899345920 := chk_sound
  (.z (.n (.x (.z (.n (.x (.z .a .a) (.z .a .a)) (.x .b (.z .a .a))) (.n (.x .b (.z .a .a)) (.x .b (.z .a .a)))) (.z
  (.n (.x (.z .b .b) (.z .b .b)) (.x (.z .b .a) (.z .b .b))) (.n (.x (.z .b .a) (.z .b .b)) (.x (.z .a .a) (.z .b
  .b))))) (.x (.z (.n (.x .b (.z .a .a)) (.x .b (.z .a .a))) (.n (.x .b (.z .a .a)) (.x .a (.z .a .a)))) (.z (.n (.x
  (.z .a .a) (.z .b .b)) (.x (.z .a .a) (.z .b .b))) (.n (.x (.z .a .a) (.z .b .b)) (.x (.z .a .a) (.z .b .b))))))
  (.n (.x (.z (.n (.x .a (.z .a .a)) (.x .a .b)) (.n (.x .a .a) (.x .a .a))) (.z (.n (.x (.z .a .a) (.z .b .b)) (.x
  (.z .a .a) (.z .b .b))) (.n (.x (.z .a .a) (.z .b .b)) (.x (.z .a .a) .e)))) (.x (.z (.n (.x .a .b) (.x .a .b))
  (.n (.x .a .a) (.x .a .a))) (.z (.n (.x (.z .a .a) (.z .b .e)) (.x (.z .a .a) .e)) (.n (.x (.z .a .a) .e) (.x (.z
  .a .e) .e)))))) (by decide +kernel)

end SharpSlope.Later

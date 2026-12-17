import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q315xInput : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400162000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040017c44000001e,true⟩,⟨0x04002dc08000003b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000200aaf08fb6,true⟩⟩⟩
def q315xLeft : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400162000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040017c44000001e,true⟩,⟨0x040022aa06aaaad7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff99d0fa7f,true⟩⟩⟩
def q315xRight : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400162000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040022aa06aaaad7,true⟩,⟨0x04002d8fcd555590,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff99d0fa7f,true⟩⟩⟩
theorem q315xDone (hl : Solved p13 .post 81 1 q315xLeft) (hr : Solved p13 .post 81 1 q315xRight) :
    Solved p13 .post 82 1 q315xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q315xLeft.get 0) (y:=⟨⟨23914377904128,24326694764544⟩,⟨527765581332,659706976665⟩,⟨26131654770718,38113651632855⟩,⟨1099511627776,2197308897919⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q315xRight.get 0) (y:=⟨⟨23914377904128,24326694764544⟩,⟨527765581332,659706976665⟩,⟨38113651632855,50095648494992⟩,⟨1099511627776,2197308897919⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q315xInput.get 0) (y:=⟨⟨23914377904128,24326694764544⟩,⟨527765581332,659706976665⟩,⟨26131654770718,50304804454459⟩,⟨1099511627776,2201891147702⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23914377904128,24326694764544⟩,⟨527765581332,659706976665⟩,⟨26131654770718,50095648494992⟩,⟨1099511627776,2197308897919⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

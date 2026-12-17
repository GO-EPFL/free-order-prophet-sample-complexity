import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q308xInput : Cubes := ⟨⟨⟨0x0400156000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040016fc4000001d,true⟩,⟨0x04002cf88000003a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000204d5b81c6c,true⟩⟩⟩
def q308xLeft : Cubes := ⟨⟨⟨0x0400156000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040016fc4000001d,true⟩,⟨0x040021e206aaaad6,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000203bd965b7c,true⟩⟩⟩
def q308xRight : Cubes := ⟨⟨⟨0x0400156000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040021e206aaaad6,true⟩,⟨0x04002cc7cd55558f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000203bd965b7c,true⟩⟩⟩
theorem q308xDone (hl : Solved p13 .post 81 1 q308xLeft) (hr : Solved p13 .post 81 1 q308xRight) :
    Solved p13 .post 82 1 q308xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q308xLeft.get 0) (y:=⟨⟨23502061043712,23914377904128⟩,⟨527765581332,659706976665⟩,⟨25272661311517,37254658173654⟩,⟨1099511627776,2215088905084⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q308xRight.get 0) (y:=⟨⟨23502061043712,23914377904128⟩,⟨527765581332,659706976665⟩,⟨37254658173654,49236655035791⟩,⟨1099511627776,2215088905084⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q308xInput.get 0) (y:=⟨⟨23502061043712,23914377904128⟩,⟨527765581332,659706976665⟩,⟨25272661311517,49445810995258⟩,⟨1099511627776,2219788737644⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23502061043712,23914377904128⟩,⟨527765581332,659706976665⟩,⟨25272661311517,49236655035791⟩,⟨1099511627776,2215088905084⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

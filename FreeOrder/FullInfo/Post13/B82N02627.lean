import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q311xInput : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400162000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000c622000000f,true⟩,⟨0x040017c44000001e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fe909f85f5,true⟩⟩⟩
def q311xLeft : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400162000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04000c622000000f,true⟩,⟨0x040017c44000001e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fe909f81e5,true⟩⟩⟩
def q311xRight : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400162000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000c622000000f,true⟩,⟨0x040017c44000001e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fe909f81e5,true⟩⟩⟩
theorem q311xDone (hl : Solved p13 .post 81 1 q311xLeft) (hr : Solved p13 .post 81 1 q311xRight) :
    Solved p13 .post 82 1 q311xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q311xLeft.get 0) (y:=⟨⟨23914377904128,24326694764544⟩,⟨527765581332,659706976665⟩,⟨13615583199247,26131654770718⟩,⟨1099511627776,2192859693541⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q311xRight.get 0) (y:=⟨⟨23914377904128,24326694764544⟩,⟨659706976665,791648371999⟩,⟨13615583199247,26131654770718⟩,⟨1099511627776,2192859693541⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q311xInput.get 0) (y:=⟨⟨23914377904128,24326694764544⟩,⟨527765581332,791648371999⟩,⟨13615583199247,26131654770718⟩,⟨1099511627776,2192859694581⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23914377904128,24326694764544⟩,⟨527765581332,791648371999⟩,⟨13615583199247,26131654770718⟩,⟨1099511627776,2192859693541⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

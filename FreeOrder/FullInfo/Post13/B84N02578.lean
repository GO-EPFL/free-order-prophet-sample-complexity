import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q538xInput : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040017c44000001e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004c72fc04366,true⟩⟩⟩
def q538xLeft : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000c622000000f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400036a2aeea778,true⟩⟩⟩
def q538xRight : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000c622000000f,true⟩,⟨0x040017c44000001e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400036a2aeea778,true⟩⟩⟩
theorem q538xDone (hl : Solved p13 .post 83 1 q538xLeft) (hr : Solved p13 .post 83 1 q538xRight) :
    Solved p13 .post 84 1 q538xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q538xLeft.get 0) (y:=⟨⟨23914377904128,24739011624960⟩,⟨527765581332,791648371999⟩,⟨1099511627776,13615583199247⟩,⟨1099511627776,3754521700216⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q538xRight.get 0) (y:=⟨⟨23914377904128,24739011624960⟩,⟨527765581332,791648371999⟩,⟨13615583199247,26131654770718⟩,⟨1099511627776,3754521700216⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q538xInput.get 0) (y:=⟨⟨23914377904128,24739011624960⟩,⟨527765581332,791648371999⟩,⟨1099511627776,26131654770718⟩,⟨1099511627776,5253546132326⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23914377904128,24739011624960⟩,⟨527765581332,791648371999⟩,⟨1099511627776,26131654770718⟩,⟨1099511627776,3754521700216⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

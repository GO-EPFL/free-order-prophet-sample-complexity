import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q595xInput : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04002e888000003c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004c72fc04366,true⟩⟩⟩
def q595xLeft : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040017c44000001e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004c72fc04366,true⟩⟩⟩
def q595xRight : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040017c44000001e,true⟩,⟨0x04002e888000003c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004c72fc04366,true⟩⟩⟩
theorem q595xDone (hl : Solved p13 .post 84 1 q595xLeft) (hr : Solved p13 .post 84 1 q595xRight) :
    Solved p13 .post 85 1 q595xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q595xLeft.get 0) (y:=⟨⟨23914377904128,24739011624960⟩,⟨527765581332,791648371999⟩,⟨1099511627776,26131654770718⟩,⟨1099511627776,5253546132326⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q595xRight.get 0) (y:=⟨⟨23914377904128,24739011624960⟩,⟨527765581332,791648371999⟩,⟨26131654770718,51163797913660⟩,⟨1099511627776,5253546132326⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q595xInput.get 0) (y:=⟨⟨23914377904128,24739011624960⟩,⟨527765581332,791648371999⟩,⟨1099511627776,51163797913660⟩,⟨1099511627776,5253546132326⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23914377904128,24739011624960⟩,⟨527765581332,791648371999⟩,⟨1099511627776,51163797913660⟩,⟨1099511627776,5253546132326⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

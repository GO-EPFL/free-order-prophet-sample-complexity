import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q540xInput : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040017c44000001e,true⟩,⟨0x04002e888000003c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004c72fc04366,true⟩⟩⟩
def q540xLeft : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400162000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040017c44000001e,true⟩,⟨0x04002e888000003c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400020506bbed1c,true⟩⟩⟩
def q540xRight : Cubes := ⟨⟨⟨0x0400162000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040017c44000001e,true⟩,⟨0x04002e888000003c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400020506bbed1c,true⟩⟩⟩
theorem q540xDone (hl : Solved p13 .post 83 1 q540xLeft) (hr : Solved p13 .post 83 1 q540xRight) :
    Solved p13 .post 84 1 q540xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q540xLeft.get 0) (y:=⟨⟨23914377904128,24326694764544⟩,⟨527765581332,791648371999⟩,⟨26131654770718,51163797913660⟩,⟨1099511627776,2220611071260⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q540xRight.get 0) (y:=⟨⟨24326694764544,24739011624960⟩,⟨527765581332,791648371999⟩,⟨26131654770718,51163797913660⟩,⟨1099511627776,2220611071260⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q540xInput.get 0) (y:=⟨⟨23914377904128,24739011624960⟩,⟨527765581332,791648371999⟩,⟨26131654770718,51163797913660⟩,⟨1099511627776,5253546132326⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23914377904128,24739011624960⟩,⟨527765581332,791648371999⟩,⟨26131654770718,51163797913660⟩,⟨1099511627776,2220611071260⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

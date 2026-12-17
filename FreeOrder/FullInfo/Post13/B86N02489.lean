import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q626xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004ef97703ac6,true⟩⟩⟩
def q626xLeft : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04002e888000003c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004c72fc04366,true⟩⟩⟩
def q626xRight : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04002e888000003c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004c72fc04366,true⟩⟩⟩
theorem q626xDone (hl : Solved p13 .post 85 1 q626xLeft) (hr : Solved p13 .post 85 1 q626xRight) :
    Solved p13 .post 86 1 q626xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q626xLeft.get 0) (y:=⟨⟨23089744183296,23914377904128⟩,⟨527765581332,791648371999⟩,⟨1099511627776,51163797913660⟩,⟨1099511627776,5253546132326⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q626xRight.get 0) (y:=⟨⟨23914377904128,24739011624960⟩,⟨527765581332,791648371999⟩,⟨1099511627776,51163797913660⟩,⟨1099511627776,5253546132326⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q626xInput.get 0) (y:=⟨⟨23089744183296,24739011624960⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23089744183296,24739011624960⟩,⟨527765581332,791648371999⟩,⟨1099511627776,51163797913660⟩,⟨1099511627776,5253546132326⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

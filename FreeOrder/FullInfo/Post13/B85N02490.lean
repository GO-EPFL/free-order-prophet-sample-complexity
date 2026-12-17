import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q593xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04002e888000003c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004c72fc04366,true⟩⟩⟩
def q593xLeft : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040016fc4000001d,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004b279993287,true⟩⟩⟩
def q593xRight : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040016fc4000001d,true⟩,⟨0x04002cf88000003a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004b279993287,true⟩⟩⟩
theorem q593xDone (hl : Solved p13 .post 84 1 q593xLeft) (hr : Solved p13 .post 84 1 q593xRight) :
    Solved p13 .post 85 1 q593xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q593xLeft.get 0) (y:=⟨⟨23089744183296,23914377904128⟩,⟨527765581332,791648371999⟩,⟨1099511627776,25272661311517⟩,⟨1099511627776,5164590772871⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q593xRight.get 0) (y:=⟨⟨23089744183296,23914377904128⟩,⟨527765581332,791648371999⟩,⟨25272661311517,49445810995258⟩,⟨1099511627776,5164590772871⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q593xInput.get 0) (y:=⟨⟨23089744183296,23914377904128⟩,⟨527765581332,791648371999⟩,⟨1099511627776,51163797913660⟩,⟨1099511627776,5253546132326⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23089744183296,23914377904128⟩,⟨527765581332,791648371999⟩,⟨1099511627776,49445810995258⟩,⟨1099511627776,5164590772871⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

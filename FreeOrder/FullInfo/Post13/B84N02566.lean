import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q536xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040016fc4000001d,true⟩,⟨0x04002cf88000003a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004b279993287,true⟩⟩⟩
def q536xLeft : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400156000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040016fc4000001d,true⟩,⟨0x04002cf88000003a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000204d5b81c6c,true⟩⟩⟩
def q536xRight : Cubes := ⟨⟨⟨0x0400156000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040016fc4000001d,true⟩,⟨0x04002cf88000003a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000204d5b81c6c,true⟩⟩⟩
theorem q536xDone (hl : Solved p13 .post 83 1 q536xLeft) (hr : Solved p13 .post 83 1 q536xRight) :
    Solved p13 .post 84 1 q536xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q536xLeft.get 0) (y:=⟨⟨23089744183296,23502061043712⟩,⟨527765581332,791648371999⟩,⟨25272661311517,49445810995258⟩,⟨1099511627776,2219788737644⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q536xRight.get 0) (y:=⟨⟨23502061043712,23914377904128⟩,⟨527765581332,791648371999⟩,⟨25272661311517,49445810995258⟩,⟨1099511627776,2219788737644⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q536xInput.get 0) (y:=⟨⟨23089744183296,23914377904128⟩,⟨527765581332,791648371999⟩,⟨25272661311517,49445810995258⟩,⟨1099511627776,5164590772871⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23089744183296,23914377904128⟩,⟨527765581332,791648371999⟩,⟨25272661311517,49445810995258⟩,⟨1099511627776,2219788737644⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q643xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004ef97703ac6,true⟩⟩⟩
def q643xLeft : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004ef97703ac6,true⟩⟩⟩
def q643xRight : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004ef97703ac6,true⟩⟩⟩
theorem q643xDone (hl : Solved p13 .post 86 1 q643xLeft) (hr : Solved p13 .post 86 1 q643xRight) :
    Solved p13 .post 87 1 q643xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q643xLeft.get 0) (y:=⟨⟨23089744183296,24739011624960⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q643xRight.get 0) (y:=⟨⟨24739011624960,26388279066624⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q643xInput.get 0) (y:=⟨⟨23089744183296,26388279066624⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23089744183296,26388279066624⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

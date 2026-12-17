import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q653xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004ef97703ac6,true⟩⟩⟩
def q653xLeft : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004ef97703ac6,true⟩⟩⟩
def q653xRight : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004ef97703ac6,true⟩⟩⟩
theorem q653xDone (hl : Solved p13 .post 87 1 q653xLeft) (hr : Solved p13 .post 87 1 q653xRight) :
    Solved p13 .post 88 1 q653xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q653xLeft.get 0) (y:=⟨⟨19791209299968,23089744183296⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q653xRight.get 0) (y:=⟨⟨23089744183296,26388279066624⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q653xInput.get 0) (y:=⟨⟨19791209299968,26388279066624⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨19791209299968,26388279066624⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

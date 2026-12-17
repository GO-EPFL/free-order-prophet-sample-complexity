import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q659xInput : Cubes := ⟨⟨⟨0x04000c0000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400320000000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004f3eec835e6,true⟩⟩⟩
def q659xLeft : Cubes := ⟨⟨⟨0x04000c0000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004ef97703ac6,true⟩⟩⟩
def q659xRight : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004ef97703ac6,true⟩⟩⟩
theorem q659xDone (hl : Solved p13 .post 88 1 q659xLeft) (hr : Solved p13 .post 88 1 q659xRight) :
    Solved p13 .post 89 1 q659xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q659xLeft.get 0) (y:=⟨⟨13194139533312,19791209299968⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q659xRight.get 0) (y:=⟨⟨19791209299968,26388279066624⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q659xInput.get 0) (y:=⟨⟨13194139533312,26388279066624⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54975581388864⟩,⟨1099511627776,5445729662438⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨13194139533312,26388279066624⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

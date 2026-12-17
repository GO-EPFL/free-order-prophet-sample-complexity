import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q546xInput : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400195440000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004ef97703ac6,true⟩⟩⟩
def q546xLeft : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000d2a20000010,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000386721d26ac,true⟩⟩⟩
def q546xRight : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000d2a20000010,true⟩,⟨0x0400195440000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000386721d26ac,true⟩⟩⟩
theorem q546xDone (hl : Solved p13 .post 83 1 q546xLeft) (hr : Solved p13 .post 83 1 q546xRight) :
    Solved p13 .post 84 1 q546xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q546xLeft.get 0) (y:=⟨⟨25563645345792,26388279066624⟩,⟨527765581332,791648371999⟩,⟨1099511627776,14474576658448⟩,⟨1099511627776,3875975014060⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q546xRight.get 0) (y:=⟨⟨25563645345792,26388279066624⟩,⟨527765581332,791648371999⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,3875975014060⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q546xInput.get 0) (y:=⟨⟨25563645345792,26388279066624⟩,⟨527765581332,791648371999⟩,⟨1099511627776,27849641689120⟩,⟨1099511627776,5427084409542⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨25563645345792,26388279066624⟩,⟨527765581332,791648371999⟩,⟨1099511627776,27849641689120⟩,⟨1099511627776,3875975014060⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

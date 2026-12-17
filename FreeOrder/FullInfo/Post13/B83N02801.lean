import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q467xInput : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000d2a20000010,true⟩,⟨0x0400195440000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000386721d26ac,true⟩⟩⟩
def q467xLeft : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000d2a20000010,true⟩,⟨0x0400195440000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff9ef5a72e,true⟩⟩⟩
def q467xRight : Cubes := ⟨⟨⟨0x040017a000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000d2a20000010,true⟩,⟨0x0400195440000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff9ef5a72e,true⟩⟩⟩
theorem q467xDone (hl : Solved p13 .post 82 1 q467xLeft) (hr : Solved p13 .post 82 1 q467xRight) :
    Solved p13 .post 83 1 q467xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q467xLeft.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨527765581332,791648371999⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,2197395187502⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q467xRight.get 0) (y:=⟨⟨25975962206208,26388279066624⟩,⟨527765581332,791648371999⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,2197395187502⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q467xInput.get 0) (y:=⟨⟨25563645345792,26388279066624⟩,⟨527765581332,791648371999⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,3875975014060⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨25563645345792,26388279066624⟩,⟨527765581332,791648371999⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,2197395187502⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

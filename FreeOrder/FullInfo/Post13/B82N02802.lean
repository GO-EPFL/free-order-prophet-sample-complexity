import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q331xInput : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000d2a20000010,true⟩,⟨0x0400195440000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff9ef5a72e,true⟩⟩⟩
def q331xLeft : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04000d2a20000010,true⟩,⟨0x0400195440000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff9ef5a634,true⟩⟩⟩
def q331xRight : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000d2a20000010,true⟩,⟨0x0400195440000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff9ef5a634,true⟩⟩⟩
theorem q331xDone (hl : Solved p13 .post 81 1 q331xLeft) (hr : Solved p13 .post 81 1 q331xRight) :
    Solved p13 .post 82 1 q331xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q331xLeft.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨527765581332,659706976665⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,2197395187252⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q331xRight.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨659706976665,791648371999⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,2197395187252⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q331xInput.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨527765581332,791648371999⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,2197395187502⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨25563645345792,25975962206208⟩,⟨527765581332,791648371999⟩,⟨14474576658448,27849641689120⟩,⟨1099511627776,2197395187252⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q548xInput : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400195440000020,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004ef97703ac6,true⟩⟩⟩
def q548xLeft : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400195440000020,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002055f35d581,true⟩⟩⟩
def q548xRight : Cubes := ⟨⟨⟨0x040017a000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400195440000020,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002055f35d581,true⟩⟩⟩
theorem q548xDone (hl : Solved p13 .post 83 1 q548xLeft) (hr : Solved p13 .post 83 1 q548xRight) :
    Solved p13 .post 84 1 q548xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q548xLeft.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨527765581332,791648371999⟩,⟨27849641689120,54599771750464⟩,⟨1099511627776,2222095455617⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q548xRight.get 0) (y:=⟨⟨25975962206208,26388279066624⟩,⟨527765581332,791648371999⟩,⟨27849641689120,54599771750464⟩,⟨1099511627776,2222095455617⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q548xInput.get 0) (y:=⟨⟨25563645345792,26388279066624⟩,⟨527765581332,791648371999⟩,⟨27849641689120,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨25563645345792,26388279066624⟩,⟨527765581332,791648371999⟩,⟨27849641689120,54599771750464⟩,⟨1099511627776,2222095455617⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

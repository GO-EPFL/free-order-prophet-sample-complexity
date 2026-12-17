import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q469xInput : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400195440000020,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002055f35d581,true⟩⟩⟩
def q469xLeft : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400195440000020,true⟩,⟨0x040030e08000003f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002014936c4f4,true⟩⟩⟩
def q469xRight : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400195440000020,true⟩,⟨0x040030e08000003f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002014936c4f4,true⟩⟩⟩
theorem q469xDone (hl : Solved p13 .post 82 1 q469xLeft) (hr : Solved p13 .post 82 1 q469xRight) :
    Solved p13 .post 83 1 q469xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q469xLeft.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨527765581332,659706976665⟩,⟨27849641689120,53740778291263⟩,⟨1099511627776,2204546548980⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q469xRight.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨659706976665,791648371999⟩,⟨27849641689120,53740778291263⟩,⟨1099511627776,2204546548980⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q469xInput.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨527765581332,791648371999⟩,⟨27849641689120,54599771750464⟩,⟨1099511627776,2222095455617⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨25563645345792,25975962206208⟩,⟨527765581332,791648371999⟩,⟨27849641689120,53740778291263⟩,⟨1099511627776,2204546548980⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

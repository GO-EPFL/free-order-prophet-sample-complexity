import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q335xInput : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400195440000020,true⟩,⟨0x040030e08000003f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002014936c4f4,true⟩⟩⟩
def q335xLeft : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400195440000020,true⟩,⟨0x0400250206aaaada,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400020049430212,true⟩⟩⟩
def q335xRight : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x040017a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400250206aaaada,true⟩,⟨0x040030afcd555594,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400020049430212,true⟩⟩⟩
theorem q335xDone (hl : Solved p13 .post 81 1 q335xLeft) (hr : Solved p13 .post 81 1 q335xRight) :
    Solved p13 .post 82 1 q335xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q335xLeft.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨527765581332,659706976665⟩,⟨27849641689120,40690632010458⟩,⟨1099511627776,2200252383762⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q335xRight.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨527765581332,659706976665⟩,⟨40690632010458,53531622331796⟩,⟨1099511627776,2200252383762⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q335xInput.get 0) (y:=⟨⟨25563645345792,25975962206208⟩,⟨527765581332,659706976665⟩,⟨27849641689120,53740778291263⟩,⟨1099511627776,2204546548980⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨25563645345792,25975962206208⟩,⟨527765581332,659706976665⟩,⟨27849641689120,53531622331796⟩,⟨1099511627776,2200252383762⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

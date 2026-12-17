import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q338xInput : Cubes := ⟨⟨⟨0x040017a000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400195440000020,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002055f35d581,true⟩⟩⟩
def q338xLeft : Cubes := ⟨⟨⟨0x040017a000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400195440000020,true⟩,⟨0x0400256606aaaada,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400020461488ab8,true⟩⟩⟩
def q338xRight : Cubes := ⟨⟨⟨0x040017a000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400256606aaaada,true⟩,⟨0x04003177cd555595,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400020461488ab8,true⟩⟩⟩
theorem q338xDone (hl : Solved p13 .post 81 1 q338xLeft) (hr : Solved p13 .post 81 1 q338xRight) :
    Solved p13 .post 82 1 q338xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q338xLeft.get 0) (y:=⟨⟨25975962206208,26388279066624⟩,⟨527765581332,659706976665⟩,⟨27849641689120,41120128740058⟩,⟨1099511627776,2217835268792⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q338xRight.get 0) (y:=⟨⟨25975962206208,26388279066624⟩,⟨527765581332,659706976665⟩,⟨41120128740058,54390615790997⟩,⟨1099511627776,2217835268792⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q338xInput.get 0) (y:=⟨⟨25975962206208,26388279066624⟩,⟨527765581332,659706976665⟩,⟨27849641689120,54599771750464⟩,⟨1099511627776,2222095455617⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨25975962206208,26388279066624⟩,⟨527765581332,659706976665⟩,⟨27849641689120,54390615790997⟩,⟨1099511627776,2217835268792⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

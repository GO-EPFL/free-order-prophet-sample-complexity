import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q266xInput : Cubes := ⟨⟨⟨0x040011a000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400131440000018,true⟩,⟨0x0400252880000030,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002039c681301,true⟩⟩⟩
def q266xLeft : Cubes := ⟨⟨⟨0x040011a000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400131440000018,true⟩,⟨0x04001c0606aaaace,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002024a1ab7e8,true⟩⟩⟩
def q266xRight : Cubes := ⟨⟨⟨0x040011a000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04001c0606aaaace,true⟩,⟨0x040024f7cd555585,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002024a1ab7e8,true⟩⟩⟩
theorem q266xDone (hl : Solved p13 .post 81 1 q266xLeft) (hr : Solved p13 .post 81 1 q266xRight) :
    Solved p13 .post 82 1 q266xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q266xLeft.get 0) (y:=⟨⟨19378892439552,19791209299968⟩,⟨527765581332,659706976665⟩,⟨20977694015512,30812207229646⟩,⟨1099511627776,2208856455144⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q266xRight.get 0) (y:=⟨⟨19378892439552,19791209299968⟩,⟨527765581332,659706976665⟩,⟨30812207229646,40646720443781⟩,⟨1099511627776,2208856455144⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q266xInput.get 0) (y:=⟨⟨19378892439552,19791209299968⟩,⟨527765581332,659706976665⟩,⟨20977694015512,40855876403248⟩,⟨1099511627776,2214532223745⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨19378892439552,19791209299968⟩,⟨527765581332,659706976665⟩,⟨20977694015512,40646720443781⟩,⟨1099511627776,2208856455144⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

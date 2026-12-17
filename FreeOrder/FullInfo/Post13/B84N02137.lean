import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q520xInput : Cubes := ⟨⟨⟨0x0400114000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400131440000018,true⟩,⟨0x0400252880000030,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004450bdb7a05,true⟩⟩⟩
def q520xLeft : Cubes := ⟨⟨⟨0x0400114000000000,true⟩,⟨0x040011a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400131440000018,true⟩,⟨0x0400252880000030,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002039c681301,true⟩⟩⟩
def q520xRight : Cubes := ⟨⟨⟨0x040011a000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400131440000018,true⟩,⟨0x0400252880000030,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002039c681301,true⟩⟩⟩
theorem q520xDone (hl : Solved p13 .post 83 1 q520xLeft) (hr : Solved p13 .post 83 1 q520xRight) :
    Solved p13 .post 84 1 q520xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q520xLeft.get 0) (y:=⟨⟨18966575579136,19378892439552⟩,⟨527765581332,791648371999⟩,⟨20977694015512,40855876403248⟩,⟨1099511627776,2214532223745⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q520xRight.get 0) (y:=⟨⟨19378892439552,19791209299968⟩,⟨527765581332,791648371999⟩,⟨20977694015512,40855876403248⟩,⟨1099511627776,2214532223745⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q520xInput.get 0) (y:=⟨⟨18966575579136,19791209299968⟩,⟨527765581332,791648371999⟩,⟨20977694015512,40855876403248⟩,⟨1099511627776,4694598187525⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨18966575579136,19791209299968⟩,⟨527765581332,791648371999⟩,⟨20977694015512,40855876403248⟩,⟨1099511627776,2214532223745⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

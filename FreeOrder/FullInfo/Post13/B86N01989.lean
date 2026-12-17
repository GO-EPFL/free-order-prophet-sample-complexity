import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q620xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400252880000030,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004450bdb7a05,true⟩⟩⟩
def q620xLeft : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400252880000030,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004450bdb7a05,true⟩⟩⟩
def q620xRight : Cubes := ⟨⟨⟨0x0400114000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400252880000030,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004450bdb7a05,true⟩⟩⟩
theorem q620xDone (hl : Solved p13 .post 85 1 q620xLeft) (hr : Solved p13 .post 85 1 q620xRight) :
    Solved p13 .post 86 1 q620xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q620xLeft.get 0) (y:=⟨⟨18141941858304,18966575579136⟩,⟨527765581332,791648371999⟩,⟨1099511627776,40855876403248⟩,⟨1099511627776,4694598187525⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q620xRight.get 0) (y:=⟨⟨18966575579136,19791209299968⟩,⟨527765581332,791648371999⟩,⟨1099511627776,40855876403248⟩,⟨1099511627776,4694598187525⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q620xInput.get 0) (y:=⟨⟨18141941858304,19791209299968⟩,⟨527765581332,791648371999⟩,⟨1099511627776,40855876403248⟩,⟨1099511627776,4694598187525⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨18141941858304,19791209299968⟩,⟨527765581332,791648371999⟩,⟨1099511627776,40855876403248⟩,⟨1099511627776,4694598187525⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

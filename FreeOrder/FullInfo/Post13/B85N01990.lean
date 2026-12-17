import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q581xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400252880000030,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004450bdb7a05,true⟩⟩⟩
def q581xLeft : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400124c40000017,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400042dd1786322,true⟩⟩⟩
def q581xRight : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400124c40000017,true⟩,⟨0x040023988000002e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400042dd1786322,true⟩⟩⟩
theorem q581xDone (hl : Solved p13 .post 84 1 q581xLeft) (hr : Solved p13 .post 84 1 q581xRight) :
    Solved p13 .post 85 1 q581xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q581xLeft.get 0) (y:=⟨⟨18141941858304,18966575579136⟩,⟨527765581332,791648371999⟩,⟨1099511627776,20118700556311⟩,⟨1099511627776,4594834367266⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q581xRight.get 0) (y:=⟨⟨18141941858304,18966575579136⟩,⟨527765581332,791648371999⟩,⟨20118700556311,39137889484846⟩,⟨1099511627776,4594834367266⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q581xInput.get 0) (y:=⟨⟨18141941858304,18966575579136⟩,⟨527765581332,791648371999⟩,⟨1099511627776,40855876403248⟩,⟨1099511627776,4694598187525⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨18141941858304,18966575579136⟩,⟨527765581332,791648371999⟩,⟨1099511627776,39137889484846⟩,⟨1099511627776,4594834367266⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

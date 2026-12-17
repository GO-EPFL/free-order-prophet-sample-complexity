import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q518xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400124c40000017,true⟩,⟨0x040023988000002e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400042dd1786322,true⟩⟩⟩
def q518xLeft : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x040010e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400124c40000017,true⟩,⟨0x040023988000002e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002034a3567ea,true⟩⟩⟩
def q518xRight : Cubes := ⟨⟨⟨0x040010e000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400124c40000017,true⟩,⟨0x040023988000002e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002034a3567ea,true⟩⟩⟩
theorem q518xDone (hl : Solved p13 .post 83 1 q518xLeft) (hr : Solved p13 .post 83 1 q518xRight) :
    Solved p13 .post 84 1 q518xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q518xLeft.get 0) (y:=⟨⟨18141941858304,18554258718720⟩,⟨527765581332,791648371999⟩,⟨20118700556311,39137889484846⟩,⟨1099511627776,2213153171434⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q518xRight.get 0) (y:=⟨⟨18554258718720,18966575579136⟩,⟨527765581332,791648371999⟩,⟨20118700556311,39137889484846⟩,⟨1099511627776,2213153171434⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q518xInput.get 0) (y:=⟨⟨18141941858304,18966575579136⟩,⟨527765581332,791648371999⟩,⟨20118700556311,39137889484846⟩,⟨1099511627776,4594834367266⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨18141941858304,18966575579136⟩,⟨527765581332,791648371999⟩,⟨20118700556311,39137889484846⟩,⟨1099511627776,2213153171434⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

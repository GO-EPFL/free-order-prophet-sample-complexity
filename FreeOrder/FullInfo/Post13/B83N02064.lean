import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q423xInput : Cubes := ⟨⟨⟨0x040010e000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400124c40000017,true⟩,⟨0x040023988000002e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002034a3567ea,true⟩⟩⟩
def q423xLeft : Cubes := ⟨⟨⟨0x040010e000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400124c40000017,true⟩,⟨0x040023988000002e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002034a3567ea,true⟩⟩⟩
def q423xRight : Cubes := ⟨⟨⟨0x040010e000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400124c40000017,true⟩,⟨0x040023988000002e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002034a3567ea,true⟩⟩⟩
theorem q423xDone (hl : Solved p13 .post 82 1 q423xLeft) (hr : Solved p13 .post 82 1 q423xRight) :
    Solved p13 .post 83 1 q423xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q423xLeft.get 0) (y:=⟨⟨18554258718720,18966575579136⟩,⟨527765581332,659706976665⟩,⟨20118700556311,39137889484846⟩,⟨1099511627776,2213153171434⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q423xRight.get 0) (y:=⟨⟨18554258718720,18966575579136⟩,⟨659706976665,791648371999⟩,⟨20118700556311,39137889484846⟩,⟨1099511627776,2213153171434⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q423xInput.get 0) (y:=⟨⟨18554258718720,18966575579136⟩,⟨527765581332,791648371999⟩,⟨20118700556311,39137889484846⟩,⟨1099511627776,2213153171434⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨18554258718720,18966575579136⟩,⟨527765581332,791648371999⟩,⟨20118700556311,39137889484846⟩,⟨1099511627776,2213153171434⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

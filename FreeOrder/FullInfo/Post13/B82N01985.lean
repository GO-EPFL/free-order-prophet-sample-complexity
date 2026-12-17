import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q254xInput : Cubes := ⟨⟨⟨0x0400102000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400118440000016,true⟩,⟨0x040022088000002c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202ee4ea7ac,true⟩⟩⟩
def q254xLeft : Cubes := ⟨⟨⟨0x0400102000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400118440000016,true⟩,⟨0x040019ae06aaaacb,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002017d628c12,true⟩⟩⟩
def q254xRight : Cubes := ⟨⟨⟨0x0400102000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040019ae06aaaacb,true⟩,⟨0x040021d7cd555581,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002017d628c12,true⟩⟩⟩
theorem q254xDone (hl : Solved p13 .post 81 1 q254xLeft) (hr : Solved p13 .post 81 1 q254xRight) :
    Solved p13 .post 82 1 q254xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q254xLeft.get 0) (y:=⟨⟨17729624997888,18141941858304⟩,⟨527765581332,659706976665⟩,⟨19259707097110,28235226852043⟩,⟨1099511627776,2205421833234⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q254xRight.get 0) (y:=⟨⟨17729624997888,18141941858304⟩,⟨527765581332,659706976665⟩,⟨28235226852043,37210746606977⟩,⟨1099511627776,2205421833234⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q254xInput.get 0) (y:=⟨⟨17729624997888,18141941858304⟩,⟨527765581332,659706976665⟩,⟨19259707097110,37419902566444⟩,⟨1099511627776,2211611322284⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨17729624997888,18141941858304⟩,⟨527765581332,659706976665⟩,⟨19259707097110,37210746606977⟩,⟨1099511627776,2205421833234⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

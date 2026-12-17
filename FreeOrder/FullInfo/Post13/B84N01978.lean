import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q516xInput : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400118440000016,true⟩,⟨0x040022088000002c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000416131337bb,true⟩⟩⟩
def q516xLeft : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400102000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400118440000016,true⟩,⟨0x040022088000002c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202ee4ea7ac,true⟩⟩⟩
def q516xRight : Cubes := ⟨⟨⟨0x0400102000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400118440000016,true⟩,⟨0x040022088000002c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202ee4ea7ac,true⟩⟩⟩
theorem q516xDone (hl : Solved p13 .post 83 1 q516xLeft) (hr : Solved p13 .post 83 1 q516xRight) :
    Solved p13 .post 84 1 q516xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q516xLeft.get 0) (y:=⟨⟨17317308137472,17729624997888⟩,⟨527765581332,791648371999⟩,⟨19259707097110,37419902566444⟩,⟨1099511627776,2211611322284⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q516xRight.get 0) (y:=⟨⟨17729624997888,18141941858304⟩,⟨527765581332,791648371999⟩,⟨19259707097110,37419902566444⟩,⟨1099511627776,2211611322284⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q516xInput.get 0) (y:=⟨⟨17317308137472,18141941858304⟩,⟨527765581332,791648371999⟩,⟨19259707097110,37419902566444⟩,⟨1099511627776,4492855818171⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨17317308137472,18141941858304⟩,⟨527765581332,791648371999⟩,⟨19259707097110,37419902566444⟩,⟨1099511627776,2211611322284⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

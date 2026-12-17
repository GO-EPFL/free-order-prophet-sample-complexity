import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q579xInput : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040022088000002c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000416131337bb,true⟩⟩⟩
def q579xLeft : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400118440000016,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000416131337bb,true⟩⟩⟩
def q579xRight : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400118440000016,true⟩,⟨0x040022088000002c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000416131337bb,true⟩⟩⟩
theorem q579xDone (hl : Solved p13 .post 84 1 q579xLeft) (hr : Solved p13 .post 84 1 q579xRight) :
    Solved p13 .post 85 1 q579xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q579xLeft.get 0) (y:=⟨⟨17317308137472,18141941858304⟩,⟨527765581332,791648371999⟩,⟨1099511627776,19259707097110⟩,⟨1099511627776,4492855818171⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q579xRight.get 0) (y:=⟨⟨17317308137472,18141941858304⟩,⟨527765581332,791648371999⟩,⟨19259707097110,37419902566444⟩,⟨1099511627776,4492855818171⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q579xInput.get 0) (y:=⟨⟨17317308137472,18141941858304⟩,⟨527765581332,791648371999⟩,⟨1099511627776,37419902566444⟩,⟨1099511627776,4492855818171⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨17317308137472,18141941858304⟩,⟨527765581332,791648371999⟩,⟨1099511627776,37419902566444⟩,⟨1099511627776,4492855818171⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

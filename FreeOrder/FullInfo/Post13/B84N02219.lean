import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q522xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x040012c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040013dc40000019,true⟩,⟨0x040026b880000032,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400045bca7b32a3,true⟩⟩⟩
def q522xLeft : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400126000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040013dc40000019,true⟩,⟨0x040026b880000032,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000203e69d8786,true⟩⟩⟩
def q522xRight : Cubes := ⟨⟨⟨0x0400126000000000,true⟩,⟨0x040012c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040013dc40000019,true⟩,⟨0x040026b880000032,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000203e69d8786,true⟩⟩⟩
theorem q522xDone (hl : Solved p13 .post 83 1 q522xLeft) (hr : Solved p13 .post 83 1 q522xRight) :
    Solved p13 .post 84 1 q522xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q522xLeft.get 0) (y:=⟨⟨19791209299968,20203526160384⟩,⟨527765581332,791648371999⟩,⟨21836687474713,42573863321650⟩,⟨1099511627776,2215777240966⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q522xRight.get 0) (y:=⟨⟨20203526160384,20615843020800⟩,⟨527765581332,791648371999⟩,⟨21836687474713,42573863321650⟩,⟨1099511627776,2215777240966⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q522xInput.get 0) (y:=⟨⟨19791209299968,20615843020800⟩,⟨527765581332,791648371999⟩,⟨21836687474713,42573863321650⟩,⟨1099511627776,4792285606563⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨19791209299968,20615843020800⟩,⟨527765581332,791648371999⟩,⟨21836687474713,42573863321650⟩,⟨1099511627776,2215777240966⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

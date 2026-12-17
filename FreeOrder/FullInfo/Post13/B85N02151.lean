import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q585xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x040012c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400284880000034,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400047214c33a4b,true⟩⟩⟩
def q585xLeft : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x040012c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040013dc40000019,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400045bca7b32a3,true⟩⟩⟩
def q585xRight : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x040012c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040013dc40000019,true⟩,⟨0x040026b880000032,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400045bca7b32a3,true⟩⟩⟩
theorem q585xDone (hl : Solved p13 .post 84 1 q585xLeft) (hr : Solved p13 .post 84 1 q585xRight) :
    Solved p13 .post 85 1 q585xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q585xLeft.get 0) (y:=⟨⟨19791209299968,20615843020800⟩,⟨527765581332,791648371999⟩,⟨1099511627776,21836687474713⟩,⟨1099511627776,4792285606563⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q585xRight.get 0) (y:=⟨⟨19791209299968,20615843020800⟩,⟨527765581332,791648371999⟩,⟨21836687474713,42573863321650⟩,⟨1099511627776,4792285606563⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q585xInput.get 0) (y:=⟨⟨19791209299968,20615843020800⟩,⟨527765581332,791648371999⟩,⟨1099511627776,44291850240052⟩,⟨1099511627776,4888021121611⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨19791209299968,20615843020800⟩,⟨527765581332,791648371999⟩,⟨1099511627776,42573863321650⟩,⟨1099511627776,4792285606563⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

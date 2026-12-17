import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q622xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04002b6880000038,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400049d6681996b,true⟩⟩⟩
def q622xLeft : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x040012c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400284880000034,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400047214c33a4b,true⟩⟩⟩
def q622xRight : Cubes := ⟨⟨⟨0x040012c000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400284880000034,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400047214c33a4b,true⟩⟩⟩
theorem q622xDone (hl : Solved p13 .post 85 1 q622xLeft) (hr : Solved p13 .post 85 1 q622xRight) :
    Solved p13 .post 86 1 q622xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q622xLeft.get 0) (y:=⟨⟨19791209299968,20615843020800⟩,⟨527765581332,791648371999⟩,⟨1099511627776,44291850240052⟩,⟨1099511627776,4888021121611⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q622xRight.get 0) (y:=⟨⟨20615843020800,21440476741632⟩,⟨527765581332,791648371999⟩,⟨1099511627776,44291850240052⟩,⟨1099511627776,4888021121611⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q622xInput.get 0) (y:=⟨⟨19791209299968,21440476741632⟩,⟨527765581332,791648371999⟩,⟨1099511627776,47727824076856⟩,⟨1099511627776,5074076146027⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨19791209299968,21440476741632⟩,⟨527765581332,791648371999⟩,⟨1099511627776,44291850240052⟩,⟨1099511627776,4888021121611⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

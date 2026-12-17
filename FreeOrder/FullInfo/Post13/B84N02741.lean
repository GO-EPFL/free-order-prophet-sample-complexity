import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q544xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400188c4000001f,true⟩,⟨0x040030188000003e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004db8d9b9c37,true⟩⟩⟩
def q544xLeft : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x040016e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400188c4000001f,true⟩,⟨0x040030188000003e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000205347261db,true⟩⟩⟩
def q544xRight : Cubes := ⟨⟨⟨0x040016e000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400188c4000001f,true⟩,⟨0x040030188000003e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000205347261db,true⟩⟩⟩
theorem q544xDone (hl : Solved p13 .post 83 1 q544xLeft) (hr : Solved p13 .post 83 1 q544xRight) :
    Solved p13 .post 84 1 q544xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q544xLeft.get 0) (y:=⟨⟨24739011624960,25151328485376⟩,⟨527765581332,791648371999⟩,⟨26990648229919,52881784832062⟩,⟨1099511627776,2221378003419⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q544xRight.get 0) (y:=⟨⟨25151328485376,25563645345792⟩,⟨527765581332,791648371999⟩,⟨26990648229919,52881784832062⟩,⟨1099511627776,2221378003419⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q544xInput.get 0) (y:=⟨⟨24739011624960,25563645345792⟩,⟨527765581332,791648371999⟩,⟨26990648229919,52881784832062⟩,⟨1099511627776,5341020134455⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨24739011624960,25563645345792⟩,⟨527765581332,791648371999⟩,⟨26990648229919,52881784832062⟩,⟨1099511627776,2221378003419⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

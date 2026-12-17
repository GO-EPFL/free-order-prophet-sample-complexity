import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q597xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004ef97703ac6,true⟩⟩⟩
def q597xLeft : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400188c4000001f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004db8d9b9c37,true⟩⟩⟩
def q597xRight : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400188c4000001f,true⟩,⟨0x040030188000003e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004db8d9b9c37,true⟩⟩⟩
theorem q597xDone (hl : Solved p13 .post 84 1 q597xLeft) (hr : Solved p13 .post 84 1 q597xRight) :
    Solved p13 .post 85 1 q597xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q597xLeft.get 0) (y:=⟨⟨24739011624960,25563645345792⟩,⟨527765581332,791648371999⟩,⟨1099511627776,26990648229919⟩,⟨1099511627776,5341020134455⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q597xRight.get 0) (y:=⟨⟨24739011624960,25563645345792⟩,⟨527765581332,791648371999⟩,⟨26990648229919,52881784832062⟩,⟨1099511627776,5341020134455⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q597xInput.get 0) (y:=⟨⟨24739011624960,25563645345792⟩,⟨527765581332,791648371999⟩,⟨1099511627776,54599771750464⟩,⟨1099511627776,5427084409542⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨24739011624960,25563645345792⟩,⟨527765581332,791648371999⟩,⟨1099511627776,52881784832062⟩,⟨1099511627776,5341020134455⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

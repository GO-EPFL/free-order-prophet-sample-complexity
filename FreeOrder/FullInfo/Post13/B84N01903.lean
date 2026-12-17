import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q514xInput : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x04000fc000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040010bc40000015,true⟩,⟨0x040020788000002a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040003fdc777cb08,true⟩⟩⟩
def q514xLeft : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x04000f6000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040010bc40000015,true⟩,⟨0x040020788000002a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202866b9d0b,true⟩⟩⟩
def q514xRight : Cubes := ⟨⟨⟨0x04000f6000000000,true⟩,⟨0x04000fc000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040010bc40000015,true⟩,⟨0x040020788000002a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202866b9d0b,true⟩⟩⟩
theorem q514xDone (hl : Solved p13 .post 83 1 q514xLeft) (hr : Solved p13 .post 83 1 q514xRight) :
    Solved p13 .post 84 1 q514xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q514xLeft.get 0) (y:=⟨⟨16492674416640,16904991277056⟩,⟨527765581332,791648371999⟩,⟨18400713637909,35701915648042⟩,⟨1099511627776,2209868389643⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q514xRight.get 0) (y:=⟨⟨16904991277056,17317308137472⟩,⟨527765581332,791648371999⟩,⟨18400713637909,35701915648042⟩,⟨1099511627776,2209868389643⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q514xInput.get 0) (y:=⟨⟨16492674416640,17317308137472⟩,⟨527765581332,791648371999⟩,⟨18400713637909,35701915648042⟩,⟨1099511627776,4388508125960⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨16492674416640,17317308137472⟩,⟨527765581332,791648371999⟩,⟨18400713637909,35701915648042⟩,⟨1099511627776,2209868389643⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

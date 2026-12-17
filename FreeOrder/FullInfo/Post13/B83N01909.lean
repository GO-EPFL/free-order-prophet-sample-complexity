import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q415xInput : Cubes := ⟨⟨⟨0x04000f6000000000,true⟩,⟨0x04000fc000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040010bc40000015,true⟩,⟨0x040020788000002a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202866b9d0b,true⟩⟩⟩
def q415xLeft : Cubes := ⟨⟨⟨0x04000f6000000000,true⟩,⟨0x04000fc000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040010bc40000015,true⟩,⟨0x040020788000002a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202866b9d0b,true⟩⟩⟩
def q415xRight : Cubes := ⟨⟨⟨0x04000f6000000000,true⟩,⟨0x04000fc000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040010bc40000015,true⟩,⟨0x040020788000002a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202866b9d0b,true⟩⟩⟩
theorem q415xDone (hl : Solved p13 .post 82 1 q415xLeft) (hr : Solved p13 .post 82 1 q415xRight) :
    Solved p13 .post 83 1 q415xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q415xLeft.get 0) (y:=⟨⟨16904991277056,17317308137472⟩,⟨527765581332,659706976665⟩,⟨18400713637909,35701915648042⟩,⟨1099511627776,2209868389643⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q415xRight.get 0) (y:=⟨⟨16904991277056,17317308137472⟩,⟨659706976665,791648371999⟩,⟨18400713637909,35701915648042⟩,⟨1099511627776,2209868389643⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q415xInput.get 0) (y:=⟨⟨16904991277056,17317308137472⟩,⟨527765581332,791648371999⟩,⟨18400713637909,35701915648042⟩,⟨1099511627776,2209868389643⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨16904991277056,17317308137472⟩,⟨527765581332,791648371999⟩,⟨18400713637909,35701915648042⟩,⟨1099511627776,2209868389643⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

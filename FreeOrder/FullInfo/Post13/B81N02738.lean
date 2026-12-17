import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q163xInput : Cubes := ⟨⟨⟨0x040016e000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000cc62000000f,true⟩,⟨0x0400188c4000001f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff1f479b31,true⟩⟩⟩
def q163xLeft : Cubes := ⟨⟨⟨0x040016e000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000cc62000000f,true⟩,⟨0x040012a930000017,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001c9f011d0a0,true⟩⟩⟩
def q163xRight : Cubes := ⟨⟨⟨0x040016e000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040012a930000017,true⟩,⟨0x0400188c4000001f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001c9f011d0a0,true⟩⟩⟩
theorem q163xDone (hl : Solved p13 .post 80 1 q163xLeft) (hr : Solved p13 .post 80 1 q163xRight) :
    Solved p13 .post 81 1 q163xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q163xLeft.get 0) (y:=⟨⟨25151328485376,25563645345792⟩,⟨659706976665,791648371999⟩,⟨14045079928847,20517864079383⟩,⟨1099511627776,1966827753632⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q163xRight.get 0) (y:=⟨⟨25151328485376,25563645345792⟩,⟨659706976665,791648371999⟩,⟨20517864079383,26990648229919⟩,⟨1099511627776,1966827753632⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q163xInput.get 0) (y:=⟨⟨25151328485376,25563645345792⟩,⟨659706976665,791648371999⟩,⟨14045079928847,26990648229919⟩,⟨1099511627776,2195253074737⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨25151328485376,25563645345792⟩,⟨659706976665,791648371999⟩,⟨14045079928847,26990648229919⟩,⟨1099511627776,1966827753632⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

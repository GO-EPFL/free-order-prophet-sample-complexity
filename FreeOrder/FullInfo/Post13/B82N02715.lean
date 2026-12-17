import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q321xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x040016e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000cc62000000f,true⟩,⟨0x0400188c4000001f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff1f479b31,true⟩⟩⟩
def q321xLeft : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x040016e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04000cc62000000f,true⟩,⟨0x0400188c4000001f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff1f479932,true⟩⟩⟩
def q321xRight : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x040016e000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000cc62000000f,true⟩,⟨0x0400188c4000001f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff1f479932,true⟩⟩⟩
theorem q321xDone (hl : Solved p13 .post 81 1 q321xLeft) (hr : Solved p13 .post 81 1 q321xRight) :
    Solved p13 .post 82 1 q321xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q321xLeft.get 0) (y:=⟨⟨24739011624960,25151328485376⟩,⟨527765581332,659706976665⟩,⟨14045079928847,26990648229919⟩,⟨1099511627776,2195253074226⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q321xRight.get 0) (y:=⟨⟨24739011624960,25151328485376⟩,⟨659706976665,791648371999⟩,⟨14045079928847,26990648229919⟩,⟨1099511627776,2195253074226⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q321xInput.get 0) (y:=⟨⟨24739011624960,25151328485376⟩,⟨527765581332,791648371999⟩,⟨14045079928847,26990648229919⟩,⟨1099511627776,2195253074737⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨24739011624960,25151328485376⟩,⟨527765581332,791648371999⟩,⟨14045079928847,26990648229919⟩,⟨1099511627776,2195253074226⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

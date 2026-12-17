import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q461xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000cc62000000f,true⟩,⟨0x0400188c4000001f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040003786b53d30a,true⟩⟩⟩
def q461xLeft : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x040016e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000cc62000000f,true⟩,⟨0x0400188c4000001f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff1f479b31,true⟩⟩⟩
def q461xRight : Cubes := ⟨⟨⟨0x040016e000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000cc62000000f,true⟩,⟨0x0400188c4000001f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff1f479b31,true⟩⟩⟩
theorem q461xDone (hl : Solved p13 .post 82 1 q461xLeft) (hr : Solved p13 .post 82 1 q461xRight) :
    Solved p13 .post 83 1 q461xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q461xLeft.get 0) (y:=⟨⟨24739011624960,25151328485376⟩,⟨527765581332,791648371999⟩,⟨14045079928847,26990648229919⟩,⟨1099511627776,2195253074737⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q461xRight.get 0) (y:=⟨⟨25151328485376,25563645345792⟩,⟨527765581332,791648371999⟩,⟨14045079928847,26990648229919⟩,⟨1099511627776,2195253074737⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q461xInput.get 0) (y:=⟨⟨24739011624960,25563645345792⟩,⟨527765581332,791648371999⟩,⟨14045079928847,26990648229919⟩,⟨1099511627776,3815731614474⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨24739011624960,25563645345792⟩,⟨527765581332,791648371999⟩,⟨14045079928847,26990648229919⟩,⟨1099511627776,2195253074737⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

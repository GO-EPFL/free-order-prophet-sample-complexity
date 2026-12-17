import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q524xInput : Cubes := ⟨⟨⟨0x040012c000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040014a44000001a,true⟩,⟨0x0400284880000034,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400047214c33a4b,true⟩⟩⟩
def q524xLeft : Cubes := ⟨⟨⟨0x040012c000000000,true⟩,⟨0x0400132000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040014a44000001a,true⟩,⟨0x0400284880000034,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002042a2457a0,true⟩⟩⟩
def q524xRight : Cubes := ⟨⟨⟨0x0400132000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040014a44000001a,true⟩,⟨0x0400284880000034,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002042a2457a0,true⟩⟩⟩
theorem q524xDone (hl : Solved p13 .post 83 1 q524xLeft) (hr : Solved p13 .post 83 1 q524xRight) :
    Solved p13 .post 84 1 q524xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q524xLeft.get 0) (y:=⟨⟨20615843020800,21028159881216⟩,⟨527765581332,791648371999⟩,⟨22695680933914,44291850240052⟩,⟨1099511627776,2216910149536⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q524xRight.get 0) (y:=⟨⟨21028159881216,21440476741632⟩,⟨527765581332,791648371999⟩,⟨22695680933914,44291850240052⟩,⟨1099511627776,2216910149536⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q524xInput.get 0) (y:=⟨⟨20615843020800,21440476741632⟩,⟨527765581332,791648371999⟩,⟨22695680933914,44291850240052⟩,⟨1099511627776,4888021121611⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨20615843020800,21440476741632⟩,⟨527765581332,791648371999⟩,⟨22695680933914,44291850240052⟩,⟨1099511627776,2216910149536⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

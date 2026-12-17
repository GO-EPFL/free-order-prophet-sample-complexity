import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q435xInput : Cubes := ⟨⟨⟨0x0400132000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040014a44000001a,true⟩,⟨0x0400284880000034,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002042a2457a0,true⟩⟩⟩
def q435xLeft : Cubes := ⟨⟨⟨0x0400132000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040014a44000001a,true⟩,⟨0x0400284880000034,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002042a2457a0,true⟩⟩⟩
def q435xRight : Cubes := ⟨⟨⟨0x0400132000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040014a44000001a,true⟩,⟨0x0400284880000034,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002042a2457a0,true⟩⟩⟩
theorem q435xDone (hl : Solved p13 .post 82 1 q435xLeft) (hr : Solved p13 .post 82 1 q435xRight) :
    Solved p13 .post 83 1 q435xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q435xLeft.get 0) (y:=⟨⟨21028159881216,21440476741632⟩,⟨527765581332,659706976665⟩,⟨22695680933914,44291850240052⟩,⟨1099511627776,2216910149536⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q435xRight.get 0) (y:=⟨⟨21028159881216,21440476741632⟩,⟨659706976665,791648371999⟩,⟨22695680933914,44291850240052⟩,⟨1099511627776,2216910149536⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q435xInput.get 0) (y:=⟨⟨21028159881216,21440476741632⟩,⟨527765581332,791648371999⟩,⟨22695680933914,44291850240052⟩,⟨1099511627776,2216910149536⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨21028159881216,21440476741632⟩,⟨527765581332,791648371999⟩,⟨22695680933914,44291850240052⟩,⟨1099511627776,2216910149536⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

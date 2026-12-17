import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q278xInput : Cubes := ⟨⟨⟨0x0400132000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040014a44000001a,true⟩,⟨0x0400284880000034,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002042a2457a0,true⟩⟩⟩
def q278xLeft : Cubes := ⟨⟨⟨0x0400132000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040014a44000001a,true⟩,⟨0x04001e5e06aaaad1,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202f1c7a8c3,true⟩⟩⟩
def q278xRight : Cubes := ⟨⟨⟨0x0400132000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04001e5e06aaaad1,true⟩,⟨0x04002817cd555589,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202f1c7a8c3,true⟩⟩⟩
theorem q278xDone (hl : Solved p13 .post 81 1 q278xLeft) (hr : Solved p13 .post 81 1 q278xRight) :
    Solved p13 .post 82 1 q278xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q278xLeft.get 0) (y:=⟨⟨21028159881216,21440476741632⟩,⟨527765581332,659706976665⟩,⟨22695680933914,33389187607249⟩,⟨1099511627776,2211669584067⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q278xRight.get 0) (y:=⟨⟨21028159881216,21440476741632⟩,⟨527765581332,659706976665⟩,⟨33389187607249,44082694280585⟩,⟨1099511627776,2211669584067⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q278xInput.get 0) (y:=⟨⟨21028159881216,21440476741632⟩,⟨527765581332,659706976665⟩,⟨22695680933914,44291850240052⟩,⟨1099511627776,2216910149536⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨21028159881216,21440476741632⟩,⟨527765581332,659706976665⟩,⟨22695680933914,44082694280585⟩,⟨1099511627776,2211669584067⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

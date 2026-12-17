import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q433xInput : Cubes := ⟨⟨⟨0x040012c000000000,true⟩,⟨0x0400132000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040014a44000001a,true⟩,⟨0x0400284880000034,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002042a2457a0,true⟩⟩⟩
def q433xLeft : Cubes := ⟨⟨⟨0x040012c000000000,true⟩,⟨0x0400132000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040014a44000001a,true⟩,⟨0x0400278080000033,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff2286d7b0,true⟩⟩⟩
def q433xRight : Cubes := ⟨⟨⟨0x040012c000000000,true⟩,⟨0x0400132000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040014a44000001a,true⟩,⟨0x0400278080000033,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff2286d7b0,true⟩⟩⟩
theorem q433xDone (hl : Solved p13 .post 82 1 q433xLeft) (hr : Solved p13 .post 82 1 q433xRight) :
    Solved p13 .post 83 1 q433xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q433xLeft.get 0) (y:=⟨⟨20615843020800,21028159881216⟩,⟨527765581332,659706976665⟩,⟨22695680933914,43432856780851⟩,⟨1099511627776,2195307550640⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q433xRight.get 0) (y:=⟨⟨20615843020800,21028159881216⟩,⟨659706976665,791648371999⟩,⟨22695680933914,43432856780851⟩,⟨1099511627776,2195307550640⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q433xInput.get 0) (y:=⟨⟨20615843020800,21028159881216⟩,⟨527765581332,791648371999⟩,⟨22695680933914,44291850240052⟩,⟨1099511627776,2216910149536⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨20615843020800,21028159881216⟩,⟨527765581332,791648371999⟩,⟨22695680933914,43432856780851⟩,⟨1099511627776,2195307550640⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

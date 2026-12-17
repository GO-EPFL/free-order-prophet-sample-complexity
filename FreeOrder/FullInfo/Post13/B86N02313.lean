import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q624xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04002b6880000038,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400049d6681996b,true⟩⟩⟩
def q624xLeft : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04002b6880000038,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400049d6681996b,true⟩⟩⟩
def q624xRight : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04002b6880000038,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400049d6681996b,true⟩⟩⟩
theorem q624xDone (hl : Solved p13 .post 85 1 q624xLeft) (hr : Solved p13 .post 85 1 q624xRight) :
    Solved p13 .post 86 1 q624xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q624xLeft.get 0) (y:=⟨⟨21440476741632,22265110462464⟩,⟨527765581332,791648371999⟩,⟨1099511627776,47727824076856⟩,⟨1099511627776,5074076146027⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q624xRight.get 0) (y:=⟨⟨22265110462464,23089744183296⟩,⟨527765581332,791648371999⟩,⟨1099511627776,47727824076856⟩,⟨1099511627776,5074076146027⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q624xInput.get 0) (y:=⟨⟨21440476741632,23089744183296⟩,⟨527765581332,791648371999⟩,⟨1099511627776,47727824076856⟩,⟨1099511627776,5074076146027⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨21440476741632,23089744183296⟩,⟨527765581332,791648371999⟩,⟨1099511627776,47727824076856⟩,⟨1099511627776,5074076146027⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

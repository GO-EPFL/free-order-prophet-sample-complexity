import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q591xInput : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04002b6880000038,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400049d6681996b,true⟩⟩⟩
def q591xLeft : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040016344000001c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400049d6681996b,true⟩⟩⟩
def q591xRight : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040016344000001c,true⟩,⟨0x04002b6880000038,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400049d6681996b,true⟩⟩⟩
theorem q591xDone (hl : Solved p13 .post 84 1 q591xLeft) (hr : Solved p13 .post 84 1 q591xRight) :
    Solved p13 .post 85 1 q591xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q591xLeft.get 0) (y:=⟨⟨22265110462464,23089744183296⟩,⟨527765581332,791648371999⟩,⟨1099511627776,24413667852316⟩,⟨1099511627776,5074076146027⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q591xRight.get 0) (y:=⟨⟨22265110462464,23089744183296⟩,⟨527765581332,791648371999⟩,⟨24413667852316,47727824076856⟩,⟨1099511627776,5074076146027⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q591xInput.get 0) (y:=⟨⟨22265110462464,23089744183296⟩,⟨527765581332,791648371999⟩,⟨1099511627776,47727824076856⟩,⟨1099511627776,5074076146027⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨22265110462464,23089744183296⟩,⟨527765581332,791648371999⟩,⟨1099511627776,47727824076856⟩,⟨1099511627776,5074076146027⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

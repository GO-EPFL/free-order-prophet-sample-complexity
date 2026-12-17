import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q443xInput : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000b9a2000000e,true⟩,⟨0x040016344000001c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400034cf19c1476,true⟩⟩⟩
def q443xLeft : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x040014a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000b9a2000000e,true⟩,⟨0x040016344000001c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fd3bd1c404,true⟩⟩⟩
def q443xRight : Cubes := ⟨⟨⟨0x040014a000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000b9a2000000e,true⟩,⟨0x040016344000001c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fd3bd1c404,true⟩⟩⟩
theorem q443xDone (hl : Solved p13 .post 82 1 q443xLeft) (hr : Solved p13 .post 82 1 q443xRight) :
    Solved p13 .post 83 1 q443xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q443xLeft.get 0) (y:=⟨⟨22265110462464,22677427322880⟩,⟨527765581332,791648371999⟩,⟨12756589740046,24413667852316⟩,⟨1099511627776,2187141956612⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q443xRight.get 0) (y:=⟨⟨22677427322880,23089744183296⟩,⟨527765581332,791648371999⟩,⟨12756589740046,24413667852316⟩,⟨1099511627776,2187141956612⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q443xInput.get 0) (y:=⟨⟨22265110462464,23089744183296⟩,⟨527765581332,791648371999⟩,⟨12756589740046,24413667852316⟩,⟨1099511627776,3629005935734⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨22265110462464,23089744183296⟩,⟨527765581332,791648371999⟩,⟨12756589740046,24413667852316⟩,⟨1099511627776,2187141956612⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

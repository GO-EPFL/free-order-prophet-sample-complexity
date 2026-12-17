import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q445xInput : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x040014a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040016344000001c,true⟩,⟨0x04002b6880000038,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000204a0fa8e5a,true⟩⟩⟩
def q445xLeft : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x040014a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040016344000001c,true⟩,⟨0x04002aa080000037,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fff5690e6b,true⟩⟩⟩
def q445xRight : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x040014a000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040016344000001c,true⟩,⟨0x04002aa080000037,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fff5690e6b,true⟩⟩⟩
theorem q445xDone (hl : Solved p13 .post 82 1 q445xLeft) (hr : Solved p13 .post 82 1 q445xRight) :
    Solved p13 .post 83 1 q445xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q445xLeft.get 0) (y:=⟨⟨22265110462464,22677427322880⟩,⟨527765581332,659706976665⟩,⟨24413667852316,46868830617655⟩,⟨1099511627776,2198845591147⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q445xRight.get 0) (y:=⟨⟨22265110462464,22677427322880⟩,⟨659706976665,791648371999⟩,⟨24413667852316,46868830617655⟩,⟨1099511627776,2198845591147⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q445xInput.get 0) (y:=⟨⟨22265110462464,22677427322880⟩,⟨527765581332,791648371999⟩,⟨24413667852316,47727824076856⟩,⟨1099511627776,2218903899738⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨22265110462464,22677427322880⟩,⟨527765581332,791648371999⟩,⟨24413667852316,46868830617655⟩,⟨1099511627776,2198845591147⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

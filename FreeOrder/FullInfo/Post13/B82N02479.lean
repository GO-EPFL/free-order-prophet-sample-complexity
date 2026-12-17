import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q295xInput : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x040014a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040016344000001c,true⟩,⟨0x04002aa080000037,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fff5690e6b,true⟩⟩⟩
def q295xLeft : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x040014a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040016344000001c,true⟩,⟨0x0400205206aaaad4,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fed0a5b560,true⟩⟩⟩
def q295xRight : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x040014a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400205206aaaad4,true⟩,⟨0x04002a6fcd55558c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fed0a5b560,true⟩⟩⟩
theorem q295xDone (hl : Solved p13 .post 81 1 q295xLeft) (hr : Solved p13 .post 81 1 q295xRight) :
    Solved p13 .post 82 1 q295xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q295xLeft.get 0) (y:=⟨⟨22265110462464,22677427322880⟩,⟨527765581332,659706976665⟩,⟨24413667852316,35536671255252⟩,⟨1099511627776,2193933841760⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q295xRight.get 0) (y:=⟨⟨22265110462464,22677427322880⟩,⟨527765581332,659706976665⟩,⟨35536671255252,46659674658188⟩,⟨1099511627776,2193933841760⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q295xInput.get 0) (y:=⟨⟨22265110462464,22677427322880⟩,⟨527765581332,659706976665⟩,⟨24413667852316,46868830617655⟩,⟨1099511627776,2198845591147⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨22265110462464,22677427322880⟩,⟨527765581332,659706976665⟩,⟨24413667852316,46659674658188⟩,⟨1099511627776,2193933841760⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

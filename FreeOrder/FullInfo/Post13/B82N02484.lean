import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q298xInput : Cubes := ⟨⟨⟨0x040014a000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040016344000001c,true⟩,⟨0x04002b6880000038,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000204a0fa8e5a,true⟩⟩⟩
def q298xLeft : Cubes := ⟨⟨⟨0x040014a000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040016344000001c,true⟩,⟨0x040020b606aaaad4,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002037ede3560,true⟩⟩⟩
def q298xRight : Cubes := ⟨⟨⟨0x040014a000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040020b606aaaad4,true⟩,⟨0x04002b37cd55558d,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002037ede3560,true⟩⟩⟩
theorem q298xDone (hl : Solved p13 .post 81 1 q298xLeft) (hr : Solved p13 .post 81 1 q298xRight) :
    Solved p13 .post 82 1 q298xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q298xLeft.get 0) (y:=⟨⟨22677427322880,23089744183296⟩,⟨527765581332,659706976665⟩,⟨24413667852316,35966167984852⟩,⟨1099511627776,2214036649312⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q298xRight.get 0) (y:=⟨⟨22677427322880,23089744183296⟩,⟨527765581332,659706976665⟩,⟨35966167984852,47518668117389⟩,⟨1099511627776,2214036649312⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q298xInput.get 0) (y:=⟨⟨22677427322880,23089744183296⟩,⟨527765581332,659706976665⟩,⟨24413667852316,47727824076856⟩,⟨1099511627776,2218903899738⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨22677427322880,23089744183296⟩,⟨527765581332,659706976665⟩,⟨24413667852316,47518668117389⟩,⟨1099511627776,2214036649312⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

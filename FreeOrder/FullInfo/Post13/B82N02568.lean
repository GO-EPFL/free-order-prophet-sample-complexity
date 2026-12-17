import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q305xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400156000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040016fc4000001d,true⟩,⟨0x04002c3080000039,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002005369e234,true⟩⟩⟩
def q305xLeft : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400156000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040016fc4000001d,true⟩,⟨0x0400217e06aaaad5,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff38cf9ddf,true⟩⟩⟩
def q305xRight : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400156000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400217e06aaaad5,true⟩,⟨0x04002bffcd55558e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff38cf9ddf,true⟩⟩⟩
theorem q305xDone (hl : Solved p13 .post 81 1 q305xLeft) (hr : Solved p13 .post 81 1 q305xRight) :
    Solved p13 .post 82 1 q305xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q305xLeft.get 0) (y:=⟨⟨23089744183296,23502061043712⟩,⟨527765581332,659706976665⟩,⟨25272661311517,36825161444053⟩,⟨1099511627776,2195681418719⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q305xRight.get 0) (y:=⟨⟨23089744183296,23502061043712⟩,⟨527765581332,659706976665⟩,⟨36825161444053,48377661576590⟩,⟨1099511627776,2195681418719⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q305xInput.get 0) (y:=⟨⟨23089744183296,23502061043712⟩,⟨527765581332,659706976665⟩,⟨25272661311517,48586817536057⟩,⟨1099511627776,2200422703668⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23089744183296,23502061043712⟩,⟨527765581332,659706976665⟩,⟨25272661311517,48377661576590⟩,⟨1099511627776,2195681418719⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

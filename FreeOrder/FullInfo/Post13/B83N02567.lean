import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q451xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400156000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040016fc4000001d,true⟩,⟨0x04002cf88000003a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000204d5b81c6c,true⟩⟩⟩
def q451xLeft : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400156000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040016fc4000001d,true⟩,⟨0x04002c3080000039,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002005369e234,true⟩⟩⟩
def q451xRight : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400156000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040016fc4000001d,true⟩,⟨0x04002c3080000039,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002005369e234,true⟩⟩⟩
theorem q451xDone (hl : Solved p13 .post 82 1 q451xLeft) (hr : Solved p13 .post 82 1 q451xRight) :
    Solved p13 .post 83 1 q451xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q451xLeft.get 0) (y:=⟨⟨23089744183296,23502061043712⟩,⟨527765581332,659706976665⟩,⟨25272661311517,48586817536057⟩,⟨1099511627776,2200422703668⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q451xRight.get 0) (y:=⟨⟨23089744183296,23502061043712⟩,⟨659706976665,791648371999⟩,⟨25272661311517,48586817536057⟩,⟨1099511627776,2200422703668⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q451xInput.get 0) (y:=⟨⟨23089744183296,23502061043712⟩,⟨527765581332,791648371999⟩,⟨25272661311517,49445810995258⟩,⟨1099511627776,2219788737644⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23089744183296,23502061043712⟩,⟨527765581332,791648371999⟩,⟨25272661311517,48586817536057⟩,⟨1099511627776,2200422703668⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

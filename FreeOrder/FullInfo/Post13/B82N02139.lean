import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q263xInput : Cubes := ⟨⟨⟨0x0400114000000000,true⟩,⟨0x040011a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400131440000018,true⟩,⟨0x040024608000002f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fe296a932c,true⟩⟩⟩
def q263xLeft : Cubes := ⟨⟨⟨0x0400114000000000,true⟩,⟨0x040011a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400131440000018,true⟩,⟨0x04001ba206aaaace,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fcd37dc0f0,true⟩⟩⟩
def q263xRight : Cubes := ⟨⟨⟨0x0400114000000000,true⟩,⟨0x040011a000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04001ba206aaaace,true⟩,⟨0x0400242fcd555584,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fcd37dc0f0,true⟩⟩⟩
theorem q263xDone (hl : Solved p13 .post 81 1 q263xLeft) (hr : Solved p13 .post 81 1 q263xRight) :
    Solved p13 .post 82 1 q263xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q263xLeft.get 0) (y:=⟨⟨18966575579136,19378892439552⟩,⟨527765581332,659706976665⟩,⟨20977694015512,30382710500046⟩,⟨1099511627776,2185391620336⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q263xRight.get 0) (y:=⟨⟨18966575579136,19378892439552⟩,⟨527765581332,659706976665⟩,⟨30382710500046,39787726984580⟩,⟨1099511627776,2185391620336⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q263xInput.get 0) (y:=⟨⟨18966575579136,19378892439552⟩,⟨527765581332,659706976665⟩,⟨20977694015512,39996882944047⟩,⟨1099511627776,2191128171308⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨18966575579136,19378892439552⟩,⟨527765581332,659706976665⟩,⟨20977694015512,39787726984580⟩,⟨1099511627776,2185391620336⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

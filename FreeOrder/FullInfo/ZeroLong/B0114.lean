import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q114xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x04000000c49ba5e3,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q114xSmall : Oracle.Done pMiddleZero .long ⟨⟨18141941858304,19791209299968⟩,⟨2199023255,3298534883⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨18141941858304,19791209299968⟩,⟨2199023255,3298534883⟩,⟨1099511627776,1650229514338304⟩,⟨366685045289,549755813888⟩⟩,⟨16745,75049⟩,⟨1099510314418,1099511309621⟩,⟨13191253315781,19789010276713⟩,⟨16778,6773392⟩,⟨1099423591460,1099511309028⟩,⟨2199023255,4950688542523⟩,⟨16745,112639168⟩,⟨366685045289,549755813888⟩,⟨366685045289,549755813888⟩,⟨244314180,549755813888⟩,⟨1100229267,20695668911674⟩,⟨366685045273,549755813872⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q114xDone : Solved pMiddleZero .long 80 1 q114xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q114xInput.get 0) (y:=⟨⟨18141941858304,19791209299968⟩,⟨2199023255,3298534883⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩) (by decide +kernel)]
  exact q114xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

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
def q107xInput : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x04000000a3d70a3d,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q107xSmall : Oracle.Done pMiddleZero .long ⟨⟨16492674416640,18141941858304⟩,⟨2199023255,2748779069⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨16492674416640,18141941858304⟩,⟨2199023255,2748779069⟩,⟨1099511627776,1650229514338304⟩,⟨440019000100,549755813888⟩⟩,⟨75048,336344⟩,⟨1099506246272,1099510314436⟩,⟨12367100631454,18139742835049⟩,⟨75198,14332998⟩,⟨1099336079903,1099510311962⟩,⟨2199023255,4125573785186⟩,⟨75048,504810301⟩,⟨440019000100,549755813888⟩,⟨440019000100,549755813888⟩,⟨293174981,549755813888⟩,⟨1100229267,11094787493206⟩,⟨440019000025,549755813813⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q107xDone : Solved pMiddleZero .long 79 1 q107xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q107xInput.get 0) (y:=⟨⟨16492674416640,18141941858304⟩,⟨2199023255,2748779069⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩) (by decide +kernel)]
  exact q107xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

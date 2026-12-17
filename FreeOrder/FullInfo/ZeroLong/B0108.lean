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
def q108xInput : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x04000000a3d70a3d,true⟩,⟨0x04000000c49ba5e3,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q108xSmall : Oracle.Done pMiddleZero .long ⟨⟨16492674416640,18141941858304⟩,⟨2748779069,3298534883⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨16492674416640,18141941858304⟩,⟨2748779069,3298534883⟩,⟨1099511627776,1650229514338304⟩,⟨458403738524,549755813888⟩⟩,⟨75048,336344⟩,⟨1099506246272,1099510314436⟩,⟨11541985874117,18139193079235⟩,⟨75236,30356232⟩,⟨1099162610793,1099510311335⟩,⟨2748779069,4950688542523⟩,⟨75048,504810301⟩,⟨458403738524,549755813888⟩,⟨458403738524,549755813888⟩,⟨305424328,549755813888⟩,⟨1375519500,20695668911674⟩,⟨458403738431,549755813795⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q108xDone : Solved pMiddleZero .long 79 1 q108xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q108xInput.get 0) (y:=⟨⟨16492674416640,18141941858304⟩,⟨2748779069,3298534883⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩) (by decide +kernel)]
  exact q108xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

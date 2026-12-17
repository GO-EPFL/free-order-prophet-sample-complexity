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
def q101xInput : Cubes := ⟨⟨⟨0x04000d8000000000,true⟩,⟨0x04000f0000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x04000000c49ba5e3,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400004000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q101xSmall : Oracle.Done pMiddleZero .long ⟨⟨14843406974976,16492674416640⟩,⟨2199023255,3298534883⟩,⟨1099511627776,825664512983040⟩,⟨274877906944,549755813888⟩⟩ 78 :=
  Oracle.stop ⟨⟨⟨14843406974976,16492674416640⟩,⟨2199023255,3298534883⟩,⟨1099511627776,825664512983040⟩,⟨366682497232,549755813888⟩⟩,⟨336343,1507386⟩,⟨1099489770679,1099506246288⟩,⟨12366413436273,16490475393385⟩,⟨337015,14341959⟩,⟨1099335979115,1099506236211⟩,⟨2199023255,2476993538703⟩,⟨336343,1131952675⟩,⟨366682497232,549755813888⟩,⟨366682497232,549755813888⟩,⟨488299621,549755813888⟩,⟨1100229267,3056069616771⟩,⟨366682496896,549755813552⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q101xDone : Solved pMiddleZero .long 78 1 q101xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q101xInput.get 0) (y:=⟨⟨14843406974976,16492674416640⟩,⟨2199023255,3298534883⟩,⟨1099511627776,825664512983040⟩,⟨274877906944,549755813888⟩⟩) (by decide +kernel)]
  exact q101xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

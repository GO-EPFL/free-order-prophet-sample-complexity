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
def q136xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x04000000c49ba5e3,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040bb8c000000000,true⟩⟩,⟨⟨0x0400004000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q136xSmall : Oracle.Done pMiddleZero .long ⟨⟨24739011624960,26388279066624⟩,⟨2199023255,3298534883⟩,⟨1099511627776,3299359517048832⟩,⟨274877906944,549755813888⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨24739011624960,26388279066624⟩,⟨2199023255,3298534883⟩,⟨1099511627776,3299359517048832⟩,⟨366686806851,549755813888⟩⟩,⟨41,187⟩,⟨1099511623381,1099511626751⟩,⟨14840933074797,26386080043369⟩,⟨40,1510782⟩,⟨1099489724836,1099511626777⟩,⟨2199023255,9898078550163⟩,⟨41,561141⟩,⟨366686806851,549755813888⟩,⟨366686806851,549755813888⟩,⟨122198385,549755813888⟩,⟨1100229267,990697512298676⟩,⟨366686806851,549755813888⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q136xDone : Solved pMiddleZero .long 80 1 q136xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q136xInput.get 0) (y:=⟨⟨24739011624960,26388279066624⟩,⟨2199023255,3298534883⟩,⟨1099511627776,3299359517048832⟩,⟨274877906944,549755813888⟩⟩) (by decide +kernel)]
  exact q136xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

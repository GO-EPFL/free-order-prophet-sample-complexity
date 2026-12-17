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
def q138xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x040000010624dd2f,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400004000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q138xSmall : Oracle.Done pMiddleZero .long ⟨⟨24739011624960,26388279066624⟩,⟨4398046511,6597069767⟩,⟨1099511627776,1650229514338304⟩,⟨274877906944,549755813888⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨24739011624960,26388279066624⟩,⟨4398046511,6597069767⟩,⟨1099511627776,1650229514338304⟩,⟨366870608742,549755813888⟩⟩,⟨41,187⟩,⟨1099511623381,1099511626751⟩,⟨14837634538413,26383881020113⟩,⟨40,1515321⟩,⟨1099489663576,1099511626777⟩,⟨4398046511,9901377086547⟩,⟨41,280664⟩,⟨366870608742,549755813888⟩,⟨366870608742,549755813888⟩,⟨244437817,549755813888⟩,⟨2201941307,993346346873461⟩,⟨366870608742,549755813888⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q138xDone : Solved pMiddleZero .long 80 1 q138xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q138xInput.get 0) (y:=⟨⟨24739011624960,26388279066624⟩,⟨4398046511,6597069767⟩,⟨1099511627776,1650229514338304⟩,⟨274877906944,549755813888⟩⟩) (by decide +kernel)]
  exact q138xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

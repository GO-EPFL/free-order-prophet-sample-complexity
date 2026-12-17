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
def q132xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x040000010624dd2f,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400004000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q132xSmall : Oracle.Done pMiddleZero .long ⟨⟨23089744183296,23914377904128⟩,⟨4398046511,6597069767⟩,⟨1099511627776,1650229514338304⟩,⟨274877906944,549755813888⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨23089744183296,23914377904128⟩,⟨4398046511,6597069767⟩,⟨1099511627776,1650229514338304⟩,⟨366868845063,549755813888⟩⟩,⟨393,834⟩,⟨1099511609428,1099511618836⟩,⟨13188367096749,23909979857617⟩,⟨394,6791195⟩,⟨1099423377894,1099511618815⟩,⟨4398046511,9901377086547⟩,⟨393,1251730⟩,⟨366868845063,549755813888⟩,⟨366868845063,549755813888⟩,⟨244436641,549755813888⟩,⟨2201941307,993346346873461⟩,⟨366868845063,549755813888⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q132xDone : Solved pMiddleZero .long 79 1 q132xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q132xInput.get 0) (y:=⟨⟨23089744183296,23914377904128⟩,⟨4398046511,6597069767⟩,⟨1099511627776,1650229514338304⟩,⟨274877906944,549755813888⟩⟩) (by decide +kernel)]
  exact q132xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

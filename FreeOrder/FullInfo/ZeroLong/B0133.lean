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
def q133xInput : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x040000010624dd2f,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400004000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q133xSmall : Oracle.Done pMiddleZero .long ⟨⟨23914377904128,24739011624960⟩,⟨4398046511,6597069767⟩,⟨1099511627776,1650229514338304⟩,⟨274877906944,549755813888⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨23914377904128,24739011624960⟩,⟨4398046511,6597069767⟩,⟨1099511627776,1650229514338304⟩,⟨366870043364,549755813888⟩⟩,⟨186,394⟩,⟨1099511618812,1099511623405⟩,⟨14013000817581,24734613578449⟩,⟨185,3207934⟩,⟨1099467535525,1099511623430⟩,⟨4398046511,9901377086547⟩,⟨186,591345⟩,⟨366870043364,549755813888⟩,⟨366870043364,549755813888⟩,⟨244437440,549755813888⟩,⟨2201941307,993346346873461⟩,⟨366870043364,549755813888⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q133xDone : Solved pMiddleZero .long 79 1 q133xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q133xInput.get 0) (y:=⟨⟨23914377904128,24739011624960⟩,⟨4398046511,6597069767⟩,⟨1099511627776,1650229514338304⟩,⟨274877906944,549755813888⟩⟩) (by decide +kernel)]
  exact q133xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

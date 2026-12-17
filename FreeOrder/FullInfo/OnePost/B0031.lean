import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page19
import FreeOrder.FullInfo.PriceGrid.Page20
import FreeOrder.FullInfo.MiddleOne
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenOnePost
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q31xInput : Cubes := ⟨⟨⟨0x040009f000000000,true⟩,⟨0x04000a2000000000,true⟩⟩,⟨⟨0x0400000189374bc6,true⟩,⟨0x04000001ba5e353f,true⟩⟩,⟨⟨0x04001e4b60000000,true⟩,⟨0x0400242740000000,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400180000000000,true⟩⟩⟩
theorem q31xSmall : Oracle.Done pMiddleOne .post ⟨⟨10926396801024,11132555231232⟩,⟨6597069766,7421703487⟩,⟨33309081993216,39750996066304⟩,⟨1099511627776,26388279066624⟩⟩ 1 :=
  Oracle.stop ⟨⟨⟨10926396801024,11132555231232⟩,⟨6597069766,7421703487⟩,⟨33309081993216,39750996066304⟩,⟨1099511627776,4667011464545⟩⟩,⟨44052258,53137177⟩,⟨1098930439902,1099021546406⟩,⟨10658077577594,10932700739293⟩,⟨52833380,67823702⟩,⟨1098786357386,1098933459768⟩,⟨199854491939,268319223430⟩,⟨1334538204,1921085381⟩,⟨1099511627776,4667011464545⟩,⟨1099511627776,1099511627776⟩,⟨30412466082,36294180064⟩,⟨106267142583,145772497301⟩,⟨1099256931594,4666882482225⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q31xDone : Solved pMiddleOne .post 1 1 q31xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q31xInput.get 0) (y:=⟨⟨10926396801024,11132555231232⟩,⟨6597069766,7421703487⟩,⟨33309081993216,39750996066304⟩,⟨1099511627776,26388279066624⟩⟩) (by decide +kernel)]
  exact q31xSmall
end FreeOrder.FullInfo.Packed.GenOnePost

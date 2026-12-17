import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.MidSixPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSixSmall
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q82xInput : Cubes := ⟨⟨⟨0x0400000f00000000,true⟩,⟨0x0400001200000000,true⟩⟩,⟨⟨0x0400000e147ae147,true⟩,⟨0x04000011a9fbe76d,true⟩⟩,⟨⟨0x0400003800000000,true⟩,⟨0x0400003c00000000,true⟩⟩,⟨⟨0x0400000800000000,true⟩,⟨0x0400001000000000,true⟩⟩⟩
theorem q82xSmall : Oracle.Done pMidSix .small ⟨⟨64424509440,77309411328⟩,⟨60473139527,75866302317⟩,⟨240518168576,257698037760⟩,⟨34359738368,68719476736⟩⟩ 1 :=
  Oracle.stop ⟨⟨⟨64424509440,77309411328⟩,⟨60473139527,75866302317⟩,⟨240518168576,257698037760⟩,⟨34359738368,68103585765⟩⟩,⟨1024857528139,1036938225801⟩,⟨1815302806,2593804690⟩,⟨46643344834,64080912057⟩,⟨1037262302263,1053843789803⟩,⟨961808452,1796381959⟩,⟨13228499271,17781164606⟩,⟨224187584280,243032396673⟩,⟨7516192768,15961777914⟩,⟨7516192768,15961777914⟩,⟨34359738368,68103585765⟩,⟨6640838418,8938710457⟩,⟨5540409910,14607728094⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q82xDone : Solved pMidSix .small 1 1 q82xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q82xInput.get 0) (y:=⟨⟨64424509440,77309411328⟩,⟨60473139527,75866302317⟩,⟨240518168576,257698037760⟩,⟨34359738368,68719476736⟩⟩) (by decide +kernel)]
  exact q82xSmall
end FreeOrder.FullInfo.Packed.GenSixSmall

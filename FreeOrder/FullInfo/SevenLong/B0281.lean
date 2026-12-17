import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q281xInput : Cubes := ⟨⟨⟨0x0400013800000000,true⟩,⟨0x0400015000000000,true⟩⟩,⟨⟨0x04000011a9fbe76c,true⟩,⟨0x04000015c28f5c29,true⟩⟩,⟨⟨0x04000564e8000000,true⟩,⟨0x040006dbe0000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q281xSmall : Oracle.Done pMidSeven .long ⟨⟨1340029796352,1443109011456⟩,⟨75866302316,93458488361⟩,⟨5930947182592,7541425700864⟩,⟨0,1099511627776⟩⟩ 1 :=
  Oracle.stop ⟨⟨⟨1340029796352,1443109011456⟩,⟨75866302316,93458488361⟩,⟨5930947182592,6909295215355⟩,⟨337625369016,341541975545⟩⟩,⟨295929537669,325015022192⟩,⟨378384547287,415174571917⟩,⟨863288426496,1033873655861⟩,⟨429369889400,501430567002⟩,⟨204379717151,266404109727⟩,⟨409235355595,476741369856⟩,⟨1596292766120,2042383801154⟩,⟨337625369016,341541975545⟩,⟨337625369016,341541975545⟩,⟨53728058722,63316930994⟩,⟨232553217646,276906044118⟩,⟨0,3916606529⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q281xDone : Solved pMidSeven .long 1 1 q281xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q281xInput.get 0) (y:=⟨⟨1340029796352,1443109011456⟩,⟨75866302316,93458488361⟩,⟨5930947182592,7541425700864⟩,⟨0,1099511627776⟩⟩) (by decide +kernel)]
  exact q281xSmall
end FreeOrder.FullInfo.Packed.GenSevenLong

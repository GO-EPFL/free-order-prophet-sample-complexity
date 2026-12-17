import FreeOrder.FullInfo.FastPayment
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.MidSevenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSevenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q584xInput : Cubes := ⟨⟨⟨0x040002f400000000,true⟩,⟨0x0400030000000000,true⟩⟩,⟨⟨0x04000011a9fbe76c,true⟩,⟨0x04000015c28f5c29,true⟩⟩,⟨⟨0x0400033274000000,true⟩,⟨0x040003edf0000000,true⟩⟩,⟨⟨0x040000e000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q584xSmall : Oracle.Done pMidSeven .long ⟨⟨3246995275776,3298534883328⟩,⟨75866302316,93458488361⟩,⟨3515229405184,4320468664320⟩,⟨962072674304,1099511627776⟩⟩ 1 :=
  Oracle.stop ⟨⟨⟨3246995275776,3298534883328⟩,⟨75866302316,93458488361⟩,⟨3515229405184,4320468664320⟩,⟨962072674304,1099511627776⟩⟩,⟨54741459671,57368560543⟩,⟨872726536879,880545789092⟩,⟨2879755439308,3055984054373⟩,⟨68252909165,80117884675⟩,⟨809555203561,841556493729⟩,⟨242550828955,367239836468⟩,⟨175012963807,225426509263⟩,⟨962072674304,1099511627776⟩,⟨962072674304,1099511627776⟩,⟨244836885613,343910931626⟩,⟨130707458210,205890823294⟩,⟨919860069714,1078706482042⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q584xDone : Solved pMidSeven .long 1 1 q584xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q584xInput.get 0) (y:=⟨⟨3246995275776,3298534883328⟩,⟨75866302316,93458488361⟩,⟨3515229405184,4320468664320⟩,⟨962072674304,1099511627776⟩⟩) (by decide +kernel)]
  exact q584xSmall
end FreeOrder.FullInfo.Packed.GenSevenLong

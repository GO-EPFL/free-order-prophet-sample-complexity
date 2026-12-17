import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WidePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenWideLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q113xInput : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400003333333333,true⟩,⟨0x040000570a3d70a4,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04001c336c000021,true⟩⟩,⟨⟨0x0400004a3be112db,true⟩,⟨0x0400008000000009,true⟩⟩⟩
theorem q113xSmall : Oracle.Done pWide .long ⟨⟨23914377904128,24739011624960⟩,⟨219902325555,373833953444⟩,⟨1099511627776,31007180849185⟩,⟨318832186075,549755813897⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨23914377904128,24739011624960⟩,⟨219902325555,373833953444⟩,⟨1099511627776,31007180849185⟩,⟨341405659827,549755813897⟩⟩,⟨186,394⟩,⟨1099511618812,1099511623405⟩,⟨13371936415400,24519109299405⟩,⟨226,5746963⟩,⟨1099435987942,1099511622511⟩,⟨219902325555,10542441488728⟩,⟨186,11112⟩,⟨341405659827,549755813897⟩,⟨341405659827,549755813897⟩,⟨12106211609,549755813897⟩,⟨117662886796,1672194244591478⟩,⟨341405659808,549755813878⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q113xDone : Solved pWide .long 81 1 q113xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q113xInput.get 0) (y:=⟨⟨23914377904128,24739011624960⟩,⟨219902325555,373833953444⟩,⟨1099511627776,31007180849185⟩,⟨318832186075,549755813897⟩⟩) (by decide +kernel)]
  exact q113xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

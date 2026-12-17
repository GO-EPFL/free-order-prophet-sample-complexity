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
def q89xInput : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400003333333333,true⟩,⟨0x040000570a3d70a4,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000ad9b600000c,true⟩⟩,⟨⟨0x0400004f7a1dfa51,true⟩,⟨0x0400008000000faf,true⟩⟩⟩
theorem q89xSmall : Oracle.Done pWide .long ⟨⟨17317308137472,18141941858304⟩,⟨219902325555,373833953444⟩,⟨1099511627776,11930177634316⟩,⟨341351201361,549755817903⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨17317308137472,18141941858304⟩,⟨219902325555,373833953444⟩,⟨1099511627776,11930177634316⟩,⟨341405478474,549755817903⟩⟩,⟨75048,158878⟩,⟨1099508966569,1099510314436⟩,⟨13261047741802,17922039532749⟩,⟨91664,6356795⟩,⟨1099428602613,1099510041989⟩,⟨219902325555,4056260395670⟩,⟨75048,1723896⟩,⟨341405478474,549755817903⟩,⟨341405478474,549755817903⟩,⟨31464686015,549755817903⟩,⟨117662886796,10527223254639⟩,⟨341405470443,549755809872⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q89xDone : Solved pWide .long 80 1 q89xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q89xInput.get 0) (y:=⟨⟨17317308137472,18141941858304⟩,⟨219902325555,373833953444⟩,⟨1099511627776,11930177634316⟩,⟨341351201361,549755817903⟩⟩) (by decide +kernel)]
  exact q89xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

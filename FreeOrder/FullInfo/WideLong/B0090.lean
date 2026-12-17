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
def q90xInput : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000c9ccf878783,true⟩⟩,⟨⟨0x040000625f87041a,true⟩,⟨0x0400008000001bff,true⟩⟩⟩
theorem q90xSmall : Oracle.Done pWide .long ⟨⟨17317308137472,18141941858304⟩,⟨373833953444,527765581333⟩,⟨1099511627776,13867636197251⟩,⟨422509478938,549755821055⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨17317308137472,18141941858304⟩,⟨373833953444,527765581333⟩,⟨1099511627776,13867636197251⟩,⟨429690567537,549755821055⟩⟩,⟨75048,158878⟩,⟨1099508966569,1099510314436⟩,⟨10660842762784,17768107904860⟩,⟨105438,67653345⟩,⟨1098788008950,1099509818460⟩,⟨373833953444,6656465374688⟩,⟨75048,2003856⟩,⟨429690567537,549755821055⟩,⟨429690567537,549755821055⟩,⟨34068515255,549755821055⟩,⟨210031243783,76055185440569⟩,⟨429690553202,549755806720⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q90xDone : Solved pWide .long 81 1 q90xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q90xInput.get 0) (y:=⟨⟨17317308137472,18141941858304⟩,⟨373833953444,527765581333⟩,⟨1099511627776,13867636197251⟩,⟨422509478938,549755821055⟩⟩) (by decide +kernel)]
  exact q90xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

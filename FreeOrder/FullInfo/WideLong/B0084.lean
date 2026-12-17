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
def q84xInput : Cubes := ⟨⟨⟨0x04000d8000000000,true⟩,⟨0x04000e4000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000af547fffffc,true⟩⟩,⟨⟨0x04000060b3329081,true⟩,⟨0x04000080000109a7,true⟩⟩⟩
theorem q84xSmall : Oracle.Done pWide .long ⟨⟨14843406974976,15668040695808⟩,⟨373833953444,527765581333⟩,⟨1099511627776,12048591224828⟩,⟨415323295873,549755881895⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨14843406974976,15668040695808⟩,⟨373833953444,527765581333⟩,⟨1099511627776,12048591224828⟩,⟨429603684130,549755881895⟩⟩,⟨712038,1507386⟩,⟨1099489770679,1099500769197⟩,⟨9060083187052,15294206742364⟩,⟨1000376,290115502⟩,⟨1096830932205,1099496712170⟩,⟨373833953444,5783323787924⟩,⟨712038,16518132⟩,⟨429603684130,549755881895⟩,⟨429603684130,549755881895⟩,⟨39204105875,549755881895⟩,⟨210031243783,38923183494558⟩,⟨429603548115,549755745880⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q84xDone : Solved pWide .long 81 1 q84xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q84xInput.get 0) (y:=⟨⟨14843406974976,15668040695808⟩,⟨373833953444,527765581333⟩,⟨1099511627776,12048591224828⟩,⟨415323295873,549755881895⟩⟩) (by decide +kernel)]
  exact q84xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

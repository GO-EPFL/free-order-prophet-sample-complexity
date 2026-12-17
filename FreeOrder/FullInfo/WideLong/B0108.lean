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
def q108xInput : Cubes := ⟨⟨⟨0x040014a000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001eebde96969,true⟩⟩,⟨⟨0x040000800000004f,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q108xSmall : Oracle.Done pWide .long ⟨⟨22677427322880,23089744183296⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2124900034921⟩,⟨549755813967,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨22677427322880,23089744183296⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2124900034921⟩,⟨549755813967,1075667892541⟩⟩,⟨833,1214⟩,⟨1099511601523,1099511609450⟩,⟨21657475306116,22715910229852⟩,⟨1170,3068⟩,⟨1099511564276,1099511602434⟩,⟨373833953444,1019952016764⟩,⟨833,2347⟩,⟨549755813967,1075667892541⟩,⟨549755813967,1075667892541⟩,⟨284466516052,932162478428⟩,⟨210031243783,712228614184⟩,⟨549755812446,1075667892382⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q108xDone : Solved pWide .long 76 1 q108xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q108xInput.get 0) (y:=⟨⟨22677427322880,23089744183296⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2124900034921⟩,⟨549755813967,1099511627776⟩⟩) (by decide +kernel)]
  exact q108xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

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
def q112xInput : Cubes := ⟨⟨⟨0x0400156000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001f790bc3c3b,true⟩⟩,⟨⟨0x0400008000000025,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q112xSmall : Oracle.Done pWide .long ⟨⟨23502061043712,23914377904128⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2162796805179⟩,⟨549755813925,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨23502061043712,23914377904128⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2162796805179⟩,⟨549755813925,1085217562899⟩⟩,⟨393,574⟩,⟨1099511614932,1099511618836⟩,⟨22463918577225,23540543950684⟩,⟨552,1474⟩,⟨1099511596186,1099511615406⟩,⟨373833953444,1038142466487⟩,⟨393,1130⟩,⟨549755813925,1085217562899⟩,⟨549755813925,1085217562899⟩,⟨279482061560,932162478868⟩,⟨210031243783,729602503553⟩,⟨549755813175,1085217562824⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q112xDone : Solved pWide .long 76 1 q112xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q112xInput.get 0) (y:=⟨⟨23502061043712,23914377904128⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2162796805179⟩,⟨549755813925,1099511627776⟩⟩) (by decide +kernel)]
  exact q112xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

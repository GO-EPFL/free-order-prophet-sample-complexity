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
def q111xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400156000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001f790bc3c3b,true⟩⟩,⟨⟨0x0400008000000025,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q111xSmall : Oracle.Done pWide .long ⟨⟨23089744183296,23502061043712⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2162796805179⟩,⟨549755813925,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨23089744183296,23502061043712⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2162796805179⟩,⟨549755813925,1085217562719⟩⟩,⟨573,834⟩,⟨1099511609428,1099511614956⟩,⟨22051601716809,23128227090268⟩,⟨804,2144⟩,⟨1099511582632,1099511610060⟩,⟨373833953444,1038142466487⟩,⟨573,1641⟩,⟨549755813925,1085217562719⟩,⟨549755813925,1085217562719⟩,⟨279482061560,932162478688⟩,⟨210031243783,729602503553⟩,⟨549755812836,1085217562610⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q111xDone : Solved pWide .long 76 1 q111xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q111xInput.get 0) (y:=⟨⟨23089744183296,23502061043712⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2162796805179⟩,⟨549755813925,1099511627776⟩⟩) (by decide +kernel)]
  exact q111xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

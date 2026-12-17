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
def q110xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040010790bc3c3be,true⟩⟩,⟨⟨0x04000063b3cf214c,true⟩,⟨0x0400008000000025,true⟩⟩⟩
theorem q110xSmall : Oracle.Done pWide .long ⟨⟨23089744183296,23914377904128⟩,⟨373833953444,527765581333⟩,⟨1099511627776,18112074466238⟩,⟨428218458444,549755813925⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨23089744183296,23914377904128⟩,⟨373833953444,527765581333⟩,⟨1099511627776,18112074466238⟩,⟨429716112427,549755813925⟩⟩,⟨393,834⟩,⟨1099511609428,1099511618836⟩,⟨14395948439493,23540543950684⟩,⟨552,2264464⟩,⟨1099479714596,1099511615406⟩,⟨373833953444,8693795743803⟩,⟨393,13739⟩,⟨429716112427,549755813925⟩,⟨429716112427,549755813925⟩,⟨26086347156,549755813925⟩,⟨210031243783,376455226927344⟩,⟨429716112352,549755813850⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q110xDone : Solved pWide .long 81 1 q110xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q110xInput.get 0) (y:=⟨⟨23089744183296,23914377904128⟩,⟨373833953444,527765581333⟩,⟨1099511627776,18112074466238⟩,⟨428218458444,549755813925⟩⟩) (by decide +kernel)]
  exact q110xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

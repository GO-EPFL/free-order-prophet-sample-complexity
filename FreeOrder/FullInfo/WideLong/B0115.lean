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
def q115xInput : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400162000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000200638f0f0e,true⟩⟩,⟨⟨0x0400008000000011,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q115xSmall : Oracle.Done pWide .long ⟨⟨23914377904128,24326694764544⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2200693575438⟩,⟨549755813905,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨23914377904128,24326694764544⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2200693575438⟩,⟨549755813905,1094683927867⟩⟩,⟨270,394⟩,⟨1099511618812,1099511621533⟩,⟨22858044987916,23952860811100⟩,⟨379,1030⟩,⟨1099511605333,1099511619141⟩,⟨373833953444,1056332916212⟩,⟨270,789⟩,⟨549755813905,1094683927867⟩,⟨549755813905,1094683927867⟩,⟨274669275437,932162478991⟩,⟨210031243783,747183308845⟩,⟨549755813368,1094683927816⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q115xDone : Solved pWide .long 76 1 q115xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q115xInput.get 0) (y:=⟨⟨23914377904128,24326694764544⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2200693575438⟩,⟨549755813905,1099511627776⟩⟩) (by decide +kernel)]
  exact q115xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

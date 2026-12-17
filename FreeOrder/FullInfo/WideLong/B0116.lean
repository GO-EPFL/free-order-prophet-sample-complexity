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
def q116xInput : Cubes := ⟨⟨⟨0x0400162000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000200638f0f0e,true⟩⟩,⟨⟨0x0400008000000011,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q116xSmall : Oracle.Done pWide .long ⟨⟨24326694764544,24739011624960⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2200693575438⟩,⟨549755813905,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨24326694764544,24739011624960⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2200693575438⟩,⟨549755813905,1094683927951⟩⟩,⟨186,271⟩,⟨1099511621509,1099511623405⟩,⟨23270361848332,24365177671516⟩,⟨260,708⟩,⟨1099511612083,1099511621755⟩,⟨373833953444,1056332916212⟩,⟨186,543⟩,⟨549755813905,1094683927951⟩,⟨549755813905,1094683927951⟩,⟨274669275437,932162479075⟩,⟨210031243783,747183308845⟩,⟨549755813535,1094683927916⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q116xDone : Solved pWide .long 76 1 q116xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q116xInput.get 0) (y:=⟨⟨24326694764544,24739011624960⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2200693575438⟩,⟨549755813905,1099511627776⟩⟩) (by decide +kernel)]
  exact q116xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

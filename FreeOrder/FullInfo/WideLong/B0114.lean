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
def q114xInput : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400110638f0f0eb,true⟩⟩,⟨⟨0x04000063c5985812,true⟩,⟨0x0400008000000011,true⟩⟩⟩
theorem q114xSmall : Oracle.Done pWide .long ⟨⟨23914377904128,24739011624960⟩,⟨373833953444,527765581333⟩,⟨1099511627776,18718422790379⟩,⟨428516857874,549755813905⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨23914377904128,24739011624960⟩,⟨373833953444,527765581333⟩,⟨1099511627776,18718422790379⟩,⟨429716452660,549755813905⟩⟩,⟨186,394⟩,⟨1099511618812,1099511623405⟩,⟨14929534964737,24365177671516⟩,⟨260,1393815⟩,⟨1099491308276,1099511621755⟩,⟨373833953444,8984842939391⟩,⟨186,6708⟩,⟨429716452660,549755813905⟩,⟨429716452660,549755813905⟩,⟨25241348677,549755813905⟩,⟨210031243783,474976573255579⟩,⟨429716452625,549755813870⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q114xDone : Solved pWide .long 81 1 q114xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q114xInput.get 0) (y:=⟨⟨23914377904128,24739011624960⟩,⟨373833953444,527765581333⟩,⟨1099511627776,18718422790379⟩,⟨428516857874,549755813905⟩⟩) (by decide +kernel)]
  exact q114xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

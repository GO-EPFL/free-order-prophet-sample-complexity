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
def q117xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400003333333333,true⟩,⟨0x040000570a3d70a4,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04001d236c000022,true⟩⟩,⟨⟨0x0400004ae0dcb0b8,true⟩,⟨0x0400008000000004,true⟩⟩⟩
theorem q117xSmall : Oracle.Done pWide .long ⟨⟨24739011624960,25563645345792⟩,⟨219902325555,373833953444⟩,⟨1099511627776,32037973000226⟩,⟨321600139448,549755813892⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨24739011624960,25563645345792⟩,⟨219902325555,373833953444⟩,⟨1099511627776,32037973000226⟩,⟨341406284951,549755813892⟩⟩,⟨87,187⟩,⟨1099511623381,1099511625667⟩,⟨13846100804878,25343743020237⟩,⟨106,3733782⟩,⟨1099460874644,1099511625227⟩,⟨219902325555,10892910820082⟩,⟨87,5449⟩,⟨341406284951,549755813892⟩,⟨341406284951,549755813892⟩,⟨11716726900,549755813892⟩,⟨117662886796,2226355433773621⟩,⟨341406284942,549755813883⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q117xDone : Solved pWide .long 81 1 q117xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q117xInput.get 0) (y:=⟨⟨24739011624960,25563645345792⟩,⟨219902325555,373833953444⟩,⟨1099511627776,32037973000226⟩,⟨321600139448,549755813892⟩⟩) (by decide +kernel)]
  exact q117xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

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
def q119xInput : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400003333333333,true⟩,⟨0x040000570a3d70a4,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04001e136c000023,true⟩⟩,⟨⟨0x0400004b7016159b,true⟩,⟨0x0400008000000002,true⟩⟩⟩
theorem q119xSmall : Oracle.Done pWide .long ⟨⟨25563645345792,26388279066624⟩,⟨219902325555,373833953444⟩,⟨1099511627776,33068765151267⟩,⟨324003042715,549755813890⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨25563645345792,26388279066624⟩,⟨219902325555,373833953444⟩,⟨1099511627776,33068765151267⟩,⟨341406691086,549755813890⟩⟩,⟨41,88⟩,⟨1099511625642,1099511626751⟩,⟨14320265194356,26168376741069⟩,⟨49,2425826⟩,⟨1099477607494,1099511626561⟩,⟨219902325555,11243380151436⟩,⟨41,2647⟩,⟨341406691086,549755813890⟩,⟨341406691086,549755813890⟩,⟨11351516300,549755813890⟩,⟨117662886796,2967101160366396⟩,⟨341406691082,549755813886⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q119xDone : Solved pWide .long 81 1 q119xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q119xInput.get 0) (y:=⟨⟨25563645345792,26388279066624⟩,⟨219902325555,373833953444⟩,⟨1099511627776,33068765151267⟩,⟨324003042715,549755813890⟩⟩) (by decide +kernel)]
  exact q119xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

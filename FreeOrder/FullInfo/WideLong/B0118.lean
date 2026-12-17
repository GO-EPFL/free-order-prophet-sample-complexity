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
def q118xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04001193661e1e18,true⟩⟩,⟨⟨0x04000063d3d2aea5,true⟩,⟨0x0400008000000008,true⟩⟩⟩
theorem q118xSmall : Oracle.Done pWide .long ⟨⟨24739011624960,25563645345792⟩,⟨373833953444,527765581333⟩,⟨1099511627776,19324771114520⟩,⟨428755562149,549755813896⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨24739011624960,25563645345792⟩,⟨373833953444,527765581333⟩,⟨1099511627776,19324771114520⟩,⟨429716662085,549755813896⟩⟩,⟨87,187⟩,⟨1099511623381,1099511625667⟩,⟨15463121489981,25189811392348⟩,⟨122,857916⟩,⟨1099498704449,1099511624859⟩,⟨373833953444,9275890134979⟩,⟨87,3287⟩,⟨429716662085,549755813896⟩,⟨429716662085,549755813896⟩,⟨24449369351,549755813896⟩,⟨210031243783,599825266752371⟩,⟨429716662069,549755813880⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q118xDone : Solved pWide .long 81 1 q118xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q118xInput.get 0) (y:=⟨⟨24739011624960,25563645345792⟩,⟨373833953444,527765581333⟩,⟨1099511627776,19324771114520⟩,⟨428755562149,549755813896⟩⟩) (by decide +kernel)]
  exact q118xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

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
def q120xInput : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04001220934b4b45,true⟩⟩,⟨⟨0x04000063df35da44,true⟩,⟨0x0400008000000003,true⟩⟩⟩
theorem q120xSmall : Oracle.Done pWide .long ⟨⟨25563645345792,26388279066624⟩,⟨373833953444,527765581333⟩,⟨1099511627776,19931119438661⟩,⟨428946610756,549755813891⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨25563645345792,26388279066624⟩,⟨373833953444,527765581333⟩,⟨1099511627776,19931119438661⟩,⟨429716790992,549755813891⟩⟩,⟨41,88⟩,⟨1099511625642,1099511626751⟩,⟨15996708015225,26014445113180⟩,⟨57,528061⟩,⟨1099503416997,1099511626371⟩,⟨373833953444,9566937330567⟩,⟨41,1596⟩,⟨429716790992,549755813891⟩,⟨429716790992,549755813891⟩,⟨23705573076,549755813891⟩,⟨210031243783,758150820996130⟩,⟨429716790985,549755813884⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q120xDone : Solved pWide .long 81 1 q120xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q120xInput.get 0) (y:=⟨⟨25563645345792,26388279066624⟩,⟨373833953444,527765581333⟩,⟨1099511627776,19931119438661⟩,⟨428946610756,549755813891⟩⟩) (by decide +kernel)]
  exact q120xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

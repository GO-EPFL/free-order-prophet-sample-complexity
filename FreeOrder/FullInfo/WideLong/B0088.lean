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
def q88xInput : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x04000fc000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000c0fa25a5a56,true⟩⟩,⟨⟨0x04000061f12c21e2,true⟩,⟨0x0400008000003b46,true⟩⟩⟩
theorem q88xSmall : Oracle.Done pWide .long ⟨⟨16492674416640,17317308137472⟩,⟨373833953444,527765581333⟩,⟨1099511627776,13261287873110⟩,⟨420658029026,549755829062⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨16492674416640,17317308137472⟩,⟨373833953444,527765581333⟩,⟨1099511627776,13261287873110⟩,⟨429674061556,549755829062⟩⟩,⟨158877,336344⟩,⟨1099506246272,1099508966587⟩,⟨10127256237540,16943474184028⟩,⟨223213,109913194⟩,⟨1098389338676,1099507964851⟩,⟨373833953444,6365418179100⟩,⟨158877,4056669⟩,⟨429674061556,549755829062⟩,⟨429674061556,549755829062⟩,⟨35624867761,549755829062⟩,⟨210031243783,60774586890665⟩,⟨429674031207,549755798713⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q88xDone : Solved pWide .long 81 1 q88xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q88xInput.get 0) (y:=⟨⟨16492674416640,17317308137472⟩,⟨373833953444,527765581333⟩,⟨1099511627776,13261287873110⟩,⟨420658029026,549755829062⟩⟩) (by decide +kernel)]
  exact q88xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

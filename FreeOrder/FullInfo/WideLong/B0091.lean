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
def q91xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x0400003333333333,true⟩,⟨0x040000570a3d70a4,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000b51b600000c,true⟩⟩,⟨⟨0x0400004f7b4ab8f7,true⟩,⟨0x0400008000000768,true⟩⟩⟩
theorem q91xSmall : Oracle.Done pWide .long ⟨⟨18141941858304,18966575579136⟩,⟨219902325555,373833953444⟩,⟨1099511627776,12445573709836⟩,⟨341370910967,549755815784⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨18141941858304,18966575579136⟩,⟨219902325555,373833953444⟩,⟨1099511627776,12445573709836⟩,⟨341406354638,549755815784⟩⟩,⟨35450,75049⟩,⟨1099510314418,1099510980814⟩,⟨13910446796957,18746673253581⟩,⟨43298,3521543⟩,⟨1099463553510,1099510846248⟩,⟨219902325555,4231495061347⟩,⟨35450,849494⟩,⟨341406354638,549755815784⟩,⟨341406354638,549755815784⟩,⟨30161747901,549755815784⟩,⟨117662886796,12020748920718⟩,⟨341406350845,549755811991⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q91xDone : Solved pWide .long 80 1 q91xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q91xInput.get 0) (y:=⟨⟨18141941858304,18966575579136⟩,⟨219902325555,373833953444⟩,⟨1099511627776,12445573709836⟩,⟨341370910967,549755815784⟩⟩) (by decide +kernel)]
  exact q91xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

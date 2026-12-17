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
def q92xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000d29fcb4b4b0,true⟩⟩,⟨⟨0x04000062b6d0e92b,true⟩,⟨0x0400008000000d39,true⟩⟩⟩
theorem q92xSmall : Oracle.Done pWide .long ⟨⟨18141941858304,18966575579136⟩,⟨373833953444,527765581333⟩,⟨1099511627776,14473984521392⟩,⟨423973939499,549755817273⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨18141941858304,18966575579136⟩,⟨373833953444,527765581333⟩,⟨1099511627776,14473984521392⟩,⟨429700728159,549755817273⟩⟩,⟨35450,75049⟩,⟨1099510314418,1099510980814⟩,⟨11194429288028,18592741625692⟩,⟨49805,41641726⟩,⟨1099046020222,1099510735769⟩,⟨373833953444,6947512570276⟩,⟨35450,987946⟩,⟨429700728159,549755817273⟩,⟨429700728159,549755817273⟩,⟨32642079060,549755817273⟩,⟨210031243783,95277776615113⟩,⟨429700721388,549755810502⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q92xDone : Solved pWide .long 81 1 q92xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q92xInput.get 0) (y:=⟨⟨18141941858304,18966575579136⟩,⟨373833953444,527765581333⟩,⟨1099511627776,14473984521392⟩,⟨423973939499,549755817273⟩⟩) (by decide +kernel)]
  exact q92xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

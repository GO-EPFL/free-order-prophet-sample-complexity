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
def q94xInput : Cubes := ⟨⟨⟨0x0400114000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000db729e1e1dd,true⟩⟩,⟨⟨0x04000062fc08427e,true⟩,⟨0x040000800000063f,true⟩⟩⟩
theorem q94xSmall : Oracle.Done pWide .long ⟨⟨18966575579136,19791209299968⟩,⟨373833953444,527765581333⟩,⟨1099511627776,15080332845533⟩,⟨425135194750,549755815487⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨18966575579136,19791209299968⟩,⟨373833953444,527765581333⟩,⟨1099511627776,15080332845533⟩,⟨429706982753,549755815487⟩⟩,⟨16745,35451⟩,⟨1099510980795,1099511309621⟩,⟨11728015813273,19417375346524⟩,⟨23525,25631155⟩,⟨1099212600157,1099511188800⟩,⟨373833953444,7238559765863⟩,⟨16745,486228⟩,⟨429706982753,549755815487⟩,⟨429706982753,549755815487⟩,⟨31330066047,549755815487⟩,⟨210031243783,119485826980389⟩,⟨429706979555,549755812289⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q94xDone : Solved pWide .long 81 1 q94xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q94xInput.get 0) (y:=⟨⟨18966575579136,19791209299968⟩,⟨373833953444,527765581333⟩,⟨1099511627776,15080332845533⟩,⟨425135194750,549755815487⟩⟩) (by decide +kernel)]
  exact q94xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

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
def q99xInput : Cubes := ⟨⟨⟨0x040012c000000000,true⟩,⟨0x0400132000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001dd1843c3c3,true⟩⟩,⟨⟨0x0400008000000164,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q99xSmall : Oracle.Done pWide .long ⟨⟨20615843020800,21028159881216⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2049106494403⟩,⟨549755814244,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨20615843020800,21028159881216⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2049106494403⟩,⟨549755814244,1056309575675⟩⟩,⟨5436,7911⟩,⟨1099511471533,1099511518377⟩,⟨19632271903485,20654325927772⟩,⟨7637,19351⟩,⟨1099511262904,1099511476678⟩,⟨373833953444,983571117315⟩,⟨5436,14744⟩,⟨549755814244,1056309575675⟩,⟨549755814244,1056309575675⟩,⟨294988528829,932162473825⟩,⟨210031243783,678090971537⟩,⟨549755805151,1056309574637⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q99xDone : Solved pWide .long 76 1 q99xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q99xInput.get 0) (y:=⟨⟨20615843020800,21028159881216⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2049106494403⟩,⟨549755814244,1099511627776⟩⟩) (by decide +kernel)]
  exact q99xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

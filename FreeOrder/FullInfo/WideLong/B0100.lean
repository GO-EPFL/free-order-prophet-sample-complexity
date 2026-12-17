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
def q100xInput : Cubes := ⟨⟨⟨0x0400132000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001dd1843c3c3,true⟩⟩,⟨⟨0x0400008000000164,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q100xSmall : Oracle.Done pWide .long ⟨⟨21028159881216,21440476741632⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2049106494403⟩,⟨549755814244,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨21028159881216,21440476741632⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2049106494403⟩,⟨549755814244,1056309577375⟩⟩,⟨3736,5437⟩,⟨1099511518356,1099511551188⟩,⟨20044588763901,21066642788188⟩,⟨5248,13300⟩,⟨1099511372011,1099511521977⟩,⟨373833953444,983571117315⟩,⟨3736,10133⟩,⟨549755814244,1056309577375⟩,⟨549755814244,1056309577375⟩,⟨294988528829,932162475525⟩,⟨210031243783,678090971537⟩,⟨549755807994,1056309576662⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q100xDone : Solved pWide .long 76 1 q100xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q100xInput.get 0) (y:=⟨⟨21028159881216,21440476741632⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2049106494403⟩,⟨549755814244,1099511627776⟩⟩) (by decide +kernel)]
  exact q100xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

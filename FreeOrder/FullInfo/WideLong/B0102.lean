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
def q102xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000f5eb1696964,true⟩⟩,⟨⟨0x0400006381b5d88d,true⟩,⟨0x04000080000000a8,true⟩⟩⟩
theorem q102xSmall : Oracle.Done pWide .long ⟨⟨21440476741632,22265110462464⟩,⟨373833953444,527765581333⟩,⟨1099511627776,16899377817956⟩,⟨427377940621,549755814056⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨21440476741632,22265110462464⟩,⟨373833953444,527765581333⟩,⟨1099511627776,16899377817956⟩,⟨429714661692,549755814056⟩⟩,⟨1764,3737⟩,⟨1099511551167,1099511590291⟩,⟨13328775389005,21891276509020⟩,⟨2478,5977046⟩,⟨1099433194285,1099511575962⟩,⟨373833953444,8111701352627⟩,⟨1764,57438⟩,⟨429714661692,549755814056⟩,⟨429714661692,549755814056⟩,⟨27958204866,549755814056⟩,⟨210031243783,237157199034250⟩,⟨429714661356,549755813720⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q102xDone : Solved pWide .long 81 1 q102xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q102xInput.get 0) (y:=⟨⟨21440476741632,22265110462464⟩,⟨373833953444,527765581333⟩,⟨1099511627776,16899377817956⟩,⟨427377940621,549755814056⟩⟩) (by decide +kernel)]
  exact q102xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

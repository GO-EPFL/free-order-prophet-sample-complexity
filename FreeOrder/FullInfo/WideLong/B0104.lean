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
def q104xInput : Cubes := ⟨⟨⟨0x040013e000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001e5eb169696,true⟩⟩,⟨⟨0x04000080000000a8,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q104xSmall : Oracle.Done pWide .long ⟨⟨21852793602048,22265110462464⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2087003264662⟩,⟨549755814056,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨21852793602048,22265110462464⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2087003264662⟩,⟨549755814056,1066032677844⟩⟩,⟨1764,2569⟩,⟨1099511574148,1099511590291⟩,⟨20851032035009,21891276509020⟩,⟨2478,6388⟩,⟨1099511500246,1099511575962⟩,⟨373833953444,1001761567039⟩,⟨1764,4877⟩,⟨549755814056,1066032677844⟩,⟨549755814056,1066032677844⟩,⟨289631990628,932162477497⟩,⟨210031243783,695058979702⟩,⟨549755810972,1066032677508⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q104xDone : Solved pWide .long 76 1 q104xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q104xInput.get 0) (y:=⟨⟨21852793602048,22265110462464⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2087003264662⟩,⟨549755814056,1099511627776⟩⟩) (by decide +kernel)]
  exact q104xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

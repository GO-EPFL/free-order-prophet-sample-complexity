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
def q103xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x040013e000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001e5eb169696,true⟩⟩,⟨⟨0x04000080000000a8,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q103xSmall : Oracle.Done pWide .long ⟨⟨21440476741632,21852793602048⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2087003264662⟩,⟨549755814056,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨21440476741632,21852793602048⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2087003264662⟩,⟨549755814056,1066032677040⟩⟩,⟨2568,3737⟩,⟨1099511551167,1099511574169⟩,⟨20438715174593,21478959648604⟩,⟨3607,9294⟩,⟨1099511445716,1099511553707⟩,⟨373833953444,1001761567039⟩,⟨2568,7094⟩,⟨549755814056,1066032677040⟩,⟨549755814056,1066032677040⟩,⟨289631990628,932162476693⟩,⟨210031243783,695058979702⟩,⟨549755809571,1066032676550⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q103xDone : Solved pWide .long 76 1 q103xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q103xInput.get 0) (y:=⟨⟨21440476741632,21852793602048⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2087003264662⟩,⟨549755814056,1099511627776⟩⟩) (by decide +kernel)]
  exact q103xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

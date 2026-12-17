import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q139xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q139xSmall : Oracle.Done pMiddleZero .long ⟨⟨24739011624960,26388279066624⟩,⟨2199023255,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨24739011624960,26388279066624⟩,⟨2199023255,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩,⟨41,187⟩,⟨1099511623381,1099511626751⟩,⟨19785024546803,26386080043369⟩,⟨40,16841⟩,⟨1099511307891,1099511626777⟩,⟨2199023255,4953987078157⟩,⟨41,140426⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨732092636,824633720832⟩,⟨1100229267,20747330025969⟩,⟨549753164107,824633720832⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q139xDone : Solved pMiddleZero .long 80 1 q139xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q139xInput.get 0) (y:=⟨⟨24739011624960,26388279066624⟩,⟨2199023255,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q139xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

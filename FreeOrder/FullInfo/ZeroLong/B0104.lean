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
def q104xInput : Cubes := ⟨⟨⟨0x04000d8000000000,true⟩,⟨0x04000f0000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400bc7c00000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q104xSmall : Oracle.Done pMiddleZero .long ⟨⟨14843406974976,16492674416640⟩,⟨2199023255,6597069767⟩,⟨1099511627776,207240761966592⟩,⟨549755813888,824633720832⟩⟩ 78 :=
  Oracle.stop ⟨⟨⟨14843406974976,16492674416640⟩,⟨2199023255,6597069767⟩,⟨1099511627776,207240761966592⟩,⟨549755813888,824633720832⟩⟩,⟨336343,1507386⟩,⟨1099489770679,1099506246288⟩,⟨13599962403111,16490475393385⟩,⟨337015,4670580⟩,⟨1099449186354,1099506236211⟩,⟨2199023255,1243444571865⟩,⟨336343,284118709⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨2916718236,824633720832⟩,⟨1100229267,940697033441⟩,⟨549512733578,824633720496⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q104xDone : Solved pMiddleZero .long 78 1 q104xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q104xInput.get 0) (y:=⟨⟨14843406974976,16492674416640⟩,⟨2199023255,6597069767⟩,⟨1099511627776,207240761966592⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q104xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

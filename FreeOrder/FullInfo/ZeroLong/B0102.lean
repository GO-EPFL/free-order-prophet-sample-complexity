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
def q102xInput : Cubes := ⟨⟨⟨0x04000d8000000000,true⟩,⟨0x04000f0000000000,true⟩⟩,⟨⟨0x04000000c49ba5e3,true⟩,⟨0x040000010624dd2f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400004000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q102xSmall : Oracle.Done pMiddleZero .long ⟨⟨14843406974976,16492674416640⟩,⟨3298534883,4398046511⟩,⟨1099511627776,825664512983040⟩,⟨274877906944,549755813888⟩⟩ 78 :=
  Oracle.stop ⟨⟨⟨14843406974976,16492674416640⟩,⟨3298534883,4398046511⟩,⟨1099511627776,825664512983040⟩,⟨412615053388,549755813888⟩⟩,⟨336343,1507386⟩,⟨1099489770679,1099506246288⟩,⟨11540748923121,16489375881757⟩,⟨337353,30390403⟩,⟨1099162252105,1099506231141⟩,⟨3298534883,3302658051855⟩,⟨336343,1131952675⟩,⟨412615053388,549755813888⟩,⟨412615053388,549755813888⟩,⟨549466571,549755813888⟩,⟨1650901366,5914301696279⟩,⟨412615052883,549755813383⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q102xDone : Solved pMiddleZero .long 78 1 q102xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q102xInput.get 0) (y:=⟨⟨14843406974976,16492674416640⟩,⟨3298534883,4398046511⟩,⟨1099511627776,825664512983040⟩,⟨274877906944,549755813888⟩⟩) (by decide +kernel)]
  exact q102xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

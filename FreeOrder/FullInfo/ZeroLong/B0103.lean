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
def q103xInput : Cubes := ⟨⟨⟨0x04000d8000000000,true⟩,⟨0x04000f0000000000,true⟩⟩,⟨⟨0x040000010624dd2f,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040177f800000000,true⟩⟩,⟨⟨0x0400004000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q103xSmall : Oracle.Done pMiddleZero .long ⟨⟨14843406974976,16492674416640⟩,⟨4398046511,6597069767⟩,⟨1099511627776,413382012305408⟩,⟨274877906944,549755813888⟩⟩ 78 :=
  Oracle.stop ⟨⟨⟨14843406974976,16492674416640⟩,⟨4398046511,6597069767⟩,⟨1099511627776,413382012305408⟩,⟨366866299703,549755813888⟩⟩,⟨336343,1507386⟩,⟨1099489770679,1099506246288⟩,⟨12363114901014,16488276370129⟩,⟨337690,14385049⟩,⟨1099335494538,1099506226087⟩,⟨4398046511,2480292073962⟩,⟨336343,566730031⟩,⟨366866299703,549755813888⟩,⟨366866299703,549755813888⟩,⟨975789343,549755813888⟩,⟨2201941307,3064476416490⟩,⟨366866299030,549755813215⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q103xDone : Solved pMiddleZero .long 78 1 q103xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q103xInput.get 0) (y:=⟨⟨14843406974976,16492674416640⟩,⟨4398046511,6597069767⟩,⟨1099511627776,413382012305408⟩,⟨274877906944,549755813888⟩⟩) (by decide +kernel)]
  exact q103xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

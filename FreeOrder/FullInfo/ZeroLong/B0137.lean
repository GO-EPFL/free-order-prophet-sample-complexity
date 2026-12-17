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
def q137xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x04000000c49ba5e3,true⟩,⟨0x040000010624dd2f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400004000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q137xSmall : Oracle.Done pMiddleZero .long ⟨⟨24739011624960,26388279066624⟩,⟨3298534883,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨274877906944,549755813888⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨24739011624960,26388279066624⟩,⟨3298534883,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨412626534277,549755813888⟩⟩,⟨41,187⟩,⟨1099511623381,1099511626751⟩,⟨18138093567762,26384980531741⟩,⟨40,75312⟩,⟨1099510310079,1099511626777⟩,⟨3298534883,6600918057198⟩,⟨41,280664⟩,⟨412626534277,549755813888⟩,⟨412626534277,549755813888⟩,⟨274923983,549755813888⟩,⟨1650901366,72862408399541⟩,⟨412626534277,549755813888⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q137xDone : Solved pMiddleZero .long 79 1 q137xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q137xInput.get 0) (y:=⟨⟨24739011624960,26388279066624⟩,⟨3298534883,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨274877906944,549755813888⟩⟩) (by decide +kernel)]
  exact q137xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

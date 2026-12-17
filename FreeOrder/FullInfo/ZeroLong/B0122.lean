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
def q122xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x04000000c49ba5e3,true⟩,⟨0x040000010624dd2f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q122xSmall : Oracle.Done pMiddleZero .long ⟨⟨19791209299968,21440476741632⟩,⟨3298534883,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨19791209299968,21440476741632⟩,⟨3298534883,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨412624013269,549755813888⟩⟩,⟨3736,16746⟩,⟨1099511309602,1099511551188⟩,⟨13190291242770,21437178206749⟩,⟨3747,6779321⟩,⟨1099423520330,1099511550974⟩,⟨3298534883,6600918057198⟩,⟨3736,25133653⟩,⟨412624013269,549755813888⟩,⟨412624013269,549755813888⟩,⟨274922304,549755813888⟩,⟨1650901366,72862408399541⟩,⟨412624013264,549755813883⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q122xDone : Solved pMiddleZero .long 80 1 q122xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q122xInput.get 0) (y:=⟨⟨19791209299968,21440476741632⟩,⟨3298534883,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩) (by decide +kernel)]
  exact q122xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

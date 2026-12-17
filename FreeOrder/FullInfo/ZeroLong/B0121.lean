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
def q121xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x04000000c49ba5e3,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q121xSmall : Oracle.Done pMiddleZero .long ⟨⟨19791209299968,21440476741632⟩,⟨2199023255,3298534883⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨19791209299968,21440476741632⟩,⟨2199023255,3298534883⟩,⟨1099511627776,1650229514338304⟩,⟨366686806632,549755813888⟩⟩,⟨3736,16746⟩,⟨1099511309602,1099511551188⟩,⟨14840520757445,21438277718377⟩,⟨3743,1511349⟩,⟨1099489717182,1099511551052⟩,⟨2199023255,4950688542523⟩,⟨3736,25133653⟩,⟨366686806632,549755813888⟩,⟨366686806632,549755813888⟩,⟨244315353,549755813888⟩,⟨1100229267,20695668911674⟩,⟨366686806629,549755813885⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q121xDone : Solved pMiddleZero .long 80 1 q121xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q121xInput.get 0) (y:=⟨⟨19791209299968,21440476741632⟩,⟨2199023255,3298534883⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩) (by decide +kernel)]
  exact q121xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

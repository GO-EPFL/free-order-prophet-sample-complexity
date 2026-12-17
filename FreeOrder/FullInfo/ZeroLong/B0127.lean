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
def q127xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x040000010624dd2f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400004000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q127xSmall : Oracle.Done pMiddleZero .long ⟨⟨21440476741632,23089744183296⟩,⟨2199023255,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨274877906944,549755813888⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨21440476741632,23089744183296⟩,⟨2199023255,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨275015104669,549755813888⟩⟩,⟨833,3737⟩,⟨1099511551167,1099511609450⟩,⟨14839558684434,23087545160041⟩,⟨834,1512672⟩,⟨1099489699326,1099511609430⟩,⟨2199023255,6600918057198⟩,⟨833,5608770⟩,⟨275015104669,549755813888⟩,⟨275015104669,549755813888⟩,⟨183236515,549755813888⟩,⟨1100229267,72862408399541⟩,⟨275015104669,549755813888⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q127xDone : Solved pMiddleZero .long 80 1 q127xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q127xInput.get 0) (y:=⟨⟨21440476741632,23089744183296⟩,⟨2199023255,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨274877906944,549755813888⟩⟩) (by decide +kernel)]
  exact q127xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

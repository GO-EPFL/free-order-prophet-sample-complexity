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
def q130xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x040000010624dd2f,true⟩⟩,⟨⟨0x0402eef000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q130xSmall : Oracle.Done pMiddleZero .long ⟨⟨21440476741632,23089744183296⟩,⟨2199023255,4398046511⟩,⟨825664512983040,1650229514338304⟩,⟨549755813888,824633720832⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨21440476741632,23089744183296⟩,⟨2199023255,4398046511⟩,⟨825664512983040,1650229514338304⟩,⟨549755813888,824633720832⟩⟩,⟨833,3737⟩,⟨1099511551167,1099511609450⟩,⟨14839558684434,21438415157745⟩,⟨3742,1512672⟩,⟨1099489699326,1099511551073⟩,⟨1651329025551,6600918057198⟩,⟨625530,5608770⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨366290206,1098138955⟩,⟨1455564891734,72862408399541⟩,⟨549384132061,824632892738⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q130xDone : Solved pMiddleZero .long 79 1 q130xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q130xInput.get 0) (y:=⟨⟨21440476741632,23089744183296⟩,⟨2199023255,4398046511⟩,⟨825664512983040,1650229514338304⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q130xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

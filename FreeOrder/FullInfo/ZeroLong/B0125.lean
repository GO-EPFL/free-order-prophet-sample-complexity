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
def q125xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x040000010624dd2f,true⟩⟩,⟨⟨0x0402eef000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q125xSmall : Oracle.Done pMiddleZero .long ⟨⟨19791209299968,21440476741632⟩,⟨2199023255,4398046511⟩,⟨825664512983040,1650229514338304⟩,⟨549755813888,824633720832⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨19791209299968,21440476741632⟩,⟨2199023255,4398046511⟩,⟨825664512983040,1650229514338304⟩,⟨549755813888,824633720832⟩⟩,⟨3736,16746⟩,⟨1099511309602,1099511551188⟩,⟨13190291242770,19789147716081⟩,⟨16776,6779321⟩,⟨1099423520330,1099511309064⟩,⟨1651329025551,6600918057198⟩,⟨2805502,25133653⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨366290206,1098138955⟩,⟨1455564891734,72862408399541⟩,⟨548090257614,824630006829⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q125xDone : Solved pMiddleZero .long 79 1 q125xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q125xInput.get 0) (y:=⟨⟨19791209299968,21440476741632⟩,⟨2199023255,4398046511⟩,⟨825664512983040,1650229514338304⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q125xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

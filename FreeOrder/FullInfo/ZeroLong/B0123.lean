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
def q123xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x040000010624dd2f,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q123xSmall : Oracle.Done pMiddleZero .long ⟨⟨19791209299968,21440476741632⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨0,549755813888⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨19791209299968,21440476741632⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨366870608527,549755813888⟩⟩,⟨3736,16746⟩,⟨1099511309602,1099511551188⟩,⟨14837222221811,21436078695121⟩,⟨3750,1515890⟩,⟨1099489655897,1099511550916⟩,⟨4398046511,4953987078157⟩,⟨3736,12575200⟩,⟨366870608527,549755813888⟩,⟨366870608527,549755813888⟩,⟨488550123,549755813888⟩,⟨2201941307,20747330025969⟩,⟨366870608520,549755813881⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q123xDone : Solved pMiddleZero .long 80 1 q123xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q123xInput.get 0) (y:=⟨⟨19791209299968,21440476741632⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨0,549755813888⟩⟩) (by decide +kernel)]
  exact q123xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

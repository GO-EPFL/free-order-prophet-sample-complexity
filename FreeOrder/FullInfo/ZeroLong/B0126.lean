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
def q126xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x040000010624dd2f,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q126xSmall : Oracle.Done pMiddleZero .long ⟨⟨19791209299968,21440476741632⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨19791209299968,21440476741632⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩,⟨3736,16746⟩,⟨1099511309602,1099511551188⟩,⟨14837222221811,21436078695121⟩,⟨3750,1515890⟩,⟨1099489655897,1099511550916⟩,⟨4398046511,4953987078157⟩,⟨3736,12575200⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨732092636,824633720832⟩,⟨2201941307,20747330025969⟩,⟨549518525060,824633720825⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q126xDone : Solved pMiddleZero .long 79 1 q126xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q126xInput.get 0) (y:=⟨⟨19791209299968,21440476741632⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q126xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

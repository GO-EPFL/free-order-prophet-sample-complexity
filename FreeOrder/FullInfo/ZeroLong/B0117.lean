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
def q117xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x040000010624dd2f,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q117xSmall : Oracle.Done pMiddleZero .long ⟨⟨18141941858304,19791209299968⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨0,549755813888⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨18141941858304,19791209299968⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨366868844261,549755813888⟩⟩,⟨16745,75049⟩,⟨1099510314418,1099511309621⟩,⟨13187954780147,19786811253457⟩,⟨16812,6793743⟩,⟨1099423347331,1099511308416⟩,⟨4398046511,4953987078157⟩,⟨16745,56357109⟩,⟨366868844261,549755813888⟩,⟨366868844261,549755813888⟩,⟨488547774,549755813888⟩,⟨2201941307,20747330025969⟩,⟨366868844228,549755813855⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q117xDone : Solved pMiddleZero .long 80 1 q117xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q117xInput.get 0) (y:=⟨⟨18141941858304,19791209299968⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨0,549755813888⟩⟩) (by decide +kernel)]
  exact q117xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

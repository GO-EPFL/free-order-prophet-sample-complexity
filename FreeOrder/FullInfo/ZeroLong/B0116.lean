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
def q116xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x04000000e5604189,true⟩,⟨0x040000010624dd2f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q116xSmall : Oracle.Done pMiddleZero .long ⟨⟨18141941858304,19791209299968⟩,⟨3848290697,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨18141941858304,19791209299968⟩,⟨3848290697,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨481444573085,549755813888⟩⟩,⟨16745,75049⟩,⟨1099510314418,1099511309621⟩,⟨11541023801106,19787361009271⟩,⟨16803,30382806⟩,⟨1099162331846,1099511308578⟩,⟨3848290697,6600918057198⟩,⟨16745,112639168⟩,⟨481444573085,549755813888⟩,⟨481444573085,549755813888⟩,⟨320775929,549755813888⟩,⟨1926375464,72862408399541⟩,⟨481444573056,549755813859⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q116xDone : Solved pMiddleZero .long 79 1 q116xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q116xInput.get 0) (y:=⟨⟨18141941858304,19791209299968⟩,⟨3848290697,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩) (by decide +kernel)]
  exact q116xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

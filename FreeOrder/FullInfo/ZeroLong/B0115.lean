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
def q115xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x04000000c49ba5e3,true⟩,⟨0x04000000e5604189,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q115xSmall : Oracle.Done pMiddleZero .long ⟨⟨18141941858304,19791209299968⟩,⟨3298534883,3848290697⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨18141941858304,19791209299968⟩,⟨3298534883,3848290697⟩,⟨1099511627776,1650229514338304⟩,⟨471567034966,549755813888⟩⟩,⟨16745,75049⟩,⟨1099510314418,1099511309621⟩,⟨12366138558444,19787910765085⟩,⟨16795,14345544⟩,⟨1099335938795,1099511308722⟩,⟨3298534883,5775803299860⟩,⟨16745,112639168⟩,⟨471567034966,549755813888⟩,⟨471567034966,549755813888⟩,⟨314194742,549755813888⟩,⟨1650901366,38700698850332⟩,⟨471567034941,549755813863⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q115xDone : Solved pMiddleZero .long 79 1 q115xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q115xInput.get 0) (y:=⟨⟨18141941858304,19791209299968⟩,⟨3298534883,3848290697⟩,⟨1099511627776,1650229514338304⟩,⟨0,549755813888⟩⟩) (by decide +kernel)]
  exact q115xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

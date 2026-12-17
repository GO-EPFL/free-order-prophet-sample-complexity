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
def q118xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040177f800000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q118xSmall : Oracle.Done pMiddleZero .long ⟨⟨18141941858304,19791209299968⟩,⟨2199023255,6597069767⟩,⟨1099511627776,413382012305408⟩,⟨549755813888,824633720832⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨18141941858304,19791209299968⟩,⟨2199023255,6597069767⟩,⟨1099511627776,413382012305408⟩,⟨549755813888,824633720832⟩⟩,⟨16745,75049⟩,⟨1099510314418,1099511309621⟩,⟨15661649784342,19789010276713⟩,⟨16778,716190⟩,⟨1099500710041,1099511309028⟩,⟨2199023255,2480292073962⟩,⟨16745,28216079⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨1462238055,824633720832⟩,⟨1100229267,3064476416490⟩,⟨549677172146,824633720816⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q118xDone : Solved pMiddleZero .long 79 1 q118xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q118xInput.get 0) (y:=⟨⟨18141941858304,19791209299968⟩,⟨2199023255,6597069767⟩,⟨1099511627776,413382012305408⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q118xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

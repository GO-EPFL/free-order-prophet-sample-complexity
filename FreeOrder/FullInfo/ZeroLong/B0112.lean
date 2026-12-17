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
def q112xInput : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040177f800000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q112xSmall : Oracle.Done pMiddleZero .long ⟨⟨16492674416640,18141941858304⟩,⟨2199023255,6597069767⟩,⟨1099511627776,413382012305408⟩,⟨549755813888,824633720832⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨16492674416640,18141941858304⟩,⟨2199023255,6597069767⟩,⟨1099511627776,413382012305408⟩,⟨549755813888,824633720832⟩⟩,⟨75048,336344⟩,⟨1099506246272,1099510314436⟩,⟨14012382342678,18139742835049⟩,⟨75198,3209739⟩,⟨1099467512521,1099510311962⟩,⟨2199023255,2480292073962⟩,⟨75048,126454834⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨1462238055,824633720832⟩,⟨1100229267,3064476416490⟩,⟨549403368450,824633720757⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q112xDone : Solved pMiddleZero .long 79 1 q112xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q112xInput.get 0) (y:=⟨⟨16492674416640,18141941858304⟩,⟨2199023255,6597069767⟩,⟨1099511627776,413382012305408⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q112xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

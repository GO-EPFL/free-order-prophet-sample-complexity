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
def q119xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x040177f800000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q119xSmall : Oracle.Done pMiddleZero .long ⟨⟨18141941858304,19791209299968⟩,⟨2199023255,6597069767⟩,⟨413382012305408,825664512983040⟩,⟨549755813888,824633720832⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨18141941858304,19791209299968⟩,⟨2199023255,6597069767⟩,⟨413382012305408,825664512983040⟩,⟨549755813888,824633720832⟩⟩,⟨16745,75049⟩,⟨1099510314418,1099511309621⟩,⟨13187954780147,18964445275565⟩,⟨35518,6793743⟩,⟨1099423347331,1099510979642⟩,⟨826764024403,4953987078157⟩,⟨6295596,56357109⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨732092636,2193357084⟩,⟨539811724065,20747330025969⟩,⟨548692378531,824630629972⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q119xDone : Solved pMiddleZero .long 79 1 q119xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q119xInput.get 0) (y:=⟨⟨18141941858304,19791209299968⟩,⟨2199023255,6597069767⟩,⟨413382012305408,825664512983040⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q119xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

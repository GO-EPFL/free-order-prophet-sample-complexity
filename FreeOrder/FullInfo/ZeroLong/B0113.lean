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
def q113xInput : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x040000010624dd2f,true⟩⟩,⟨⟨0x040177f800000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q113xSmall : Oracle.Done pMiddleZero .long ⟨⟨16492674416640,18141941858304⟩,⟨2199023255,4398046511⟩,⟨413382012305408,825664512983040⟩,⟨549755813888,824633720832⟩⟩ 78 :=
  Oracle.stop ⟨⟨⟨16492674416640,18141941858304⟩,⟨2199023255,4398046511⟩,⟨413382012305408,825664512983040⟩,⟨549755813888,824633720832⟩⟩,⟨75048,336344⟩,⟨1099506246272,1099510314436⟩,⟨13190016364785,17315177833901⟩,⟨159184,6781016⟩,⟨1099423499996,1099508961753⟩,⟨826764024403,3302658051855⟩,⟨28215702,252573323⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨732092636,2193357084⟩,⟨539811724065,5914301696279⟩,⟨548397215402,824619868167⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q113xDone : Solved pMiddleZero .long 78 1 q113xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q113xInput.get 0) (y:=⟨⟨16492674416640,18141941858304⟩,⟨2199023255,4398046511⟩,⟨413382012305408,825664512983040⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q113xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

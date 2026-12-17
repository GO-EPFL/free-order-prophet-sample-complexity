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
def q109xInput : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x04000000c49ba5e3,true⟩,⟨0x040000010624dd2f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q109xSmall : Oracle.Done pMiddleZero .long ⟨⟨16492674416640,18141941858304⟩,⟨3298534883,4398046511⟩,⟨1099511627776,825664512983040⟩,⟨0,549755813888⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨16492674416640,18141941858304⟩,⟨3298534883,4398046511⟩,⟨1099511627776,825664512983040⟩,⟨412624012719,549755813888⟩⟩,⟨75048,336344⟩,⟨1099506246272,1099510314436⟩,⟨13190016364785,18138643323421⟩,⟨75272,6781016⟩,⟨1099423499996,1099510310742⟩,⟨3298534883,3302658051855⟩,⟨75048,252573323⟩,⟨412624012719,549755813888⟩,⟨412624012719,549755813888⟩,⟨549478502,549755813888⟩,⟨1650901366,5914301696279⟩,⟨412624012607,549755813776⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q109xDone : Solved pMiddleZero .long 79 1 q109xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q109xInput.get 0) (y:=⟨⟨16492674416640,18141941858304⟩,⟨3298534883,4398046511⟩,⟨1099511627776,825664512983040⟩,⟨0,549755813888⟩⟩) (by decide +kernel)]
  exact q109xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

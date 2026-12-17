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
def q111xInput : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x0400000147ae147b,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q111xSmall : Oracle.Done pMiddleZero .long ⟨⟨16492674416640,18141941858304⟩,⟨5497558139,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨0,549755813888⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨16492674416640,18141941858304⟩,⟨5497558139,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨458691170994,549755813888⟩⟩,⟨75048,336344⟩,⟨1099506246272,1099510314436⟩,⟨11538687338483,18136444300165⟩,⟨75424,30447438⟩,⟨1099161653505,1099510308234⟩,⟨5497558139,4953987078157⟩,⟨75048,252573323⟩,⟨458691170994,549755813888⟩,⟨458691170994,549755813888⟩,⟨610824697,549755813888⟩,⟨2753348937,20747330025969⟩,⟨458691170807,549755813701⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q111xDone : Solved pMiddleZero .long 79 1 q111xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q111xInput.get 0) (y:=⟨⟨16492674416640,18141941858304⟩,⟨5497558139,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨0,549755813888⟩⟩) (by decide +kernel)]
  exact q111xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

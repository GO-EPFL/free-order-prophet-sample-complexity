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
def q110xInput : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x040000010624dd2f,true⟩,⟨0x0400000147ae147b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q110xSmall : Oracle.Done pMiddleZero .long ⟨⟨16492674416640,18141941858304⟩,⟨4398046511,5497558139⟩,⟨1099511627776,825664512983040⟩,⟨0,549755813888⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨16492674416640,18141941858304⟩,⟨4398046511,5497558139⟩,⟨1099511627776,825664512983040⟩,⟨440239565552,549755813888⟩⟩,⟨75048,336344⟩,⟨1099506246272,1099510314436⟩,⟨12364351851634,18137543811793⟩,⟨75348,14368875⟩,⟨1099335676411,1099510309488⟩,⟨4398046511,4128322565006⟩,⟨75048,252573323⟩,⟨440239565552,549755813888⟩,⟨440239565552,549755813888⟩,⟨586253270,549755813888⟩,⟨2201941307,11117904607278⟩,⟨440239565402,549755813738⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q110xDone : Solved pMiddleZero .long 79 1 q110xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q110xInput.get 0) (y:=⟨⟨16492674416640,18141941858304⟩,⟨4398046511,5497558139⟩,⟨1099511627776,825664512983040⟩,⟨0,549755813888⟩⟩) (by decide +kernel)]
  exact q110xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

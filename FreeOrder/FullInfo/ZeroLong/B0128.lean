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
def q128xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x040000010624dd2f,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400004000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q128xSmall : Oracle.Done pMiddleZero .long ⟨⟨21440476741632,23089744183296⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨274877906944,549755813888⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨21440476741632,23089744183296⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨366871001640,549755813888⟩⟩,⟨833,3737⟩,⟨1099511551167,1099511609450⟩,⟨16486489663475,23085346136785⟩,⟨836,338241⟩,⟨1099506217822,1099511609388⟩,⟨4398046511,4953987078157⟩,⟨833,2806254⟩,⟨366871001640,549755813888⟩,⟨366871001640,549755813888⟩,⟨488550647,549755813888⟩,⟨2201941307,20747330025969⟩,⟨366871001639,549755813887⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q128xDone : Solved pMiddleZero .long 79 1 q128xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q128xInput.get 0) (y:=⟨⟨21440476741632,23089744183296⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨274877906944,549755813888⟩⟩) (by decide +kernel)]
  exact q128xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

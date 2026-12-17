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
def q135xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x040000010624dd2f,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q135xSmall : Oracle.Done pMiddleZero .long ⟨⟨23089744183296,24739011624960⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨23089744183296,24739011624960⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩,⟨186,834⟩,⟨1099511609428,1099511623405⟩,⟨18135757105139,24734613578449⟩,⟨185,75473⟩,⟨1099510307423,1099511623430⟩,⟨4398046511,4953987078157⟩,⟨186,626282⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨732092636,824633720832⟩,⟨2201941307,20747330025969⟩,⟨549743996205,824633720832⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q135xDone : Solved pMiddleZero .long 79 1 q135xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q135xInput.get 0) (y:=⟨⟨23089744183296,24739011624960⟩,⟨4398046511,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q135xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

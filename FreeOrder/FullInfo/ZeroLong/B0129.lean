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
def q129xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q129xSmall : Oracle.Done pMiddleZero .long ⟨⟨21440476741632,23089744183296⟩,⟨2199023255,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨21440476741632,23089744183296⟩,⟨2199023255,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩,⟨833,3737⟩,⟨1099511551167,1099511609450⟩,⟨16486489663475,23087545160041⟩,⟨834,338241⟩,⟨1099506217822,1099511609430⟩,⟨2199023255,4953987078157⟩,⟨833,2806254⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨732092636,824633720832⟩,⟨1100229267,20747330025969⟩,⟨549702861034,824633720832⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q129xDone : Solved pMiddleZero .long 80 1 q129xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q129xInput.get 0) (y:=⟨⟨21440476741632,23089744183296⟩,⟨2199023255,6597069767⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q129xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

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
def q124xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x040000010624dd2f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0402eef000000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q124xSmall : Oracle.Done pMiddleZero .long ⟨⟨19791209299968,21440476741632⟩,⟨2199023255,4398046511⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩ 79 :=
  Oracle.stop ⟨⟨⟨19791209299968,21440476741632⟩,⟨2199023255,4398046511⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩,⟨3736,16746⟩,⟨1099511309602,1099511551188⟩,⟨16488551248113,21438277718377⟩,⟨3743,337608⟩,⟨1099506227314,1099511551052⟩,⟨2199023255,3302658051855⟩,⟨3736,12575200⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨732092636,824633720832⟩,⟨1100229267,5914301696279⟩,⟨549688171559,824633720829⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q124xDone : Solved pMiddleZero .long 79 1 q124xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q124xInput.get 0) (y:=⟨⟨19791209299968,21440476741632⟩,⟨2199023255,4398046511⟩,⟨1099511627776,825664512983040⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q124xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q71xInput : Cubes := ⟨⟨⟨0x04000ea000000000,true⟩,⟨0x04000f0000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001c8ca492495,true⟩⟩,⟨⟨0x0400008000003035,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q71xSmall : Oracle.Done pMidTen .long ⟨⟨16080357556224,16492674416640⟩,⟨153931627888,219902325556⟩,⟨1099511627776,1961898878101⟩,⟨549755826229,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨16080357556224,16492674416640⟩,⟨153931627888,219902325556⟩,⟨1099511627776,1961898878101⟩,⟨549755826229,1037694128727⟩⟩,⟨336343,489377⟩,⟨1099503981260,1099506246288⟩,⟨15687977780602,16338742788752⟩,⟨386886,699245⟩,⟨1099500951610,1099505491765⟩,⟨153931627888,392379775622⟩,⟨336343,873214⟩,⟨549755826229,1037694128727⟩,⟨549755826229,1037694128727⟩,⟨308100957762,1026068775114⟩,⟨80686847034,221767874486⟩,⟨549755650104,1037694104045⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q71xDone : Solved pMidTen .long 76 1 q71xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q71xInput.get 0) (y:=⟨⟨16080357556224,16492674416640⟩,⟨153931627888,219902325556⟩,⟨1099511627776,1961898878101⟩,⟨549755826229,1099511627776⟩⟩) (by decide +kernel)]
  exact q71xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

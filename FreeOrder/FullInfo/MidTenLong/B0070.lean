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
def q70xInput : Cubes := ⟨⟨⟨0x04000e4000000000,true⟩,⟨0x04000ea000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001c8ca492495,true⟩⟩,⟨⟨0x0400008000003035,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q70xSmall : Oracle.Done pMidTen .long ⟨⟨15668040695808,16080357556224⟩,⟨153931627888,219902325556⟩,⟨1099511627776,1961898878101⟩,⟨549755826229,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨15668040695808,16080357556224⟩,⟨153931627888,219902325556⟩,⟨1099511627776,1961898878101⟩,⟨549755826229,1037693975694⟩⟩,⟨489376,712039⟩,⟨1099500769181,1099503981276⟩,⟨15275660920186,15926425928336⟩,⟨562916,1017395⟩,⟨1099496475577,1099502911022⟩,⟨153931627888,392379775622⟩,⟨489376,1270518⟩,⟨549755826229,1037693975694⟩,⟨549755826229,1037693975694⟩,⟨308100957762,1026068622081⟩,⟨80686847034,221767874486⟩,⟨549755569969,1037693939782⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q70xDone : Solved pMidTen .long 76 1 q70xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q70xInput.get 0) (y:=⟨⟨15668040695808,16080357556224⟩,⟨153931627888,219902325556⟩,⟨1099511627776,1961898878101⟩,⟨549755826229,1099511627776⟩⟩) (by decide +kernel)]
  exact q70xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

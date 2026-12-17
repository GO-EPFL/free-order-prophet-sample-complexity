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
def q69xInput : Cubes := ⟨⟨⟨0x04000e4000000000,true⟩,⟨0x04000f0000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000d8ca492495e,true⟩⟩,⟨⟨0x0400005cf737f207,true⟩,⟨0x0400008000003035,true⟩⟩⟩
theorem q69xSmall : Oracle.Done pMidTen .long ⟨⟨15668040695808,16492674416640⟩,⟨153931627888,219902325556⟩,⟨1099511627776,14897707632990⟩,⟨399284630023,549755826229⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨15668040695808,16492674416640⟩,⟨153931627888,219902325556⟩,⟨1099511627776,14897707632990⟩,⟨399328593453,549755826229⟩⟩,⟨336343,712039⟩,⟨1099500769181,1099506246288⟩,⟨12688499169199,16338742788752⟩,⟨386886,10700112⟩,⟨1099377447057,1099505491765⟩,⟨153931627888,2979541526609⟩,⟨336343,9647692⟩,⟨399328593453,549755826229⟩,⟨399328593453,549755826229⟩,⟨29472080042,549755826229⟩,⟨80686847034,4592009424134⟩,⟨399328568771,549755801547⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q69xDone : Solved pMidTen .long 81 1 q69xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q69xInput.get 0) (y:=⟨⟨15668040695808,16492674416640⟩,⟨153931627888,219902325556⟩,⟨1099511627776,14897707632990⟩,⟨399284630023,549755826229⟩⟩) (by decide +kernel)]
  exact q69xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

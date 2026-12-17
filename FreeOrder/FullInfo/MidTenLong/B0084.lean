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
def q84xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x040012c000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040020cb92492525,true⟩⟩,⟨⟨0x0400005c607cab20,true⟩,⟨0x0400008000000122,true⟩⟩⟩
theorem q84xSmall : Oracle.Done pMidTen .long ⟨⟨19791209299968,20615843020800⟩,⟨153931627888,219902325556⟩,⟨1099511627776,36058704717093⟩,⟨396755774240,549755814178⟩⟩ 82 :=
  Oracle.stop ⟨⟨⟨19791209299968,20615843020800⟩,⟨153931627888,219902325556⟩,⟨1099511627776,36058704717093⟩,⟨399328164181,549755814178⟩⟩,⟨7910,16746⟩,⟨1099511309602,1099511471554⟩,⟨12579468356523,20461911392912⟩,⟨9097,11815557⟩,⟨1099364630906,1099511449384⟩,⟨153931627888,7211740943445⟩,⟨7910,549189⟩,⟨399328164181,549755814178⟩,⟨399328164181,549755814178⟩,⟨12176420735,549755814178⟩,⟨80686847034,117013726125204⟩,⟨399328163601,549755813598⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q84xDone : Solved pMidTen .long 82 1 q84xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q84xInput.get 0) (y:=⟨⟨19791209299968,20615843020800⟩,⟨153931627888,219902325556⟩,⟨1099511627776,36058704717093⟩,⟨396755774240,549755814178⟩⟩) (by decide +kernel)]
  exact q84xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

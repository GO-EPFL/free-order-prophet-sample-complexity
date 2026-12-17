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
def q91xInput : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400277ddb6db78d,true⟩⟩,⟨⟨0x0400005cc6c5a74b,true⟩,⟨0x0400008000000006,true⟩⟩⟩
theorem q91xSmall : Oracle.Done pMidTen .long ⟨⟨23914377904128,24739011624960⟩,⟨153931627888,219902325556⟩,⟨1099511627776,43421505795981⟩,⟨398471833419,549755813894⟩⟩ 82 :=
  Oracle.stop ⟨⟨⟨23914377904128,24739011624960⟩,⟨153931627888,219902325556⟩,⟨1099511627776,43421505795981⟩,⟨399332070054,549755813894⟩⟩,⟨186,394⟩,⟨1099511618812,1099511623405⟩,⟨15230076744900,24585079997072⟩,⟨213,1060461⟩,⟨1099495878154,1099511622801⟩,⟨153931627888,8684301159228⟩,⟨186,15560⟩,⟨399332070054,549755813894⟩,⟨399332070054,549755813894⟩,⟨10111815477,549755813894⟩,⟨80686847034,373617009320137⟩,⟨399332070041,549755813881⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q91xDone : Solved pMidTen .long 82 1 q91xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q91xInput.get 0) (y:=⟨⟨23914377904128,24739011624960⟩,⟨153931627888,219902325556⟩,⟨1099511627776,43421505795981⟩,⟨398471833419,549755813894⟩⟩) (by decide +kernel)]
  exact q91xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

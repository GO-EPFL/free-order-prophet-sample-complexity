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
def q82xInput : Cubes := ⟨⟨⟨0x0400114000000000,true⟩,⟨0x040011a000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001f3a5b6db72,true⟩⟩,⟨⟨0x0400008000000266,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q82xSmall : Oracle.Done pMidTen .long ⟨⟨18966575579136,19378892439552⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2145968905074⟩,⟨549755814502,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨18966575579136,19378892439552⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2145968905074⟩,⟨549755814502,1085282733280⟩⟩,⟨24364,35451⟩,⟨1099510980795,1099511173997⟩,⟨18537381798119,19224960811664⟩,⟨28025,52379⟩,⟨1099510692305,1099511109734⟩,⟨153931627888,429193781017⟩,⟨24364,69192⟩,⟨549755814502,1085282733280⟩,⟨549755814502,1085282733280⟩,⟨281673657550,1026069087093⟩,⟨80686847034,245471772164⟩,⟨549755799054,1085282731493⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q82xDone : Solved pMidTen .long 76 1 q82xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q82xInput.get 0) (y:=⟨⟨18966575579136,19378892439552⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2145968905074⟩,⟨549755814502,1099511627776⟩⟩) (by decide +kernel)]
  exact q82xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

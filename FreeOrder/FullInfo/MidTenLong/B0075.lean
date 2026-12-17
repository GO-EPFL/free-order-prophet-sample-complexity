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
def q75xInput : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04001cc700000080,true⟩⟩,⟨⟨0x0400005bcc1aebac,true⟩,⟨0x0400008000000ac1,true⟩⟩⟩
theorem q75xSmall : Oracle.Done pMidTen .long ⟨⟨17317308137472,18141941858304⟩,⟨153931627888,219902325556⟩,⟨1099511627776,31641024069760⟩,⟨394266340268,549755816641⟩⟩ 82 :=
  Oracle.stop ⟨⟨⟨17317308137472,18141941858304⟩,⟨153931627888,219902325556⟩,⟨1099511627776,31641024069760⟩,⟨399314226304,549755816641⟩⟩,⟨75048,158878⟩,⟨1099508966569,1099510314436⟩,⟨10989103323496,17988010230416⟩,⟨86325,50191494⟩,⟨1098959795826,1099510129174⟩,⟨153931627888,6328204813976⟩,⟨75048,4572087⟩,⟨399314226304,549755816641⟩,⟨399314226304,549755816641⟩,⟨13875993203,549755816641⟩,⟨80686847034,59060866411992⟩,⟨399314220797,549755811134⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q75xDone : Solved pMidTen .long 82 1 q75xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q75xInput.get 0) (y:=⟨⟨17317308137472,18141941858304⟩,⟨153931627888,219902325556⟩,⟨1099511627776,31641024069760⟩,⟨394266340268,549755816641⟩⟩) (by decide +kernel)]
  exact q75xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

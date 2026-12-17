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
def q79xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x040010e000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001e8eedb6dbb,true⟩⟩,⟨⟨0x0400008000000514,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q79xSmall : Oracle.Done pMidTen .long ⟨⟨18141941858304,18554258718720⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2099951398331⟩,⟨549755815188,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨18141941858304,18554258718720⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2099951398331⟩,⟨549755815188,1073583409890⟩⟩,⟨51579,75049⟩,⟨1099510314418,1099510705802⟩,⟨17721951578636,18400327090832⟩,⟨59330,109960⟩,⟨1099509745478,1099510575559⟩,⟨153931627888,419990279668⟩,⟨51579,143336⟩,⟨549755815188,1073583409890⟩,⟨549755815188,1073583409890⟩,⟨287846143352,1026069059878⟩,⟨80686847034,239494580607⟩,⟨549755783966,1073583406105⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q79xDone : Solved pMidTen .long 76 1 q79xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q79xInput.get 0) (y:=⟨⟨18141941858304,18554258718720⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2099951398331⟩,⟨549755815188,1099511627776⟩⟩) (by decide +kernel)]
  exact q79xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

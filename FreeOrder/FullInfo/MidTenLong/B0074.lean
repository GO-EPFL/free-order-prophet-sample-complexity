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
def q74xInput : Cubes := ⟨⟨⟨0x04000f6000000000,true⟩,⟨0x04000fc000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001d38124924c,true⟩⟩,⟨⟨0x04000080000016c5,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q74xSmall : Oracle.Done pMidTen .long ⟨⟨16904991277056,17317308137472⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2007916384844⟩,⟨549755819717,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨16904991277056,17317308137472⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2007916384844⟩,⟨549755819717,1049793639036⟩⟩,⟨158877,231166⟩,⟨1099507842432,1099508966587⟩,⟨16503408000085,17163376509584⟩,⟨182752,333076⟩,⟨1099506295308,1099508592266⟩,⟨153931627888,401583276971⟩,⟨158877,422153⟩,⟨549755819717,1049793639036⟩,⟨549755819717,1049793639036⟩,⟨301039884318,1026068952580⟩,⟨80686847034,227642848574⟩,⟨549755732314,1049793627377⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q74xDone : Solved pMidTen .long 76 1 q74xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q74xInput.get 0) (y:=⟨⟨16904991277056,17317308137472⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2007916384844⟩,⟨549755819717,1099511627776⟩⟩) (by decide +kernel)]
  exact q74xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

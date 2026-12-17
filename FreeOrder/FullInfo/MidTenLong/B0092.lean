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
def q92xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040028d4b6db6e6e,true⟩⟩,⟨⟨0x0400005cd0c5dd8f,true⟩,⟨0x0400008000000003,true⟩⟩⟩
theorem q92xSmall : Oracle.Done pMidTen .long ⟨⟨24739011624960,25563645345792⟩,⟨153931627888,219902325556⟩,⟨1099511627776,44894066011758⟩,⟨398639619471,549755813891⟩⟩ 82 :=
  Oracle.stop ⟨⟨⟨24739011624960,25563645345792⟩,⟨153931627888,219902325556⟩,⟨1099511627776,44894066011758⟩,⟨399332217386,549755813891⟩⟩,⟨87,187⟩,⟨1099511623381,1099511625667⟩,⟨15760198422575,25409713717904⟩,⟨100,654791⟩,⟨1099501587330,1099511625365⟩,⟨153931627888,8978813202385⟩,⟨87,7636⟩,⟨399332217386,549755813891⟩,⟨399332217386,549755813891⟩,⟨9780143688,549755813891⟩,⟨80686847034,472690141326911⟩,⟨399332217380,549755813885⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q92xDone : Solved pMidTen .long 82 1 q92xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q92xInput.get 0) (y:=⟨⟨24739011624960,25563645345792⟩,⟨153931627888,219902325556⟩,⟨1099511627776,44894066011758⟩,⟨398639619471,549755813891⟩⟩) (by decide +kernel)]
  exact q92xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

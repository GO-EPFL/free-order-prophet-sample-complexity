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
def q86xInput : Cubes := ⟨⟨⟨0x0400126000000000,true⟩,⟨0x040012c000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fe5c924929,true⟩⟩,⟨⟨0x0400008000000122,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q86xSmall : Oracle.Done pMidTen .long ⟨⟨20203526160384,20615843020800⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2191986411817⟩,⟨549755814178,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨20203526160384,20615843020800⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2191986411817⟩,⟨549755814178,1096857266006⟩⟩,⟨7910,11510⟩,⟨1099511404769,1099511471554⟩,⟨19765128878019,20461911392912⟩,⟨9097,17149⟩,⟨1099511302351,1099511449384⟩,⟨153931627888,438397282365⟩,⟨7910,22947⟩,⟨549755814178,1096857266006⟩,⟨549755814178,1096857266006⟩,⟨275760336317,1026069103547⟩,⟨80686847034,251483472568⟩,⟨549755808929,1096857265426⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q86xDone : Solved pMidTen .long 76 1 q86xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q86xInput.get 0) (y:=⟨⟨20203526160384,20615843020800⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2191986411817⟩,⟨549755814178,1099511627776⟩⟩) (by decide +kernel)]
  exact q86xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

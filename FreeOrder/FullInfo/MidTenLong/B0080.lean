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
def q80xInput : Cubes := ⟨⟨⟨0x040010e000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001e8eedb6dbb,true⟩⟩,⟨⟨0x0400008000000514,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q80xSmall : Oracle.Done pMidTen .long ⟨⟨18554258718720,18966575579136⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2099951398331⟩,⟨549755815188,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨18554258718720,18966575579136⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2099951398331⟩,⟨549755815188,1073583426019⟩⟩,⟨35450,51580⟩,⟨1099510705783,1099510980814⟩,⟨18134268439052,18812643951248⟩,⟨40777,75575⟩,⟨1099510305740,1099510889305⟩,⟨153931627888,419990279668⟩,⟨35450,98513⟩,⟨549755815188,1073583426019⟩,⟨549755815188,1073583426019⟩,⟨287846143352,1026069076007⟩,⟨80686847034,239494580607⟩,⟨549755793729,1073583423418⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q80xDone : Solved pMidTen .long 76 1 q80xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q80xInput.get 0) (y:=⟨⟨18554258718720,18966575579136⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2099951398331⟩,⟨549755815188,1099511627776⟩⟩) (by decide +kernel)]
  exact q80xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

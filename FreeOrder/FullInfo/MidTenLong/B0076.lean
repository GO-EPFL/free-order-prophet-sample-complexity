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
def q76xInput : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400102000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001de38000004,true⟩⟩,⟨⟨0x0400008000000ac1,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q76xSmall : Oracle.Done pMidTen .long ⟨⟨17317308137472,17729624997888⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2053933891588⟩,⟨549755816641,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨17317308137472,17729624997888⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2053933891588⟩,⟨549755816641,1061755151419⟩⟩,⟨109194,158878⟩,⟨1099508966569,1099509757829⟩,⟨16906521359152,17575693370000⟩,⟨125602,230845⟩,⟨1099507847367,1099509494427⟩,⟨153931627888,410786778320⟩,⟨109194,296791⟩,⟨549755816641,1061755151419⟩,⟨549755816641,1061755151419⟩,⟨294295213351,1026069002263⟩,⟨80686847034,233551678909⟩,⟨549755753598,1061755143406⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q76xDone : Solved pMidTen .long 76 1 q76xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q76xInput.get 0) (y:=⟨⟨17317308137472,17729624997888⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2053933891588⟩,⟨549755816641,1099511627776⟩⟩) (by decide +kernel)]
  exact q76xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

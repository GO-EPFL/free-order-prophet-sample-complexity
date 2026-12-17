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
def q77xInput : Cubes := ⟨⟨⟨0x0400102000000000,true⟩,⟨0x0400108000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001de38000004,true⟩⟩,⟨⟨0x0400008000000ac1,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q77xSmall : Oracle.Done pMidTen .long ⟨⟨17729624997888,18141941858304⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2053933891588⟩,⟨549755816641,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨17729624997888,18141941858304⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2053933891588⟩,⟨549755816641,1061755185565⟩⟩,⟨75048,109195⟩,⟨1099509757811,1099510314436⟩,⟨17318838219568,17988010230416⟩,⟨86325,158657⟩,⟨1099508970050,1099510129174⟩,⟨153931627888,410786778320⟩,⟨75048,203981⟩,⟨549755816641,1061755185565⟩,⟨549755816641,1061755185565⟩,⟨294295213351,1026069036409⟩,⟨80686847034,233551678909⟩,⟨549755773312,1061755180058⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q77xDone : Solved pMidTen .long 76 1 q77xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q77xInput.get 0) (y:=⟨⟨17729624997888,18141941858304⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2053933891588⟩,⟨549755816641,1099511627776⟩⟩) (by decide +kernel)]
  exact q77xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

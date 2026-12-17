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
def q68xInput : Cubes := ⟨⟨⟨0x04000d8000000000,true⟩,⟨0x04000e4000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000ce136db6ded,true⟩⟩,⟨⟨0x0400005cf57375f1,true⟩,⟨0x040000800000660e,true⟩⟩⟩
theorem q68xSmall : Oracle.Done pMidTen .long ⟨⟨14843406974976,15668040695808⟩,⟨153931627888,219902325556⟩,⟨1099511627776,14161427525101⟩,⟨399254975985,549755840014⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨14843406974976,15668040695808⟩,⟨153931627888,219902325556⟩,⟨1099511627776,14161427525101⟩,⟨399325310811,549755840014⟩⟩,⟨712038,1507386⟩,⟨1099489770679,1099500769197⟩,⟨12011121469945,15514109067920⟩,⟨819039,19812748⟩,⟨1099275379551,1099499252097⟩,⟨153931627888,2832285505031⟩,⟨712038,19414745⟩,⟨399325310811,549755840014⟩,⟨399325310811,549755840014⟩,⟨31004135827,549755840014⟩,⟨80686847034,4083909921597⟩,⟨399325258559,549755787762⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q68xDone : Solved pMidTen .long 81 1 q68xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q68xInput.get 0) (y:=⟨⟨14843406974976,15668040695808⟩,⟨153931627888,219902325556⟩,⟨1099511627776,14161427525101⟩,⟨399254975985,549755840014⟩⟩) (by decide +kernel)]
  exact q68xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

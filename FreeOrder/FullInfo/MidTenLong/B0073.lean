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
def q73xInput : Cubes := ⟨⟨⟨0x04000f0000000000,true⟩,⟨0x04000f6000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001d38124924c,true⟩⟩,⟨⟨0x04000080000016c5,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q73xSmall : Oracle.Done pMidTen .long ⟨⟨16492674416640,16904991277056⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2007916384844⟩,⟨549755819717,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨16492674416640,16904991277056⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2007916384844⟩,⟨549755819717,1049793566748⟩⟩,⟨231165,336344⟩,⟨1099506246272,1099507842450⟩,⟨16091091139669,16751059649168⟩,⟨265902,484624⟩,⟨1099504050795,1099507310858⟩,⟨153931627888,401583276971⟩,⟨231165,614228⟩,⟨549755819717,1049793566748⟩,⟨549755819717,1049793566748⟩,⟨301039884318,1026068880292⟩,⟨80686847034,227642848574⟩,⟨549755692547,1049793549785⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q73xDone : Solved pMidTen .long 76 1 q73xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q73xInput.get 0) (y:=⟨⟨16492674416640,16904991277056⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2007916384844⟩,⟨549755819717,1099511627776⟩⟩) (by decide +kernel)]
  exact q73xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

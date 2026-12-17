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
def q87xInput : Cubes := ⟨⟨⟨0x040012c000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040022226db6dc06,true⟩⟩,⟨⟨0x0400005c7f02fcf9,true⟩,⟨0x0400008000000089,true⟩⟩⟩
theorem q87xSmall : Oracle.Done pMidTen .long ⟨⟨20615843020800,21440476741632⟩,⟨153931627888,219902325556⟩,⟨1099511627776,37531264932870⟩,⟨397267893497,549755814025⟩⟩ 82 :=
  Oracle.stop ⟨⟨⟨20615843020800,21440476741632⟩,⟨153931627888,219902325556⟩,⟨1099511627776,37531264932870⟩,⟨399329805654,549755814025⟩⟩,⟨3736,7911⟩,⟨1099511471533,1099511551188⟩,⟨13109590034198,21286545113744⟩,⟨4297,7295621⟩,⟨1099417345716,1099511540290⟩,⟨153931627888,7506252986602⟩,⟨3736,270038⟩,⟨399329805654,549755814025⟩,⟨399329805654,549755814025⟩,⟨11698720131,549755814025⟩,⟨80686847034,147285210764638⟩,⟨399329805380,549755813751⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q87xDone : Solved pMidTen .long 82 1 q87xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q87xInput.get 0) (y:=⟨⟨20615843020800,21440476741632⟩,⟨153931627888,219902325556⟩,⟨1099511627776,37531264932870⟩,⟨397267893497,549755814025⟩⟩) (by decide +kernel)]
  exact q87xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

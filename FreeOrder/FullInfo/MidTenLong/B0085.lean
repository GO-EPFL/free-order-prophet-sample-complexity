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
def q85xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400126000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fe5c924929,true⟩⟩,⟨⟨0x0400008000000122,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q85xSmall : Oracle.Done pMidTen .long ⟨⟨19791209299968,20203526160384⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2191986411817⟩,⟨549755814178,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨19791209299968,20203526160384⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2191986411817⟩,⟨549755814178,1096857262407⟩⟩,⟨11509,16746⟩,⟨1099511309602,1099511404790⟩,⟨19352812017603,20049594532496⟩,⟨13238,24950⟩,⟨1099511163674,1099511373144⟩,⟨153931627888,438397282365⟩,⟨11509,33385⟩,⟨549755814178,1096857262407⟩,⟨549755814178,1096857262407⟩,⟨275760336317,1026069099948⟩,⟨80686847034,251483472568⟩,⟨549755806542,1096857261563⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q85xDone : Solved pMidTen .long 76 1 q85xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q85xInput.get 0) (y:=⟨⟨19791209299968,20203526160384⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2191986411817⟩,⟨549755814178,1099511627776⟩⟩) (by decide +kernel)]
  exact q85xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

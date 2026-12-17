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
def q83xInput : Cubes := ⟨⟨⟨0x040011a000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001f3a5b6db72,true⟩⟩,⟨⟨0x0400008000000266,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q83xSmall : Oracle.Done pMidTen .long ⟨⟨19378892439552,19791209299968⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2145968905074⟩,⟨549755814502,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨19378892439552,19791209299968⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2145968905074⟩,⟨549755814502,1085282740899⟩⟩,⟨16745,24365⟩,⟨1099511173977,1099511309621⟩,⟨18949698658535,19637277672080⟩,⟨19261,35999⟩,⟨1099510971346,1099511264514⟩,⟨153931627888,429193781017⟩,⟨16745,47555⟩,⟨549755814502,1085282740899⟩,⟨549755814502,1085282740899⟩,⟨281673657550,1026069094712⟩,⟨80686847034,245471772164⟩,⟨549755803885,1085282739671⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q83xDone : Solved pMidTen .long 76 1 q83xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q83xInput.get 0) (y:=⟨⟨19378892439552,19791209299968⟩,⟨153931627888,219902325556⟩,⟨1099511627776,2145968905074⟩,⟨549755814502,1099511627776⟩⟩) (by decide +kernel)]
  exact q83xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

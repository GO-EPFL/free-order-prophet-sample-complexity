import FreeOrder.FullInfo.MixedChecks
import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page07
import FreeOrder.FullInfo.MiddleTwo
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenTwoLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q199xInput : Cubes := ⟨⟨⟨0x040003c000000000,true⟩,⟨0x040003f000000000,true⟩⟩,⟨⟨0x04000003126e978d,true⟩,⟨0x040000051eb851ec,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040003edf0000000,true⟩⟩,⟨⟨0x040000f000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q199xSmall : Oracle.Done pMiddleTwo .long ⟨⟨4123168604160,4329327034368⟩,⟨13194139533,21990232556⟩,⟨1099511627776,4320468664320⟩,⟨1030792151040,1099511627776⟩⟩ 1 :=
  Oracle.stop ⟨⟨⟨4123168604160,4329327034368⟩,⟨13194139533,21990232556⟩,⟨1099511627776,4320468664320⟩,⟨1030792151040,1099511627776⟩⟩,⟨21437063518,25858036399⟩,⟨976685954880,993666126656⟩,⟨4036759230871,4316132894835⟩,⟨21695857477,27972176078⟩,⟨968842093036,992648681774⟩,⟨13194139533,86409373289⟩,⟨21437063518,101607689415⟩,⟨1030792151040,1099511627776⟩,⟨1030792151040,1099511627776⟩,⟨262325234585,1071524050386⟩,⟨6623520396,44359088412⟩,⟨1026692854257,1099382489690⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q199xDone : Solved pMiddleTwo .long 1 1 q199xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q199xInput.get 0) (y:=⟨⟨4123168604160,4329327034368⟩,⟨13194139533,21990232556⟩,⟨1099511627776,4320468664320⟩,⟨1030792151040,1099511627776⟩⟩) (by decide +kernel)]
  exact q199xSmall
end FreeOrder.FullInfo.Packed.GenTwoLong

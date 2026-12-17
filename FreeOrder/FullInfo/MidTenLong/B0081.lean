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
def q81xInput : Cubes := ⟨⟨⟨0x0400114000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04001f74b6db6e43,true⟩⟩,⟨⟨0x0400005c3a131af9,true⟩,⟨0x0400008000000266,true⟩⟩⟩
theorem q81xSmall : Oracle.Done pMidTen .long ⟨⟨18966575579136,19791209299968⟩,⟨153931627888,219902325556⟩,⟨1099511627776,34586144501315⟩,⟨396111321849,549755814502⟩⟩ 82 :=
  Oracle.stop ⟨⟨⟨18966575579136,19791209299968⟩,⟨153931627888,219902325556⟩,⟨1099511627776,34586144501315⟩,⟨399325505711,549755814502⟩⟩,⟨16745,35451⟩,⟨1099510980795,1099511309621⟩,⟨12049346678847,19637277672080⟩,⟨19261,19135780⟩,⟨1099282786485,1099511264514⟩,⟨153931627888,6917228900289⟩,⟨16745,1115144⟩,⟨399325505711,549755814502⟩,⟨399325505711,549755814502⟩,⟨12694766737,549755814502⟩,⟨80686847034,93065225318296⟩,⟨399325504483,549755813274⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q81xDone : Solved pMidTen .long 82 1 q81xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q81xInput.get 0) (y:=⟨⟨18966575579136,19791209299968⟩,⟨153931627888,219902325556⟩,⟨1099511627776,34586144501315⟩,⟨396111321849,549755814502⟩⟩) (by decide +kernel)]
  exact q81xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

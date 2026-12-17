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
def q88xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04002379492492e8,true⟩⟩,⟨⟨0x0400005c9755f490,true⟩,⟨0x0400008000000040,true⟩⟩⟩
theorem q88xSmall : Oracle.Done pMidTen .long ⟨⟨21440476741632,22265110462464⟩,⟨153931627888,219902325556⟩,⟨1099511627776,39003825148648⟩,⟨397675984016,549755813952⟩⟩ 82 :=
  Oracle.stop ⟨⟨⟨21440476741632,22265110462464⟩,⟨153931627888,219902325556⟩,⟨1099511627776,39003825148648⟩,⟨399330819199,549755813952⟩⟩,⟨1764,3737⟩,⟨1099511551167,1099511590291⟩,⟨13639711711874,22111178834576⟩,⟨2029,4504746⟩,⟨1099451240549,1099511584944⟩,⟨153931627888,7800765029758⟩,⟨1764,132566⟩,⟨399330819199,549755813952⟩,⟨399330819199,549755813952⟩,⟨11257072283,549755813952⟩,⟨80686847034,185587806123926⟩,⟨399330819070,549755813823⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q88xDone : Solved pMidTen .long 82 1 q88xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q88xInput.get 0) (y:=⟨⟨21440476741632,22265110462464⟩,⟨153931627888,219902325556⟩,⟨1099511627776,39003825148648⟩,⟨397675984016,549755813952⟩⟩) (by decide +kernel)]
  exact q88xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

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
def q78xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x0400114000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04001e1ddb6db762,true⟩⟩,⟨⟨0x0400005c09939344,true⟩,⟨0x0400008000000514,true⟩⟩⟩
theorem q78xSmall : Oracle.Done pMidTen .long ⟨⟨18141941858304,18966575579136⟩,⟨153931627888,219902325556⟩,⟨1099511627776,33113584285538⟩,⟨395297657668,549755815188⟩⟩ 82 :=
  Oracle.stop ⟨⟨⟨18141941858304,18966575579136⟩,⟨153931627888,219902325556⟩,⟨1099511627776,33113584285538⟩,⟨399321200061,549755815188⟩⟩,⟨35450,75049⟩,⟨1099510314418,1099510980814⟩,⟨11519225001172,18812643951248⟩,⟨40777,30991182⟩,⟨1099155952079,1099510889305⟩,⟨153931627888,6622716857132⟩,⟨35450,2260223⟩,⟨399321200061,549755815188⟩,⟨399321200061,549755815188⟩,⟨13259159711,549755815188⟩,⟨80686847034,74098735661126⟩,⟨399321197460,549755812587⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q78xDone : Solved pMidTen .long 82 1 q78xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q78xInput.get 0) (y:=⟨⟨18141941858304,18966575579136⟩,⟨153931627888,219902325556⟩,⟨1099511627776,33113584285538⟩,⟨395297657668,549755815188⟩⟩) (by decide +kernel)]
  exact q78xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

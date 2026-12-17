import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q272xInput : Cubes := ⟨⟨⟨0x0400126000000000,true⟩,⟨0x040012c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040013dc40000019,true⟩,⟨0x040026b880000032,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000203e69d8786,true⟩⟩⟩
def q272xLeft : Cubes := ⟨⟨⟨0x0400126000000000,true⟩,⟨0x040012c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040013dc40000019,true⟩,⟨0x04001d3206aaaad0,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202a1cc8f22,true⟩⟩⟩
def q272xRight : Cubes := ⟨⟨⟨0x0400126000000000,true⟩,⟨0x040012c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04001d3206aaaad0,true⟩,⟨0x04002687cd555587,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202a1cc8f22,true⟩⟩⟩
theorem q272xDone (hl : Solved p13 .post 81 1 q272xLeft) (hr : Solved p13 .post 81 1 q272xRight) :
    Solved p13 .post 82 1 q272xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q272xLeft.get 0) (y:=⟨⟨20203526160384,20615843020800⟩,⟨527765581332,659706976665⟩,⟨21836687474713,32100697418448⟩,⟨1099511627776,2210327727906⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q272xRight.get 0) (y:=⟨⟨20203526160384,20615843020800⟩,⟨527765581332,659706976665⟩,⟨32100697418448,42364707362183⟩,⟨1099511627776,2210327727906⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q272xInput.get 0) (y:=⟨⟨20203526160384,20615843020800⟩,⟨527765581332,659706976665⟩,⟨21836687474713,42573863321650⟩,⟨1099511627776,2215777240966⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨20203526160384,20615843020800⟩,⟨527765581332,659706976665⟩,⟨21836687474713,42364707362183⟩,⟨1099511627776,2210327727906⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

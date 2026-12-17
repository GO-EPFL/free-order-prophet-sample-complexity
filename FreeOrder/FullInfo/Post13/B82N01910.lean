import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q248xInput : Cubes := ⟨⟨⟨0x04000f6000000000,true⟩,⟨0x04000fc000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040010bc40000015,true⟩,⟨0x040020788000002a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202866b9d0b,true⟩⟩⟩
def q248xLeft : Cubes := ⟨⟨⟨0x04000f6000000000,true⟩,⟨0x04000fc000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040010bc40000015,true⟩,⟨0x0400188206aaaaca,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002010406191d,true⟩⟩⟩
def q248xRight : Cubes := ⟨⟨⟨0x04000f6000000000,true⟩,⟨0x04000fc000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400188206aaaaca,true⟩,⟨0x04002047cd55557f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002010406191d,true⟩⟩⟩
theorem q248xDone (hl : Solved p13 .post 81 1 q248xLeft) (hr : Solved p13 .post 81 1 q248xRight) :
    Solved p13 .post 82 1 q248xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q248xLeft.get 0) (y:=⟨⟨16904991277056,17317308137472⟩,⟨527765581332,659706976665⟩,⟨18400713637909,26946736663242⟩,⟨1099511627776,2203385731357⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q248xRight.get 0) (y:=⟨⟨16904991277056,17317308137472⟩,⟨527765581332,659706976665⟩,⟨26946736663242,35492759688575⟩,⟨1099511627776,2203385731357⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q248xInput.get 0) (y:=⟨⟨16904991277056,17317308137472⟩,⟨527765581332,659706976665⟩,⟨18400713637909,35701915648042⟩,⟨1099511627776,2209868389643⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨16904991277056,17317308137472⟩,⟨527765581332,659706976665⟩,⟨18400713637909,35492759688575⟩,⟨1099511627776,2203385731357⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

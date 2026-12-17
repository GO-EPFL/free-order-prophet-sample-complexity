import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q318xInput : Cubes := ⟨⟨⟨0x0400162000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040017c44000001e,true⟩,⟨0x04002e888000003c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400020506bbed1c,true⟩⟩⟩
def q318xLeft : Cubes := ⟨⟨⟨0x0400162000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040017c44000001e,true⟩,⟨0x0400230e06aaaad7,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000203f7eafc03,true⟩⟩⟩
def q318xRight : Cubes := ⟨⟨⟨0x0400162000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400230e06aaaad7,true⟩,⟨0x04002e57cd555591,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000203f7eafc03,true⟩⟩⟩
theorem q318xDone (hl : Solved p13 .post 81 1 q318xLeft) (hr : Solved p13 .post 81 1 q318xRight) :
    Solved p13 .post 82 1 q318xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q318xLeft.get 0) (y:=⟨⟨24326694764544,24739011624960⟩,⟨527765581332,659706976665⟩,⟨26131654770718,38543148362455⟩,⟨1099511627776,2216067529731⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q318xRight.get 0) (y:=⟨⟨24326694764544,24739011624960⟩,⟨527765581332,659706976665⟩,⟨38543148362455,50954641954193⟩,⟨1099511627776,2216067529731⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q318xInput.get 0) (y:=⟨⟨24326694764544,24739011624960⟩,⟨527765581332,659706976665⟩,⟨26131654770718,51163797913660⟩,⟨1099511627776,2220611071260⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨24326694764544,24739011624960⟩,⟨527765581332,659706976665⟩,⟨26131654770718,50954641954193⟩,⟨1099511627776,2216067529731⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q325xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x040016e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400188c4000001f,true⟩,⟨0x04002f508000003d,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000200fcad8989,true⟩⟩⟩
def q325xLeft : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x040016e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400188c4000001f,true⟩,⟨0x040023d606aaaad8,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fff46b2e89,true⟩⟩⟩
def q325xRight : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x040016e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040023d606aaaad8,true⟩,⟨0x04002f1fcd555592,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fff46b2e89,true⟩⟩⟩
theorem q325xDone (hl : Solved p13 .post 81 1 q325xLeft) (hr : Solved p13 .post 81 1 q325xRight) :
    Solved p13 .post 82 1 q325xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q325xLeft.get 0) (y:=⟨⟨24739011624960,25151328485376⟩,⟨527765581332,659706976665⟩,⟨26990648229919,39402141821656⟩,⟨1099511627776,2198828953225⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q325xRight.get 0) (y:=⟨⟨24739011624960,25151328485376⟩,⟨527765581332,659706976665⟩,⟨39402141821656,51813635413394⟩,⟨1099511627776,2198828953225⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q325xInput.get 0) (y:=⟨⟨24739011624960,25151328485376⟩,⟨527765581332,659706976665⟩,⟨26990648229919,52022791372861⟩,⟨1099511627776,2203262486921⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨24739011624960,25151328485376⟩,⟨527765581332,659706976665⟩,⟨26990648229919,51813635413394⟩,⟨1099511627776,2198828953225⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

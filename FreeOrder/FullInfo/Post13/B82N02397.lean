import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q288xInput : Cubes := ⟨⟨⟨0x040013e000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400156c4000001b,true⟩,⟨0x040029d880000036,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400020467ff7c72,true⟩⟩⟩
def q288xLeft : Cubes := ⟨⟨⟨0x040013e000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400156c4000001b,true⟩,⟨0x04001f8a06aaaad3,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002033b2c059a,true⟩⟩⟩
def q288xRight : Cubes := ⟨⟨⟨0x040013e000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04001f8a06aaaad3,true⟩,⟨0x040029a7cd55558b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002033b2c059a,true⟩⟩⟩
theorem q288xDone (hl : Solved p13 .post 81 1 q288xLeft) (hr : Solved p13 .post 81 1 q288xRight) :
    Solved p13 .post 82 1 q288xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q288xLeft.get 0) (y:=⟨⟨21852793602048,22265110462464⟩,⟨527765581332,659706976665⟩,⟨23554674393115,34677677796051⟩,⟨1099511627776,2212900898202⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q288xRight.get 0) (y:=⟨⟨21852793602048,22265110462464⟩,⟨527765581332,659706976665⟩,⟨34677677796051,45800681198987⟩,⟨1099511627776,2212900898202⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q288xInput.get 0) (y:=⟨⟨21852793602048,22265110462464⟩,⟨527765581332,659706976665⟩,⟨23554674393115,46009837158454⟩,⟨1099511627776,2217947921522⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨21852793602048,22265110462464⟩,⟨527765581332,659706976665⟩,⟨23554674393115,45800681198987⟩,⟨1099511627776,2212900898202⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

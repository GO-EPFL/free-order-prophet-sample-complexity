import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q283xInput : Cubes := ⟨⟨⟨0x040013e000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000b362000000d,true⟩,⟨0x0400156c4000001b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fc6f1c28bc,true⟩⟩⟩
def q283xLeft : Cubes := ⟨⟨⟨0x040013e000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04000b362000000d,true⟩,⟨0x0400156c4000001b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fc6f1c28bc,true⟩⟩⟩
def q283xRight : Cubes := ⟨⟨⟨0x040013e000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000b362000000d,true⟩,⟨0x0400156c4000001b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fc6f1c28bc,true⟩⟩⟩
theorem q283xDone (hl : Solved p13 .post 81 1 q283xLeft) (hr : Solved p13 .post 81 1 q283xRight) :
    Solved p13 .post 82 1 q283xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q283xLeft.get 0) (y:=⟨⟨21852793602048,22265110462464⟩,⟨527765581332,659706976665⟩,⟨12327093010445,23554674393115⟩,⟨1099511627776,2183707502780⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q283xRight.get 0) (y:=⟨⟨21852793602048,22265110462464⟩,⟨659706976665,791648371999⟩,⟨12327093010445,23554674393115⟩,⟨1099511627776,2183707502780⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q283xInput.get 0) (y:=⟨⟨21852793602048,22265110462464⟩,⟨527765581332,791648371999⟩,⟨12327093010445,23554674393115⟩,⟨1099511627776,2183707502780⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨21852793602048,22265110462464⟩,⟨527765581332,791648371999⟩,⟨12327093010445,23554674393115⟩,⟨1099511627776,2183707502780⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

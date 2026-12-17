import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q526xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400156c4000001b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000487f168a49b,true⟩⟩⟩
def q526xLeft : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000b362000000d,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400033df22f47e1,true⟩⟩⟩
def q526xRight : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x0400144000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000b362000000d,true⟩,⟨0x0400156c4000001b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400033df22f47e1,true⟩⟩⟩
theorem q526xDone (hl : Solved p13 .post 83 1 q526xLeft) (hr : Solved p13 .post 83 1 q526xRight) :
    Solved p13 .post 84 1 q526xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q526xLeft.get 0) (y:=⟨⟨21440476741632,22265110462464⟩,⟨527765581332,791648371999⟩,⟨1099511627776,12327093010445⟩,⟨1099511627776,3564591073249⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q526xRight.get 0) (y:=⟨⟨21440476741632,22265110462464⟩,⟨527765581332,791648371999⟩,⟨12327093010445,23554674393115⟩,⟨1099511627776,3564591073249⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q526xInput.get 0) (y:=⟨⟨21440476741632,22265110462464⟩,⟨527765581332,791648371999⟩,⟨1099511627776,23554674393115⟩,⟨1099511627776,4981917263003⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨21440476741632,22265110462464⟩,⟨527765581332,791648371999⟩,⟨1099511627776,23554674393115⟩,⟨1099511627776,3564591073249⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q439xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x040013e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400156c4000001b,true⟩,⟨0x040029d880000036,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400020467ff7c72,true⟩⟩⟩
def q439xLeft : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x040013e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400156c4000001b,true⟩,⟨0x0400291080000035,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff901c3953,true⟩⟩⟩
def q439xRight : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x040013e000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400156c4000001b,true⟩,⟨0x0400291080000035,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff901c3953,true⟩⟩⟩
theorem q439xDone (hl : Solved p13 .post 82 1 q439xLeft) (hr : Solved p13 .post 82 1 q439xRight) :
    Solved p13 .post 83 1 q439xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q439xLeft.get 0) (y:=⟨⟨21440476741632,21852793602048⟩,⟨527765581332,659706976665⟩,⟨23554674393115,45150843699253⟩,⟨1099511627776,2197146057043⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q439xRight.get 0) (y:=⟨⟨21440476741632,21852793602048⟩,⟨659706976665,791648371999⟩,⟨23554674393115,45150843699253⟩,⟨1099511627776,2197146057043⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q439xInput.get 0) (y:=⟨⟨21440476741632,21852793602048⟩,⟨527765581332,791648371999⟩,⟨23554674393115,46009837158454⟩,⟨1099511627776,2217947921522⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨21440476741632,21852793602048⟩,⟨527765581332,791648371999⟩,⟨23554674393115,45150843699253⟩,⟨1099511627776,2197146057043⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

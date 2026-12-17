import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q285xInput : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x040013e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400156c4000001b,true⟩,⟨0x0400291080000035,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001ff901c3953,true⟩⟩⟩
def q285xLeft : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x040013e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400156c4000001b,true⟩,⟨0x04001f2606aaaad2,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fe606df442,true⟩⟩⟩
def q285xRight : Cubes := ⟨⟨⟨0x0400138000000000,true⟩,⟨0x040013e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04001f2606aaaad2,true⟩,⟨0x040028dfcd55558a,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fe606df442,true⟩⟩⟩
theorem q285xDone (hl : Solved p13 .post 81 1 q285xLeft) (hr : Solved p13 .post 81 1 q285xRight) :
    Solved p13 .post 82 1 q285xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q285xLeft.get 0) (y:=⟨⟨21440476741632,21852793602048⟩,⟨527765581332,659706976665⟩,⟨23554674393115,34248181066450⟩,⟨1099511627776,2192051139650⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q285xRight.get 0) (y:=⟨⟨21440476741632,21852793602048⟩,⟨527765581332,659706976665⟩,⟨34248181066450,44941687739786⟩,⟨1099511627776,2192051139650⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q285xInput.get 0) (y:=⟨⟨21440476741632,21852793602048⟩,⟨527765581332,659706976665⟩,⟨23554674393115,45150843699253⟩,⟨1099511627776,2197146057043⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨21440476741632,21852793602048⟩,⟨527765581332,659706976665⟩,⟨23554674393115,44941687739786⟩,⟨1099511627776,2192051139650⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

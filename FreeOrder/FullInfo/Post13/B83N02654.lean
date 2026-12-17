import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q457xInput : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400162000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040017c44000001e,true⟩,⟨0x04002e888000003c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400020506bbed1c,true⟩⟩⟩
def q457xLeft : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400162000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040017c44000001e,true⟩,⟨0x04002dc08000003b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000200aaf08fb6,true⟩⟩⟩
def q457xRight : Cubes := ⟨⟨⟨0x040015c000000000,true⟩,⟨0x0400162000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040017c44000001e,true⟩,⟨0x04002dc08000003b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000200aaf08fb6,true⟩⟩⟩
theorem q457xDone (hl : Solved p13 .post 82 1 q457xLeft) (hr : Solved p13 .post 82 1 q457xRight) :
    Solved p13 .post 83 1 q457xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q457xLeft.get 0) (y:=⟨⟨23914377904128,24326694764544⟩,⟨527765581332,659706976665⟩,⟨26131654770718,50304804454459⟩,⟨1099511627776,2201891147702⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q457xRight.get 0) (y:=⟨⟨23914377904128,24326694764544⟩,⟨659706976665,791648371999⟩,⟨26131654770718,50304804454459⟩,⟨1099511627776,2201891147702⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q457xInput.get 0) (y:=⟨⟨23914377904128,24326694764544⟩,⟨527765581332,791648371999⟩,⟨26131654770718,51163797913660⟩,⟨1099511627776,2220611071260⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23914377904128,24326694764544⟩,⟨527765581332,791648371999⟩,⟨26131654770718,50304804454459⟩,⟨1099511627776,2201891147702⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

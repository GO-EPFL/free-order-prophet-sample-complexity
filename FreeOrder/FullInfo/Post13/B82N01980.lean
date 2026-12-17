import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q251xInput : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400102000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400118440000016,true⟩,⟨0x040021408000002b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fcfc76220f,true⟩⟩⟩
def q251xLeft : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400102000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400118440000016,true⟩,⟨0x0400194a06aaaacb,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fb8737d735,true⟩⟩⟩
def q251xRight : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400102000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400194a06aaaacb,true⟩,⟨0x0400210fcd555580,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fb8737d735,true⟩⟩⟩
theorem q251xDone (hl : Solved p13 .post 81 1 q251xLeft) (hr : Solved p13 .post 81 1 q251xRight) :
    Solved p13 .post 82 1 q251xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q251xLeft.get 0) (y:=⟨⟨17317308137472,17729624997888⟩,⟨527765581332,659706976665⟩,⟨19259707097110,27805730122443⟩,⟨1099511627776,2179817002805⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q251xRight.get 0) (y:=⟨⟨17317308137472,17729624997888⟩,⟨527765581332,659706976665⟩,⟨27805730122443,36351753147776⟩,⟨1099511627776,2179817002805⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q251xInput.get 0) (y:=⟨⟨17317308137472,17729624997888⟩,⟨527765581332,659706976665⟩,⟨19259707097110,36560909107243⟩,⟨1099511627776,2186078986767⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨17317308137472,17729624997888⟩,⟨527765581332,659706976665⟩,⟨19259707097110,36351753147776⟩,⟨1099511627776,2179817002805⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

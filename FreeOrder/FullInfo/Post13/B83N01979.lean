import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q417xInput : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400102000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400118440000016,true⟩,⟨0x040022088000002c,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000202ee4ea7ac,true⟩⟩⟩
def q417xLeft : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400102000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400118440000016,true⟩,⟨0x040021408000002b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fcfc76220f,true⟩⟩⟩
def q417xRight : Cubes := ⟨⟨⟨0x04000fc000000000,true⟩,⟨0x0400102000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400118440000016,true⟩,⟨0x040021408000002b,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fcfc76220f,true⟩⟩⟩
theorem q417xDone (hl : Solved p13 .post 82 1 q417xLeft) (hr : Solved p13 .post 82 1 q417xRight) :
    Solved p13 .post 83 1 q417xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q417xLeft.get 0) (y:=⟨⟨17317308137472,17729624997888⟩,⟨527765581332,659706976665⟩,⟨19259707097110,36560909107243⟩,⟨1099511627776,2186078986767⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q417xRight.get 0) (y:=⟨⟨17317308137472,17729624997888⟩,⟨659706976665,791648371999⟩,⟨19259707097110,36560909107243⟩,⟨1099511627776,2186078986767⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q417xInput.get 0) (y:=⟨⟨17317308137472,17729624997888⟩,⟨527765581332,791648371999⟩,⟨19259707097110,37419902566444⟩,⟨1099511627776,2211611322284⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨17317308137472,17729624997888⟩,⟨527765581332,791648371999⟩,⟨19259707097110,36560909107243⟩,⟨1099511627776,2186078986767⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

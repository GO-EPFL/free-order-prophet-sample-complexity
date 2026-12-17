import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q313xInput : Cubes := ⟨⟨⟨0x0400162000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000c622000000f,true⟩,⟨0x040017c44000001e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fe909f85f5,true⟩⟩⟩
def q313xLeft : Cubes := ⟨⟨⟨0x0400162000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04000c622000000f,true⟩,⟨0x040017c44000001e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fe909f85f5,true⟩⟩⟩
def q313xRight : Cubes := ⟨⟨⟨0x0400162000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000c622000000f,true⟩,⟨0x040017c44000001e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fe909f85f5,true⟩⟩⟩
theorem q313xDone (hl : Solved p13 .post 81 1 q313xLeft) (hr : Solved p13 .post 81 1 q313xRight) :
    Solved p13 .post 82 1 q313xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q313xLeft.get 0) (y:=⟨⟨24326694764544,24739011624960⟩,⟨527765581332,659706976665⟩,⟨13615583199247,26131654770718⟩,⟨1099511627776,2192859694581⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q313xRight.get 0) (y:=⟨⟨24326694764544,24739011624960⟩,⟨659706976665,791648371999⟩,⟨13615583199247,26131654770718⟩,⟨1099511627776,2192859694581⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q313xInput.get 0) (y:=⟨⟨24326694764544,24739011624960⟩,⟨527765581332,791648371999⟩,⟨13615583199247,26131654770718⟩,⟨1099511627776,2192859694581⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨24326694764544,24739011624960⟩,⟨527765581332,791648371999⟩,⟨13615583199247,26131654770718⟩,⟨1099511627776,2192859694581⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

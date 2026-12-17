import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q303xInput : Cubes := ⟨⟨⟨0x0400156000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000bfe2000000e,true⟩,⟨0x040016fc4000001d,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fdf077fbfc,true⟩⟩⟩
def q303xLeft : Cubes := ⟨⟨⟨0x0400156000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04000bfe2000000e,true⟩,⟨0x040016fc4000001d,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fdf077fbfc,true⟩⟩⟩
def q303xRight : Cubes := ⟨⟨⟨0x0400156000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000bfe2000000e,true⟩,⟨0x040016fc4000001d,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fdf077fbfc,true⟩⟩⟩
theorem q303xDone (hl : Solved p13 .post 81 1 q303xLeft) (hr : Solved p13 .post 81 1 q303xRight) :
    Solved p13 .post 82 1 q303xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q303xLeft.get 0) (y:=⟨⟨23502061043712,23914377904128⟩,⟨527765581332,659706976665⟩,⟨13186086469646,25272661311517⟩,⟨1099511627776,2190172748796⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q303xRight.get 0) (y:=⟨⟨23502061043712,23914377904128⟩,⟨659706976665,791648371999⟩,⟨13186086469646,25272661311517⟩,⟨1099511627776,2190172748796⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q303xInput.get 0) (y:=⟨⟨23502061043712,23914377904128⟩,⟨527765581332,791648371999⟩,⟨13186086469646,25272661311517⟩,⟨1099511627776,2190172748796⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23502061043712,23914377904128⟩,⟨527765581332,791648371999⟩,⟨13186086469646,25272661311517⟩,⟨1099511627776,2190172748796⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

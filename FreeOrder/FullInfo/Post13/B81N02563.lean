import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q147xInput : Cubes := ⟨⟨⟨0x0400156000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000bfe2000000e,true⟩,⟨0x040016fc4000001d,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fdf077fbfc,true⟩⟩⟩
def q147xLeft : Cubes := ⟨⟨⟨0x0400156000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x04000bfe2000000e,true⟩,⟨0x0400117d30000015,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001c933966555,true⟩⟩⟩
def q147xRight : Cubes := ⟨⟨⟨0x0400156000000000,true⟩,⟨0x040015c000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400117d30000015,true⟩,⟨0x040016fc4000001d,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001c933966555,true⟩⟩⟩
theorem q147xDone (hl : Solved p13 .post 80 1 q147xLeft) (hr : Solved p13 .post 80 1 q147xRight) :
    Solved p13 .post 81 1 q147xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q147xLeft.get 0) (y:=⟨⟨23502061043712,23914377904128⟩,⟨659706976665,791648371999⟩,⟨13186086469646,19229373890581⟩,⟨1099511627776,1963665548629⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q147xRight.get 0) (y:=⟨⟨23502061043712,23914377904128⟩,⟨659706976665,791648371999⟩,⟨19229373890581,25272661311517⟩,⟨1099511627776,1963665548629⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q147xInput.get 0) (y:=⟨⟨23502061043712,23914377904128⟩,⟨659706976665,791648371999⟩,⟨13186086469646,25272661311517⟩,⟨1099511627776,2190172748796⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨23502061043712,23914377904128⟩,⟨659706976665,791648371999⟩,⟨13186086469646,25272661311517⟩,⟨1099511627776,1963665548629⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

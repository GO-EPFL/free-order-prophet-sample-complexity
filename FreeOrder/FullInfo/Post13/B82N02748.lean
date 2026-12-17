import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q328xInput : Cubes := ⟨⟨⟨0x040016e000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400188c4000001f,true⟩,⟨0x040030188000003e,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000205347261db,true⟩⟩⟩
def q328xLeft : Cubes := ⟨⟨⟨0x040016e000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400188c4000001f,true⟩,⟨0x0400243a06aaaad9,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002042e58d1d3,true⟩⟩⟩
def q328xRight : Cubes := ⟨⟨⟨0x040016e000000000,true⟩,⟨0x0400174000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400243a06aaaad9,true⟩,⟨0x04002fe7cd555593,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040002042e58d1d3,true⟩⟩⟩
theorem q328xDone (hl : Solved p13 .post 81 1 q328xLeft) (hr : Solved p13 .post 81 1 q328xRight) :
    Solved p13 .post 82 1 q328xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q328xLeft.get 0) (y:=⟨⟨25151328485376,25563645345792⟩,⟨527765581332,659706976665⟩,⟨26990648229919,39831638551257⟩,⟨1099511627776,2216980697555⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q328xRight.get 0) (y:=⟨⟨25151328485376,25563645345792⟩,⟨527765581332,659706976665⟩,⟨39831638551257,52672628872595⟩,⟨1099511627776,2216980697555⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q328xInput.get 0) (y:=⟨⟨25151328485376,25563645345792⟩,⟨527765581332,659706976665⟩,⟨26990648229919,52881784832062⟩,⟨1099511627776,2221378003419⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨25151328485376,25563645345792⟩,⟨527765581332,659706976665⟩,⟨26990648229919,52672628872595⟩,⟨1099511627776,2216980697555⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

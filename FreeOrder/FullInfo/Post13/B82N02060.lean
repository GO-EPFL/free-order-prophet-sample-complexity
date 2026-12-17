import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q257xInput : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x040010e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400124c40000017,true⟩,⟨0x040022d08000002d,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fd9a8a7dc6,true⟩⟩⟩
def q257xLeft : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x040010e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400124c40000017,true⟩,⟨0x04001a7606aaaacc,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fc35a3c86d,true⟩⟩⟩
def q257xRight : Cubes := ⟨⟨⟨0x0400108000000000,true⟩,⟨0x040010e000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04001a7606aaaacc,true⟩,⟨0x0400229fcd555582,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fc35a3c86d,true⟩⟩⟩
theorem q257xDone (hl : Solved p13 .post 81 1 q257xLeft) (hr : Solved p13 .post 81 1 q257xRight) :
    Solved p13 .post 82 1 q257xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q257xLeft.get 0) (y:=⟨⟨18141941858304,18554258718720⟩,⟨527765581332,659706976665⟩,⟨20118700556311,29094220311244⟩,⟨1099511627776,2182743312493⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q257xRight.get 0) (y:=⟨⟨18141941858304,18554258718720⟩,⟨527765581332,659706976665⟩,⟨29094220311244,38069740066178⟩,⟨1099511627776,2182743312493⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q257xInput.get 0) (y:=⟨⟨18141941858304,18554258718720⟩,⟨527765581332,659706976665⟩,⟨20118700556311,38278896025645⟩,⟨1099511627776,2188731121094⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨18141941858304,18554258718720⟩,⟨527765581332,659706976665⟩,⟨20118700556311,38069740066178⟩,⟨1099511627776,2182743312493⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q269xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400126000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040013dc40000019,true⟩,⟨0x040025f080000031,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001feab751571,true⟩⟩⟩
def q269xLeft : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400126000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x040013dc40000019,true⟩,⟨0x04001cce06aaaacf,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fd634e3322,true⟩⟩⟩
def q269xRight : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400126000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x04001cce06aaaacf,true⟩,⟨0x040025bfcd555586,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001fd634e3322,true⟩⟩⟩
theorem q269xDone (hl : Solved p13 .post 81 1 q269xLeft) (hr : Solved p13 .post 81 1 q269xRight) :
    Solved p13 .post 82 1 q269xInput := by
  have h1 := hl 0 (by decide)
  have h2 := hr 0 (by decide)
  rw [Oracle.equalBox_sound (x:=q269xLeft.get 0) (y:=⟨⟨19791209299968,20203526160384⟩,⟨527765581332,659706976665⟩,⟨21836687474713,31671200688847⟩,⟨1099511627776,2187804422946⟩⟩) (by decide +kernel)] at h1
  rw [Oracle.equalBox_sound (x:=q269xRight.get 0) (y:=⟨⟨19791209299968,20203526160384⟩,⟨527765581332,659706976665⟩,⟨31671200688847,41505713902982⟩,⟨1099511627776,2187804422946⟩⟩) (by decide +kernel)] at h2
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q269xInput.get 0) (y:=⟨⟨19791209299968,20203526160384⟩,⟨527765581332,659706976665⟩,⟨21836687474713,41714869862449⟩,⟨1099511627776,2193309898097⟩⟩) (by decide +kernel)]
  exact Oracle.descend ⟨⟨19791209299968,20203526160384⟩,⟨527765581332,659706976665⟩,⟨21836687474713,41505713902982⟩,⟨1099511627776,2187804422946⟩⟩ (by decide +kernel) h1 h2
end FreeOrder.FullInfo.Packed.GenPost13

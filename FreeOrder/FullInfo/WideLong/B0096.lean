import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WidePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenWideLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q96xInput : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x040012c000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000e44570f0f0a,true⟩⟩,⟨⟨0x0400006333085165,true⟩,⟨0x04000080000002f3,true⟩⟩⟩
theorem q96xSmall : Oracle.Done pWide .long ⟨⟨19791209299968,20615843020800⟩,⟨373833953444,527765581333⟩,⟨1099511627776,15686681169674⟩,⟨426057945445,549755814643⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨19791209299968,20615843020800⟩,⟨373833953444,527765581333⟩,⟨1099511627776,15686681169674⟩,⟨429710832870,549755814643⟩⟩,⟨7910,16746⟩,⟨1099511309602,1099511471554⟩,⟨12261602338517,20242009067356⟩,⟨11113,15776390⟩,⟨1099319915256,1099511412073⟩,⟨373833953444,7529606961451⟩,⟨7910,238915⟩,⟨429710832870,549755814643⟩,⟨429710832870,549755814643⟩,⟨30119312824,549755814643⟩,⟨210031243783,150003993207707⟩,⟨429710831360,549755813133⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q96xDone : Solved pWide .long 81 1 q96xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q96xInput.get 0) (y:=⟨⟨19791209299968,20615843020800⟩,⟨373833953444,527765581333⟩,⟨1099511627776,15686681169674⟩,⟨426057945445,549755814643⟩⟩) (by decide +kernel)]
  exact q96xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

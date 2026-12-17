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
def q86xInput : Cubes := ⟨⟨⟨0x04000e4000000000,true⟩,⟨0x04000f0000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000b82752d2d29,true⟩⟩,⟨⟨0x04000061653e1a50,true⟩,⟨0x0400008000007d7c,true⟩⟩⟩
theorem q86xSmall : Oracle.Done pWide .long ⟨⟨15668040695808,16492674416640⟩,⟨373833953444,527765581333⟩,⟨1099511627776,12654939548969⟩,⟨418310396496,549755846012⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨15668040695808,16492674416640⟩,⟨373833953444,527765581333⟩,⟨1099511627776,12654939548969⟩,⟨429647247094,549755846012⟩⟩,⟨336343,712039⟩,⟨1099500769181,1099506246288⟩,⟨9593669712296,16118840463196⟩,⟨472544,178570774⟩,⟨1097774957039,1099504227737⟩,⟨373833953444,6074370983512⟩,⟨336343,8195285⟩,⟨429647247094,549755846012⟩,⟨429647247094,549755846012⟩,⟨37329466663,549755846012⟩,⟨210031243783,48613496823843⟩,⟨429647182845,549755781763⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q86xDone : Solved pWide .long 81 1 q86xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q86xInput.get 0) (y:=⟨⟨15668040695808,16492674416640⟩,⟨373833953444,527765581333⟩,⟨1099511627776,12654939548969⟩,⟨418310396496,549755846012⟩⟩) (by decide +kernel)]
  exact q86xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

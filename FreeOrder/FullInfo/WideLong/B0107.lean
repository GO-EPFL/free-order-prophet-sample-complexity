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
def q107xInput : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x040014a000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040001eebde96969,true⟩⟩,⟨⟨0x040000800000004f,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q107xSmall : Oracle.Done pWide .long ⟨⟨22265110462464,22677427322880⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2124900034921⟩,⟨549755813967,1099511627776⟩⟩ 76 :=
  Oracle.stop ⟨⟨⟨22265110462464,22677427322880⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2124900034921⟩,⟨549755813967,1075667892161⟩⟩,⟨1213,1765⟩,⟨1099511590269,1099511601545⟩,⟨21245158445700,22303593369436⟩,⟨1703,4464⟩,⟨1099511537056,1099511591528⟩,⟨373833953444,1019952016764⟩,⟨1213,3412⟩,⟨549755813967,1075667892161⟩,⟨549755813967,1075667892161⟩,⟨284466516052,932162478048⟩,⟨210031243783,712228614184⟩,⟨549755811756,1075667891930⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q107xDone : Solved pWide .long 76 1 q107xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q107xInput.get 0) (y:=⟨⟨22265110462464,22677427322880⟩,⟨373833953444,527765581333⟩,⟨1099511627776,2124900034921⟩,⟨549755813967,1099511627776⟩⟩) (by decide +kernel)]
  exact q107xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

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
def q106xInput : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000febde969691,true⟩⟩,⟨⟨0x040000639d8fa935,true⟩,⟨0x040000800000004f,true⟩⟩⟩
theorem q106xSmall : Oracle.Done pWide .long ⟨⟨22265110462464,23089744183296⟩,⟨373833953444,527765581333⟩,⟨1099511627776,17505726142097⟩,⟨427845200181,549755813967⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨22265110462464,23089744183296⟩,⟨373833953444,527765581333⟩,⟨1099511627776,17505726142097⟩,⟨429715559680,549755813967⟩⟩,⟨833,1765⟩,⟨1099511590269,1099511609450⟩,⟨13862361914249,22715910229852⟩,⟨1170,3678968⟩,⟨1099461565318,1099511602434⟩,⟨373833953444,8402748548215⟩,⟨833,28102⟩,⟨429715559680,549755813967⟩,⟨429715559680,549755813967⟩,⟨26989868952,549755813967⟩,⟨210031243783,298650499891447⟩,⟨429715559521,549755813808⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q106xDone : Solved pWide .long 81 1 q106xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q106xInput.get 0) (y:=⟨⟨22265110462464,23089744183296⟩,⟨373833953444,527765581333⟩,⟨1099511627776,17505726142097⟩,⟨427845200181,549755813967⟩⟩) (by decide +kernel)]
  exact q106xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

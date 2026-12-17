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
def q82xInput : Cubes := ⟨⟨⟨0x04000cc000000000,true⟩,⟨0x04000d8000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040005b40d696967,true⟩⟩,⟨⟨0x040000640227fa27,true⟩,⟨0x0400008000023264,true⟩⟩⟩
theorem q82xSmall : Oracle.Done pWide .long ⟨⟨14018773254144,14843406974976⟩,⟨373833953444,527765581333⟩,⟨1099511627776,6270877264231⟩,⟨429532903975,549755957860⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨14018773254144,14843406974976⟩,⟨373833953444,527765581333⟩,⟨1099511627776,6270877264231⟩,⟨429698014767,549755957860⟩⟩,⟨1507385,3191136⟩,⟨1099467749656,1099489770694⟩,⟨11008752167310,14469573021532⟩,⟨2117796,49302513⟩,⟨1098968688694,1099481639785⟩,⟨373833953444,3010021086834⟩,⟨1507385,18200101⟩,⟨429698014767,549755957860⟩,⟨429698014767,549755957860⟩,⟨75341605928,549755957860⟩,⟨210031243783,4704028186485⟩,⟨429697726823,549755669916⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q82xDone : Solved pWide .long 80 1 q82xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q82xInput.get 0) (y:=⟨⟨14018773254144,14843406974976⟩,⟨373833953444,527765581333⟩,⟨1099511627776,6270877264231⟩,⟨429532903975,549755957860⟩⟩) (by decide +kernel)]
  exact q82xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

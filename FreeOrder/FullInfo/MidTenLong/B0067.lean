import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.MidTenPanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenMidTenLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q67xInput : Cubes := ⟨⟨⟨0x04000cc000000000,true⟩,⟨0x04000d8000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000c35c924927d,true⟩⟩,⟨⟨0x0400005cf295f1e6,true⟩,⟨0x040000800000d80d,true⟩⟩⟩
theorem q67xSmall : Oracle.Done pMidTen .long ⟨⟨14018773254144,14843406974976⟩,⟨153931627888,219902325556⟩,⟨1099511627776,13425147417213⟩,⟨399206904294,549755869197⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨14018773254144,14843406974976⟩,⟨153931627888,219902325556⟩,⟨1099511627776,13425147417213⟩,⟨399319238935,549755869197⟩⟩,⟨1507385,3191136⟩,⟨1099467749656,1099489770694⟩,⟨11333743770691,14689475347088⟩,⟨1733904,36686063⟩,⟨1099096782512,1099486728915⟩,⟨153931627888,2685029483453⟩,⟨1507385,38964092⟩,⟨399319238935,549755869197⟩,⟨399319238935,549755869197⟩,⟨32704009330,549755869197⟩,⟨80686847034,3626386828783⟩,⟨399319128317,549755758579⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q67xDone : Solved pMidTen .long 81 1 q67xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q67xInput.get 0) (y:=⟨⟨14018773254144,14843406974976⟩,⟨153931627888,219902325556⟩,⟨1099511627776,13425147417213⟩,⟨399206904294,549755869197⟩⟩) (by decide +kernel)]
  exact q67xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

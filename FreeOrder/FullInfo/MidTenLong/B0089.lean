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
def q89xInput : Cubes := ⟨⟨⟨0x0400144000000000,true⟩,⟨0x0400150000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040024d0249249c9,true⟩⟩,⟨⟨0x0400005caac382c7,true⟩,⟨0x040000800000001e,true⟩⟩⟩
theorem q89xSmall : Oracle.Done pMidTen .long ⟨⟨22265110462464,23089744183296⟩,⟨153931627888,219902325556⟩,⟨1099511627776,40476385364425⟩,⟨398001930951,549755813918⟩⟩ 82 :=
  Oracle.stop ⟨⟨⟨22265110462464,23089744183296⟩,⟨153931627888,219902325556⟩,⟨1099511627776,40476385364425⟩,⟨399331445024,549755813918⟩⟩,⟨833,1765⟩,⟨1099511590269,1099511609450⟩,⟨14169833389549,22935812555408⟩,⟨958,2781496⟩,⟨1099473000060,1099511606835⟩,⟨153931627888,8095277072915⟩,⟨833,64976⟩,⟨399331445024,549755813918⟩,⟨399331445024,549755813918⟩,⟨10847548840,549755813918⟩,⟨80686847034,234098629219837⟩,⟨399331444963,549755813857⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q89xDone : Solved pMidTen .long 82 1 q89xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q89xInput.get 0) (y:=⟨⟨22265110462464,23089744183296⟩,⟨153931627888,219902325556⟩,⟨1099511627776,40476385364425⟩,⟨398001930951,549755813918⟩⟩) (by decide +kernel)]
  exact q89xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

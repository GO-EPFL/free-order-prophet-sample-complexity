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
def q93xInput : Cubes := ⟨⟨⟨0x0400174000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x04000023d70a3d70,true⟩,⟨0x0400003333333334,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04002a2b92492550,true⟩⟩,⟨⟨0x0400005cd8cec3c6,true⟩,⟨0x0400008000000001,true⟩⟩⟩
theorem q93xSmall : Oracle.Done pMidTen .long ⟨⟨25563645345792,26388279066624⟩,⟨153931627888,219902325556⟩,⟨1099511627776,46366626227536⟩,⟨398774420422,549755813889⟩⟩ 82 :=
  Oracle.stop ⟨⟨⟨25563645345792,26388279066624⟩,⟨153931627888,219902325556⟩,⟨1099511627776,46366626227536⟩,⟨399332308356,549755813889⟩⟩,⟨41,88⟩,⟨1099511625642,1099511626751⟩,⟨16290320100251,26234347438736⟩,⟨46,404308⟩,⟨1099505233256,1099511626633⟩,⟨153931627888,9273325245541⟩,⟨41,3711⟩,⟨399332308356,549755813889⟩,⟨399332308356,549755813889⟩,⟨9469537727,549755813889⟩,⟨80686847034,598590612527467⟩,⟨399332308353,549755813886⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q93xDone : Solved pMidTen .long 82 1 q93xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q93xInput.get 0) (y:=⟨⟨25563645345792,26388279066624⟩,⟨153931627888,219902325556⟩,⟨1099511627776,46366626227536⟩,⟨398774420422,549755813889⟩⟩) (by decide +kernel)]
  exact q93xSmall
end FreeOrder.FullInfo.Packed.GenMidTenLong

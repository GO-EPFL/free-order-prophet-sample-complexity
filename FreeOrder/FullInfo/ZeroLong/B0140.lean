import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.GroupRead
import FreeOrder.FullInfo.MiddleZero
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.RawFork
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenZeroLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q140xInput : Cubes := ⟨⟨⟨0x0400168000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x0400000189374bc7,true⟩⟩,⟨⟨0x0402eef000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400008000000000,true⟩,⟨0x040000c000000000,true⟩⟩⟩
theorem q140xSmall : Oracle.Done pMiddleZero .long ⟨⟨24739011624960,26388279066624⟩,⟨2199023255,6597069767⟩,⟨825664512983040,1650229514338304⟩,⟨549755813888,824633720832⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨24739011624960,26388279066624⟩,⟨2199023255,6597069767⟩,⟨825664512983040,1650229514338304⟩,⟨549755813888,824633720832⟩⟩,⟨41,187⟩,⟨1099511623381,1099511626751⟩,⟨14837634538413,24736950041073⟩,⟨185,1515321⟩,⟨1099489663576,1099511623429⟩,⟨1651329025551,9901377086547⟩,⟨30788,280664⟩,⟨549755813888,824633720832⟩,⟨549755813888,824633720832⟩,⟨366290206,1098138955⟩,⟨1455564891734,993346346873461⟩,⟨549502249894,824633680074⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q140xDone : Solved pMiddleZero .long 80 1 q140xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q140xInput.get 0) (y:=⟨⟨24739011624960,26388279066624⟩,⟨2199023255,6597069767⟩,⟨825664512983040,1650229514338304⟩,⟨549755813888,824633720832⟩⟩) (by decide +kernel)]
  exact q140xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

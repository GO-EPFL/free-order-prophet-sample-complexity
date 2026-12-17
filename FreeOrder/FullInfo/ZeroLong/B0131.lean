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
def q131xInput : Cubes := ⟨⟨⟨0x0400150000000000,true⟩,⟨0x0400168000000000,true⟩⟩,⟨⟨0x0400000083126e97,true⟩,⟨0x040000010624dd2f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0405dce000000000,true⟩⟩,⟨⟨0x0400004000000000,true⟩,⟨0x0400008000000000,true⟩⟩⟩
theorem q131xSmall : Oracle.Done pMiddleZero .long ⟨⟨23089744183296,24739011624960⟩,⟨2199023255,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨274877906944,549755813888⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨23089744183296,24739011624960⟩,⟨2199023255,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨275015398838,549755813888⟩⟩,⟨186,834⟩,⟨1099511609428,1099511623405⟩,⟨16488826126098,24736812601705⟩,⟨185,337524⟩,⟨1099506228573,1099511623429⟩,⟨2199023255,6600918057198⟩,⟨186,1251730⟩,⟨275015398838,549755813888⟩,⟨275015398838,549755813888⟩,⟨183236711,549755813888⟩,⟨1100229267,72862408399541⟩,⟨275015398838,549755813888⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q131xDone : Solved pMiddleZero .long 80 1 q131xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q131xInput.get 0) (y:=⟨⟨23089744183296,24739011624960⟩,⟨2199023255,4398046511⟩,⟨1099511627776,1650229514338304⟩,⟨274877906944,549755813888⟩⟩) (by decide +kernel)]
  exact q131xSmall
end FreeOrder.FullInfo.Packed.GenZeroLong

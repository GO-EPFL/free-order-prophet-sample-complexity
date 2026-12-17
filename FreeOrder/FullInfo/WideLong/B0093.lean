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
def q93xInput : Cubes := ⟨⟨⟨0x0400114000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400003333333333,true⟩,⟨0x040000570a3d70a4,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000bc9b600000d,true⟩⟩,⟨⟨0x0400004f7c0e0c50,true⟩,⟨0x040000800000037f,true⟩⟩⟩
theorem q93xSmall : Oracle.Done pWide .long ⟨⟨18966575579136,19791209299968⟩,⟨219902325555,373833953444⟩,⟨1099511627776,12960969785357⟩,⟨341383711824,549755814783⟩⟩ 80 :=
  Oracle.stop ⟨⟨⟨18966575579136,19791209299968⟩,⟨219902325555,373833953444⟩,⟨1099511627776,12960969785357⟩,⟨341406840354,549755814783⟩⟩,⟨16745,35451⟩,⟨1099510980795,1099511309621⟩,⟨14559845852112,19571306974413⟩,⟨20453,1950869⟩,⟨1099483843299,1099511243260⟩,⟨219902325555,4406729727024⟩,⟨16745,417895⟩,⟨341406840354,549755814783⟩,⟨341406840354,549755814783⟩,⟨28962399958,549755814783⟩,⟨117662886796,13723162291013⟩,⟨341406838563,549755812992⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q93xDone : Solved pWide .long 80 1 q93xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q93xInput.get 0) (y:=⟨⟨18966575579136,19791209299968⟩,⟨219902325555,373833953444⟩,⟨1099511627776,12960969785357⟩,⟨341383711824,549755814783⟩⟩) (by decide +kernel)]
  exact q93xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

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
def q97xInput : Cubes := ⟨⟨⟨0x040012c000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x0400003333333333,true⟩,⟨0x040000570a3d70a4,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040018736c00001c,true⟩⟩,⟨⟨0x0400004679fe5021,true⟩,⟨0x04000080000000c7,true⟩⟩⟩
theorem q97xSmall : Oracle.Done pWide .long ⟨⟨20615843020800,21440476741632⟩,⟨219902325555,373833953444⟩,⟨1099511627776,26884012245020⟩,⟨302694420513,549755814087⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨20615843020800,21440476741632⟩,⟨219902325555,373833953444⟩,⟨1099511627776,26884012245020⟩,⟨341397428053,549755814087⟩⟩,⟨3736,7911⟩,⟨1099511471533,1099511551188⟩,⟨11475278857489,21220574416077⟩,⟨4563,32254950⟩,⟨1099142737417,1099511535148⟩,⟨219902325555,9140564163311⟩,⟨3736,193431⟩,⟨341397428053,549755814087⟩,⟨341397428053,549755814087⟩,⟨13962590048,549755814087⟩,⟨117662886796,538085935152975⟩,⟨341397427654,549755813688⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q97xDone : Solved pWide .long 81 1 q97xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q97xInput.get 0) (y:=⟨⟨20615843020800,21440476741632⟩,⟨219902325555,373833953444⟩,⟨1099511627776,26884012245020⟩,⟨302694420513,549755814087⟩⟩) (by decide +kernel)]
  exact q97xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

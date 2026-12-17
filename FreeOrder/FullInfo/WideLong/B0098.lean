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
def q98xInput : Cubes := ⟨⟨⟨0x040012c000000000,true⟩,⟨0x0400138000000000,true⟩⟩,⟨⟨0x040000570a3d70a4,true⟩,⟨0x0400007ae147ae15,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x04000ed1843c3c37,true⟩⟩,⟨⟨0x040000635ecfeed9,true⟩,⟨0x0400008000000164,true⟩⟩⟩
theorem q98xSmall : Oracle.Done pWide .long ⟨⟨20615843020800,21440476741632⟩,⟨373833953444,527765581333⟩,⟨1099511627776,16293029493815⟩,⟨426792447705,549755814244⟩⟩ 81 :=
  Oracle.stop ⟨⟨⟨20615843020800,21440476741632⟩,⟨373833953444,527765581333⟩,⟨1099511627776,16293029493815⟩,⟨429713202848,549755814244⟩⟩,⟨3736,7911⟩,⟨1099511471533,1099511551188⟩,⟨12795188863761,21066642788188⟩,⟨5248,9710623⟩,⟨1099388913113,1099511521977⟩,⟨373833953444,7820654157039⟩,⟨3736,117229⟩,⟨429713202848,549755814244⟩,⟨429713202848,549755814244⟩,⟨28998576558,549755814244⟩,⟨210031243783,188514913020044⟩,⟨429713202135,549755813531⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q98xDone : Solved pWide .long 81 1 q98xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q98xInput.get 0) (y:=⟨⟨20615843020800,21440476741632⟩,⟨373833953444,527765581333⟩,⟨1099511627776,16293029493815⟩,⟨426792447705,549755814244⟩⟩) (by decide +kernel)]
  exact q98xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

import FreeOrder.FullInfo.WordSyntax
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.PriceGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page04
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WidePanel
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.BatchLinks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenWideLong
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
def q79xInput : Cubes := ⟨⟨⟨0x040001f800000000,true⟩,⟨0x0400021000000000,true⟩⟩,⟨⟨0x0400003333333333,true⟩,⟨0x04000037ae147ae1,true⟩⟩,⟨⟨0x040003f5f2000003,true⟩,⟨0x040004351b800003,true⟩⟩,⟨⟨0x0400006291add6ef,true⟩,⟨0x0400007201a32e60,true⟩⟩⟩
theorem q79xSmall : Oracle.Done pWide .long ⟨⟨2164663517184,2267742732288⟩,⟨219902325555,239143779041⟩,⟨4354861957123,4626141151235⟩,⟨423350884079,489653743200⟩⟩ 1 :=
  Oracle.stop ⟨⟨⟨2164663517184,2267742732288⟩,⟨219902325555,239143779041⟩,⟨4354861957123,4626141151235⟩,⟨441169610870,489653743200⟩⟩,⟨139787215005,153526227240⟩,⟨643730640657,671413281824⟩,⟨1158477816791,1396770340865⟩,⟨308667964003,383366696996⟩,⟨312218493853,398725703032⟩,⟨870972391423,1006185700393⟩,⟨553658560163,645954057863⟩,⟨441169610870,489653743200⟩,⟨441169610870,489653743200⟩,⟨104854370222,123627336420⟩,⟨577391398886,699216181401⟩,⟨150424445033,198908577363⟩⟩ (by decide +kernel) (by decide +kernel)
theorem q79xDone : Solved pWide .long 1 1 q79xInput := by
  intro i hi
  have h : i = 0 := by omega
  rw [h,Oracle.equalBox_sound (x:=q79xInput.get 0) (y:=⟨⟨2164663517184,2267742732288⟩,⟨219902325555,239143779041⟩,⟨4354861957123,4626141151235⟩,⟨423350884079,489653743200⟩⟩) (by decide +kernel)]
  exact q79xSmall
end FreeOrder.FullInfo.Packed.GenWideLong

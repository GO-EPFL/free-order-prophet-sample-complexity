import FreeOrder.FullInfo.AuxGrid.Page00
import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q71xRead1 : Source := (Grid.page512.discount.slice 256 1)
private theorem q71xRead1Ok : q71xRead1.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q71xRead2 : Source := (Grid.page1024.discount.slice 128 1)
private theorem q71xRead2Ok : q71xRead2.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=128) (m:=1) (by decide +kernel))
private def q71xRead3 : Source := (Grid.page0.discount.slice 0 1)
private theorem q71xRead3Ok : q71xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q71xRead4 : Source := (Grid.page0.discount.slice 1 1)
private theorem q71xRead4Ok : q71xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q71xRead5 : Source := (Grid.page0.discount.slice 153 1)
private theorem q71xRead5Ok : q71xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=153) (m:=1) (by decide +kernel))
private def q71xRead6 : Source := (Grid.aux768.phi.slice 230 1)
private theorem q71xRead6Ok : q71xRead6.Valid 1 Sample.phi :=
  (Grid.certified768.phi.slice (i:=230) (m:=1) (by decide +kernel))
private def q71xRead7 : Source := (Grid.aux768.dphi.slice 230 1)
private theorem q71xRead7Ok : q71xRead7.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=230) (m:=1) (by decide +kernel))
private def q71xRead8 : Source := (Grid.aux768.dphi.slice 231 1)
private theorem q71xRead8Ok : q71xRead8.Valid 1 Sample.dphi :=
  (Grid.certified768.dphi.slice (i:=231) (m:=1) (by decide +kernel))
private def q71xRead9 : Source := (Grid.aux1024.phi.slice 128 1)
private theorem q71xRead9Ok : q71xRead9.Valid 1 Sample.phi :=
  (Grid.certified1024.phi.slice (i:=128) (m:=1) (by decide +kernel))
private def q71xRead10 : Source := (Grid.aux1024.dphi.slice 128 1)
private theorem q71xRead10Ok : q71xRead10.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=128) (m:=1) (by decide +kernel))
private def q71xRead11 : Source := (Grid.aux1024.dphi.slice 129 1)
private theorem q71xRead11Ok : q71xRead11.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=129) (m:=1) (by decide +kernel))
private def q71xRead12 : Source := (Grid.aux768.sinc.slice 230 1)
private theorem q71xRead12Ok : q71xRead12.Valid 1 Sample.sinc :=
  (Grid.certified768.sinc.slice (i:=230) (m:=1) (by decide +kernel))
private def q71xRead13 : Source := (Grid.aux1024.sinc.slice 129 1)
private theorem q71xRead13Ok : q71xRead13.Valid 1 Sample.sinc :=
  (Grid.certified1024.sinc.slice (i:=129) (m:=1) (by decide +kernel))
private def q71xRead14 : Source := (Grid.aux768.th.slice 230 1)
private theorem q71xRead14Ok : q71xRead14.Valid 1 Sample.th :=
  (Grid.certified768.th.slice (i:=230) (m:=1) (by decide +kernel))
private def q71xRead15 : Source := (Grid.aux1024.th.slice 129 1)
private theorem q71xRead15Ok : q71xRead15.Valid 1 Sample.th :=
  (Grid.certified1024.th.slice (i:=129) (m:=1) (by decide +kernel))
def q71xInput : Cubes := ⟨⟨⟨0x0400003000000000,true⟩,⟨0x0400004800000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x04000063d70a3d70,true⟩⟩,⟨⟨0x040000d000000000,true⟩,⟨0x040000e000000000,true⟩⟩,⟨⟨0x040000177740a72a,true⟩,⟨0x040000200ee10f35,true⟩⟩⟩
def q71xContract : ContractData := ⟨⟨q71xRead1,q71xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q71xRead3,q71xRead4⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q71xRead3,q71xRead4⟩⟩,⟨0x040002906906906d,0x040003555555555f⟩,⟨q71xRead3,q71xRead5⟩,⟨⟨q71xRead6,⟨q71xRead7,q71xRead8⟩⟩,⟨q71xRead9,⟨q71xRead10,q71xRead11⟩⟩⟩,⟨q71xRead12,q71xRead13⟩,⟨q71xRead14,q71xRead15⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400014834834834,0x040001b2aa6d6395⟩,⟨0x0400012492492492,0x0400013b13b13b14⟩,⟨0x0400000000000000,true⟩,⟨0x040000a8e943ea9f,true⟩⟩⟩
theorem q71xContractValid : q71xContract.Valid 1 := ⟨⟨q71xRead1Ok,q71xRead2Ok⟩,⟨q71xRead3Ok,q71xRead4Ok⟩,⟨q71xRead3Ok,q71xRead4Ok⟩,⟨q71xRead3Ok,q71xRead5Ok⟩,⟨⟨q71xRead6Ok,⟨q71xRead7Ok,q71xRead8Ok⟩⟩,⟨q71xRead9Ok,⟨q71xRead10Ok,q71xRead11Ok⟩⟩⟩,⟨q71xRead12Ok,q71xRead13Ok⟩,⟨q71xRead14Ok,q71xRead15Ok⟩⟩
theorem q71xCheck : q71xContract.empty 1 .small q71xInput = true := by decide +kernel
theorem q71xDone  : Solved p12 .small 77 1 q71xInput := q71xContractValid.empty q71xCheck
end FreeOrder.FullInfo.Packed.GenSmall12

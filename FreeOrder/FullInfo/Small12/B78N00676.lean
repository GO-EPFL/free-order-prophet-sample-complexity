import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenSmall12
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q100xRead1 : Source := (Grid.page512.discount.slice 256 1)
private theorem q100xRead1Ok : q100xRead1.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=256) (m:=1) (by decide +kernel))
private def q100xRead2 : Source := (Grid.page1024.discount.slice 128 1)
private theorem q100xRead2Ok : q100xRead2.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=128) (m:=1) (by decide +kernel))
private def q100xRead3 : Source := (Grid.page0.discount.slice 0 1)
private theorem q100xRead3Ok : q100xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q100xRead4 : Source := (Grid.page0.discount.slice 1 1)
private theorem q100xRead4Ok : q100xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q100xRead5 : Source := (Grid.page0.discount.slice 76 1)
private theorem q100xRead5Ok : q100xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=76) (m:=1) (by decide +kernel))
private def q100xRead6 : Source := (Grid.aux1024.phi.slice 51 1)
private theorem q100xRead6Ok : q100xRead6.Valid 1 Sample.phi :=
  (Grid.certified1024.phi.slice (i:=51) (m:=1) (by decide +kernel))
private def q100xRead7 : Source := (Grid.aux1024.dphi.slice 51 1)
private theorem q100xRead7Ok : q100xRead7.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=51) (m:=1) (by decide +kernel))
private def q100xRead8 : Source := (Grid.aux1024.dphi.slice 52 1)
private theorem q100xRead8Ok : q100xRead8.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=52) (m:=1) (by decide +kernel))
private def q100xRead9 : Source := (Grid.aux1024.phi.slice 128 1)
private theorem q100xRead9Ok : q100xRead9.Valid 1 Sample.phi :=
  (Grid.certified1024.phi.slice (i:=128) (m:=1) (by decide +kernel))
private def q100xRead10 : Source := (Grid.aux1024.dphi.slice 128 1)
private theorem q100xRead10Ok : q100xRead10.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=128) (m:=1) (by decide +kernel))
private def q100xRead11 : Source := (Grid.aux1024.dphi.slice 129 1)
private theorem q100xRead11Ok : q100xRead11.Valid 1 Sample.dphi :=
  (Grid.certified1024.dphi.slice (i:=129) (m:=1) (by decide +kernel))
private def q100xRead12 : Source := (Grid.aux1024.sinc.slice 51 1)
private theorem q100xRead12Ok : q100xRead12.Valid 1 Sample.sinc :=
  (Grid.certified1024.sinc.slice (i:=51) (m:=1) (by decide +kernel))
private def q100xRead13 : Source := (Grid.aux1024.sinc.slice 129 1)
private theorem q100xRead13Ok : q100xRead13.Valid 1 Sample.sinc :=
  (Grid.certified1024.sinc.slice (i:=129) (m:=1) (by decide +kernel))
private def q100xRead14 : Source := (Grid.aux1024.th.slice 51 1)
private theorem q100xRead14Ok : q100xRead14.Valid 1 Sample.th :=
  (Grid.certified1024.th.slice (i:=51) (m:=1) (by decide +kernel))
private def q100xRead15 : Source := (Grid.aux1024.th.slice 129 1)
private theorem q100xRead15Ok : q100xRead15.Valid 1 Sample.th :=
  (Grid.certified1024.th.slice (i:=129) (m:=1) (by decide +kernel))
def q100xInput : Cubes := ⟨⟨⟨0x0400003000000000,true⟩,⟨0x0400004800000000,true⟩⟩,⟨⟨0x0400004ccccccccc,true⟩,⟨0x04000063d70a3d70,true⟩⟩,⟨⟨0x040000e000000000,true⟩,⟨0x0400010000000000,true⟩⟩,⟨⟨0x0400001940e0b34a,true⟩,⟨0x0400001e57b85a59,true⟩⟩⟩
def q100xContract : ContractData := ⟨⟨q100xRead1,q100xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q100xRead3,q100xRead4⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q100xRead3,q100xRead4⟩⟩,⟨0x040002906906906d,0x040003555555555f⟩,⟨q100xRead3,q100xRead5⟩,⟨⟨q100xRead6,⟨q100xRead7,q100xRead8⟩⟩,⟨q100xRead9,⟨q100xRead10,q100xRead11⟩⟩⟩,⟨q100xRead12,q100xRead13⟩,⟨q100xRead14,q100xRead15⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x0400014834834834,0x040001aeaaa3416d⟩,⟨0x040001111111110d,0x0400012492492493⟩,⟨0x0400000000000000,true⟩,⟨0x040000aec55a8d0a,true⟩⟩⟩
theorem q100xContractValid : q100xContract.Valid 1 := ⟨⟨q100xRead1Ok,q100xRead2Ok⟩,⟨q100xRead3Ok,q100xRead4Ok⟩,⟨q100xRead3Ok,q100xRead4Ok⟩,⟨q100xRead3Ok,q100xRead5Ok⟩,⟨⟨q100xRead6Ok,⟨q100xRead7Ok,q100xRead8Ok⟩⟩,⟨q100xRead9Ok,⟨q100xRead10Ok,q100xRead11Ok⟩⟩⟩,⟨q100xRead12Ok,q100xRead13Ok⟩,⟨q100xRead14Ok,q100xRead15Ok⟩⟩
theorem q100xCheck : q100xContract.empty 1 .small q100xInput = true := by decide +kernel
theorem q100xDone  : Solved p12 .small 78 1 q100xInput := q100xContractValid.empty q100xCheck
end FreeOrder.FullInfo.Packed.GenSmall12

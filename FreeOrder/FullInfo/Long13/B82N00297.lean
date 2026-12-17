import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.AuxGrid.Page04
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.PriceGrid.Page02
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q263xRead1 : Source := (Grid.page3072.discount.slice 0 1)
private theorem q263xRead1Ok : q263xRead1.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q263xRead2 : Source := (Grid.page4608.discount.slice 0 1)
private theorem q263xRead2Ok : q263xRead2.Valid 1 Sample.v :=
  (Grid.verified4608.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q263xRead3 : Source := (Grid.page512.discount.slice 96 1)
private theorem q263xRead3Ok : q263xRead3.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=96) (m:=1) (by decide +kernel))
private def q263xRead4 : Source := (Grid.page512.discount.slice 97 1)
private theorem q263xRead4Ok : q263xRead4.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=97) (m:=1) (by decide +kernel))
private def q263xRead5 : Source := (Grid.page0.discount.slice 119 1)
private theorem q263xRead5Ok : q263xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=119) (m:=1) (by decide +kernel))
private def q263xRead6 : Source := (Grid.page0.discount.slice 120 1)
private theorem q263xRead6Ok : q263xRead6.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=120) (m:=1) (by decide +kernel))
private def q263xRead7 : Source := (Grid.page0.discount.slice 0 1)
private theorem q263xRead7Ok : q263xRead7.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q263xRead8 : Source := (Grid.page1024.discount.slice 356 1)
private theorem q263xRead8Ok : q263xRead8.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=356) (m:=1) (by decide +kernel))
private def q263xRead9 : Source := (Grid.aux3072.phi.slice 155 1)
private theorem q263xRead9Ok : q263xRead9.Valid 1 Sample.phi :=
  (Grid.certified3072.phi.slice (i:=155) (m:=1) (by decide +kernel))
private def q263xRead10 : Source := (Grid.aux3072.dphi.slice 155 1)
private theorem q263xRead10Ok : q263xRead10.Valid 1 Sample.dphi :=
  (Grid.certified3072.dphi.slice (i:=155) (m:=1) (by decide +kernel))
private def q263xRead11 : Source := (Grid.aux3072.dphi.slice 156 1)
private theorem q263xRead11Ok : q263xRead11.Valid 1 Sample.dphi :=
  (Grid.certified3072.dphi.slice (i:=156) (m:=1) (by decide +kernel))
private def q263xRead12 : Source := (Grid.aux4352.phi.slice 137 1)
private theorem q263xRead12Ok : q263xRead12.Valid 1 Sample.phi :=
  (Grid.certified4352.phi.slice (i:=137) (m:=1) (by decide +kernel))
private def q263xRead13 : Source := (Grid.aux4352.dphi.slice 137 1)
private theorem q263xRead13Ok : q263xRead13.Valid 1 Sample.dphi :=
  (Grid.certified4352.dphi.slice (i:=137) (m:=1) (by decide +kernel))
private def q263xRead14 : Source := (Grid.aux4352.dphi.slice 138 1)
private theorem q263xRead14Ok : q263xRead14.Valid 1 Sample.dphi :=
  (Grid.certified4352.dphi.slice (i:=138) (m:=1) (by decide +kernel))
private def q263xRead15 : Source := (Grid.aux3072.sinc.slice 155 1)
private theorem q263xRead15Ok : q263xRead15.Valid 1 Sample.sinc :=
  (Grid.certified3072.sinc.slice (i:=155) (m:=1) (by decide +kernel))
private def q263xRead16 : Source := (Grid.aux4352.sinc.slice 138 1)
private theorem q263xRead16Ok : q263xRead16.Valid 1 Sample.sinc :=
  (Grid.certified4352.sinc.slice (i:=138) (m:=1) (by decide +kernel))
private def q263xRead17 : Source := (Grid.aux3072.th.slice 155 1)
private theorem q263xRead17Ok : q263xRead17.Valid 1 Sample.th :=
  (Grid.certified3072.th.slice (i:=155) (m:=1) (by decide +kernel))
private def q263xRead18 : Source := (Grid.aux4352.th.slice 138 1)
private theorem q263xRead18Ok : q263xRead18.Valid 1 Sample.th :=
  (Grid.certified4352.th.slice (i:=138) (m:=1) (by decide +kernel))
def q263xInput : Cubes := ⟨⟨⟨0x040000c000000000,true⟩,⟨0x0400012000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x040001a440aaaaac,true⟩,⟨0x0400024881555559,true⟩⟩,⟨⟨0x0400008818bba7f7,true⟩,⟨0x040000bbd62e23c4,true⟩⟩⟩
def q263xContract : ContractData := ⟨⟨q263xRead1,q263xRead2⟩,⟨⟨0x0400002600000000,true⟩,⟨q263xRead3,q263xRead4⟩⟩,⟨⟨0x0400000770000000,true⟩,⟨q263xRead5,q263xRead6⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q263xRead7,q263xRead8⟩,⟨⟨q263xRead9,⟨q263xRead10,q263xRead11⟩⟩,⟨q263xRead12,⟨q263xRead13,q263xRead14⟩⟩⟩,⟨q263xRead15,q263xRead16⟩,⟨q263xRead17,q263xRead18⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x040001372ed5328e⟩,⟨0x040000701f47647f,0x0400009bf1bdedba⟩,⟨0x0400000000000000,true⟩,⟨0x0400010ac84715b7,true⟩⟩⟩
theorem q263xContractValid : q263xContract.Valid 1 := ⟨⟨q263xRead1Ok,q263xRead2Ok⟩,⟨q263xRead3Ok,q263xRead4Ok⟩,⟨q263xRead5Ok,q263xRead6Ok⟩,⟨q263xRead7Ok,q263xRead8Ok⟩,⟨⟨q263xRead9Ok,⟨q263xRead10Ok,q263xRead11Ok⟩⟩,⟨q263xRead12Ok,⟨q263xRead13Ok,q263xRead14Ok⟩⟩⟩,⟨q263xRead15Ok,q263xRead16Ok⟩,⟨q263xRead17Ok,q263xRead18Ok⟩⟩
theorem q263xCheck : Quick.ContractData.empty q263xContract 1 .long q263xInput = true := by decide +kernel
theorem q263xDone  : Solved p13 .long 82 1 q263xInput := Quick.empty q263xContractValid q263xCheck
end FreeOrder.FullInfo.Packed.GenLong13

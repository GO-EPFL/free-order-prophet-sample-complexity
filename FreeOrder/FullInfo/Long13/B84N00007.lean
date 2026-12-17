import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page03
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page01
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q313xRead1 : Source := (Grid.page1536.discount.slice 0 1)
private theorem q313xRead1Ok : q313xRead1.Valid 1 Sample.v :=
  (Grid.verified1536.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q313xRead2 : Source := (Grid.page3072.discount.slice 0 1)
private theorem q313xRead2Ok : q313xRead2.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q313xRead3 : Source := (Grid.page0.discount.slice 15 1)
private theorem q313xRead3Ok : q313xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=15) (m:=1) (by decide +kernel))
private def q313xRead4 : Source := (Grid.page0.discount.slice 16 1)
private theorem q313xRead4Ok : q313xRead4.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=16) (m:=1) (by decide +kernel))
private def q313xRead5 : Source := (Grid.page0.discount.slice 0 1)
private theorem q313xRead5Ok : q313xRead5.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q313xRead6 : Source := (Grid.page0.discount.slice 1 1)
private theorem q313xRead6Ok : q313xRead6.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q313xRead7 : Source := (Grid.page1024.discount.slice 81 1)
private theorem q313xRead7Ok : q313xRead7.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=81) (m:=1) (by decide +kernel))
private def q313xRead8 : Source := (Grid.aux1792.phi.slice 174 1)
private theorem q313xRead8Ok : q313xRead8.Valid 1 Sample.phi :=
  (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel))
private def q313xRead9 : Source := (Grid.aux1792.dphi.slice 174 1)
private theorem q313xRead9Ok : q313xRead9.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel))
private def q313xRead10 : Source := (Grid.aux1792.dphi.slice 175 1)
private theorem q313xRead10Ok : q313xRead10.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel))
private def q313xRead11 : Source := (Grid.aux3072.phi.slice 0 1)
private theorem q313xRead11Ok : q313xRead11.Valid 1 Sample.phi :=
  (Grid.certified3072.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q313xRead12 : Source := (Grid.aux3072.dphi.slice 0 1)
private theorem q313xRead12Ok : q313xRead12.Valid 1 Sample.dphi :=
  (Grid.certified3072.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q313xRead13 : Source := (Grid.aux3072.dphi.slice 1 1)
private theorem q313xRead13Ok : q313xRead13.Valid 1 Sample.dphi :=
  (Grid.certified3072.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q313xRead14 : Source := (Grid.aux1792.sinc.slice 174 1)
private theorem q313xRead14Ok : q313xRead14.Valid 1 Sample.sinc :=
  (Grid.certified1792.sinc.slice (i:=174) (m:=1) (by decide +kernel))
private def q313xRead15 : Source := (Grid.aux3072.sinc.slice 1 1)
private theorem q313xRead15Ok : q313xRead15.Valid 1 Sample.sinc :=
  (Grid.certified3072.sinc.slice (i:=1) (m:=1) (by decide +kernel))
private def q313xRead16 : Source := (Grid.aux1792.th.slice 174 1)
private theorem q313xRead16Ok : q313xRead16.Valid 1 Sample.th :=
  (Grid.certified1792.th.slice (i:=174) (m:=1) (by decide +kernel))
private def q313xRead17 : Source := (Grid.aux3072.th.slice 1 1)
private theorem q313xRead17Ok : q313xRead17.Valid 1 Sample.th :=
  (Grid.certified3072.th.slice (i:=1) (m:=1) (by decide +kernel))
def q313xInput : Cubes := ⟨⟨⟨0x0400006000000000,true⟩,⟨0x040000c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400019000000002,true⟩⟩,⟨⟨0x0400002247f3a6ad,true⟩,⟨0x0400006737124f67,true⟩⟩⟩
def q313xContract : ContractData := ⟨⟨q313xRead1,q313xRead2⟩,⟨⟨0x04000000f0000000,true⟩,⟨q313xRead3,q313xRead4⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q313xRead5,q313xRead6⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q313xRead5,q313xRead7⟩,⟨⟨q313xRead8,⟨q313xRead9,q313xRead10⟩⟩,⟨q313xRead11,⟨q313xRead12,q313xRead13⟩⟩⟩,⟨q313xRead14,q313xRead15⟩,⟨q313xRead16,q313xRead17⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x0400012e7315e549⟩,⟨0x040000a3d70a3d6f,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040000e02415f59c,true⟩⟩⟩
theorem q313xContractValid : q313xContract.Valid 1 := ⟨⟨q313xRead1Ok,q313xRead2Ok⟩,⟨q313xRead3Ok,q313xRead4Ok⟩,⟨q313xRead5Ok,q313xRead6Ok⟩,⟨q313xRead5Ok,q313xRead7Ok⟩,⟨⟨q313xRead8Ok,⟨q313xRead9Ok,q313xRead10Ok⟩⟩,⟨q313xRead11Ok,⟨q313xRead12Ok,q313xRead13Ok⟩⟩⟩,⟨q313xRead14Ok,q313xRead15Ok⟩,⟨q313xRead16Ok,q313xRead17Ok⟩⟩
def q313xLeft : Cubes := ⟨⟨⟨0x0400006000000000,true⟩,⟨0x040000c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x0400009999999999,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400019000000002,true⟩⟩,⟨⟨0x0400002247f3a6ad,true⟩,⟨0x0400006737124f67,true⟩⟩⟩
def q313xRight : Cubes := ⟨⟨⟨0x0400006000000000,true⟩,⟨0x040000c000000000,true⟩⟩,⟨⟨0x0400009999999999,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400019000000002,true⟩⟩,⟨⟨0x0400002247f3a6ad,true⟩,⟨0x0400006737124f67,true⟩⟩⟩
theorem q313xCheck : Quick.ContractData.branchTo q313xContract 1 .long q313xInput .a ⟨0x0400005c28f5c290,true⟩ ⟨0x0400008000000002,true⟩ q313xLeft q313xRight = true := by decide +kernel
theorem q313xDone (hl : Solved p13 .long 83 1 q313xLeft) (hr : Solved p13 .long 83 1 q313xRight) : Solved p13 .long 84 1 q313xInput := Quick.branchTo q313xContractValid q313xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13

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
private def q325xRead1 : Source := (Grid.page0.discount.slice 0 1)
private theorem q325xRead1Ok : q325xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q325xRead2 : Source := (Grid.page3072.discount.slice 0 1)
private theorem q325xRead2Ok : q325xRead2.Valid 1 Sample.v :=
  (Grid.verified3072.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q325xRead3 : Source := (Grid.page0.discount.slice 1 1)
private theorem q325xRead3Ok : q325xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q325xRead4 : Source := (Grid.page1024.discount.slice 81 1)
private theorem q325xRead4Ok : q325xRead4.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=81) (m:=1) (by decide +kernel))
private def q325xRead5 : Source := (Grid.aux1792.phi.slice 174 1)
private theorem q325xRead5Ok : q325xRead5.Valid 1 Sample.phi :=
  (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel))
private def q325xRead6 : Source := (Grid.aux1792.dphi.slice 174 1)
private theorem q325xRead6Ok : q325xRead6.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel))
private def q325xRead7 : Source := (Grid.aux1792.dphi.slice 175 1)
private theorem q325xRead7Ok : q325xRead7.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel))
private def q325xRead8 : Source := (Grid.aux3072.phi.slice 0 1)
private theorem q325xRead8Ok : q325xRead8.Valid 1 Sample.phi :=
  (Grid.certified3072.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q325xRead9 : Source := (Grid.aux3072.dphi.slice 0 1)
private theorem q325xRead9Ok : q325xRead9.Valid 1 Sample.dphi :=
  (Grid.certified3072.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q325xRead10 : Source := (Grid.aux3072.dphi.slice 1 1)
private theorem q325xRead10Ok : q325xRead10.Valid 1 Sample.dphi :=
  (Grid.certified3072.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q325xRead11 : Source := (Grid.aux1792.sinc.slice 174 1)
private theorem q325xRead11Ok : q325xRead11.Valid 1 Sample.sinc :=
  (Grid.certified1792.sinc.slice (i:=174) (m:=1) (by decide +kernel))
private def q325xRead12 : Source := (Grid.aux3072.sinc.slice 1 1)
private theorem q325xRead12Ok : q325xRead12.Valid 1 Sample.sinc :=
  (Grid.certified3072.sinc.slice (i:=1) (m:=1) (by decide +kernel))
private def q325xRead13 : Source := (Grid.aux1792.th.slice 174 1)
private theorem q325xRead13Ok : q325xRead13.Valid 1 Sample.th :=
  (Grid.certified1792.th.slice (i:=174) (m:=1) (by decide +kernel))
private def q325xRead14 : Source := (Grid.aux3072.th.slice 1 1)
private theorem q325xRead14Ok : q325xRead14.Valid 1 Sample.th :=
  (Grid.certified3072.th.slice (i:=1) (m:=1) (by decide +kernel))
def q325xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x040000c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400032000000004,true⟩⟩,⟨⟨0x0400001031774fef,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q325xContract : ContractData := ⟨⟨q325xRead1,q325xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q325xRead1,q325xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q325xRead1,q325xRead3⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q325xRead1,q325xRead4⟩,⟨⟨q325xRead5,⟨q325xRead6,q325xRead7⟩⟩,⟨q325xRead8,⟨q325xRead9,q325xRead10⟩⟩⟩,⟨q325xRead11,q325xRead12⟩,⟨q325xRead13,q325xRead14⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x0400012e7315e549⟩,⟨0x040000a3d70a3d6f,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040000e02415f59c,true⟩⟩⟩
theorem q325xContractValid : q325xContract.Valid 1 := ⟨⟨q325xRead1Ok,q325xRead2Ok⟩,⟨q325xRead1Ok,q325xRead3Ok⟩,⟨q325xRead1Ok,q325xRead3Ok⟩,⟨q325xRead1Ok,q325xRead4Ok⟩,⟨⟨q325xRead5Ok,⟨q325xRead6Ok,q325xRead7Ok⟩⟩,⟨q325xRead8Ok,⟨q325xRead9Ok,q325xRead10Ok⟩⟩⟩,⟨q325xRead11Ok,q325xRead12Ok⟩,⟨q325xRead13Ok,q325xRead14Ok⟩⟩
def q325xLeft : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400006000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400019000000002,true⟩⟩,⟨⟨0x0400002247f3a6ad,true⟩,⟨0x0400006737124f67,true⟩⟩⟩
def q325xRight : Cubes := ⟨⟨⟨0x0400006000000000,true⟩,⟨0x040000c000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400019000000002,true⟩⟩,⟨⟨0x0400002247f3a6ad,true⟩,⟨0x0400006737124f67,true⟩⟩⟩
theorem q325xCheck : Quick.ContractData.branchTo q325xContract 1 .long q325xInput .r ⟨0x0400005c28f5c290,true⟩ ⟨0x0400008000000002,true⟩ q325xLeft q325xRight = true := by decide +kernel
theorem q325xDone (hl : Solved p13 .long 84 1 q325xLeft) (hr : Solved p13 .long 84 1 q325xRight) : Solved p13 .long 85 1 q325xInput := Quick.branchTo q325xContractValid q325xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13

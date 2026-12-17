import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.HighGrid.Tile49152
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q351xRead1 : Source := (Grid.page0.discount.slice 0 1)
private theorem q351xRead1Ok : q351xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q351xRead2 : Source := (Grid.page49152.discount.slice 0 1)
private theorem q351xRead2Ok : q351xRead2.Valid 1 Sample.v :=
  (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q351xRead3 : Source := (Grid.page0.discount.slice 1 1)
private theorem q351xRead3Ok : q351xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q351xRead4 : Source := (Grid.page47104.discount.slice 81 1)
private theorem q351xRead4Ok : q351xRead4.Valid 1 Sample.v :=
  (Grid.verified47104.1.slice (i:=81) (m:=1) (by decide +kernel))
private def q351xRead5 : Source := (Grid.aux1792.phi.slice 174 1)
private theorem q351xRead5Ok : q351xRead5.Valid 1 Sample.phi :=
  (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel))
private def q351xRead6 : Source := (Grid.aux1792.dphi.slice 174 1)
private theorem q351xRead6Ok : q351xRead6.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel))
private def q351xRead7 : Source := (Grid.aux1792.dphi.slice 175 1)
private theorem q351xRead7Ok : q351xRead7.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel))
private def q351xRead8 : Source := (Grid.aux49152.phi.slice 0 1)
private theorem q351xRead8Ok : q351xRead8.Valid 1 Sample.phi :=
  (Grid.certified49152.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q351xRead9 : Source := (Grid.aux49152.dphi.slice 0 1)
private theorem q351xRead9Ok : q351xRead9.Valid 1 Sample.dphi :=
  (Grid.certified49152.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q351xRead10 : Source := (Grid.aux49152.dphi.slice 1 1)
private theorem q351xRead10Ok : q351xRead10.Valid 1 Sample.dphi :=
  (Grid.certified49152.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q351xRead11 : Source := (Grid.aux1792.sinc.slice 174 1)
private theorem q351xRead11Ok : q351xRead11.Valid 1 Sample.sinc :=
  (Grid.certified1792.sinc.slice (i:=174) (m:=1) (by decide +kernel))
private def q351xRead12 : Source := (Grid.aux49152.sinc.slice 1 1)
private theorem q351xRead12Ok : q351xRead12.Valid 1 Sample.sinc :=
  (Grid.certified49152.sinc.slice (i:=1) (m:=1) (by decide +kernel))
private def q351xRead13 : Source := (Grid.aux1792.th.slice 174 1)
private theorem q351xRead13Ok : q351xRead13.Valid 1 Sample.th :=
  (Grid.certified1792.th.slice (i:=174) (m:=1) (by decide +kernel))
private def q351xRead14 : Source := (Grid.aux49152.th.slice 1 1)
private theorem q351xRead14Ok : q351xRead14.Valid 1 Sample.th :=
  (Grid.certified49152.th.slice (i:=1) (m:=1) (by decide +kernel))
def q351xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x04000c0000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400320000000040,true⟩⟩,⟨⟨0x040000000000000b,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q351xContract : ContractData := ⟨⟨q351xRead1,q351xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q351xRead1,q351xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q351xRead1,q351xRead3⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q351xRead1,q351xRead4⟩,⟨⟨q351xRead5,⟨q351xRead6,q351xRead7⟩⟩,⟨q351xRead8,⟨q351xRead9,q351xRead10⟩⟩⟩,⟨q351xRead11,q351xRead12⟩,⟨q351xRead13,q351xRead14⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x0400021553fa468d⟩,⟨0x0400000a3d70a3d6,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040003809057d66e,true⟩⟩⟩
theorem q351xContractValid : q351xContract.Valid 1 := ⟨⟨q351xRead1Ok,q351xRead2Ok⟩,⟨q351xRead1Ok,q351xRead3Ok⟩,⟨q351xRead1Ok,q351xRead3Ok⟩,⟨q351xRead1Ok,q351xRead4Ok⟩,⟨⟨q351xRead5Ok,⟨q351xRead6Ok,q351xRead7Ok⟩⟩,⟨q351xRead8Ok,⟨q351xRead9Ok,q351xRead10Ok⟩⟩⟩,⟨q351xRead11Ok,q351xRead12Ok⟩,⟨q351xRead13Ok,q351xRead14Ok⟩⟩
def q351xLeft : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400060000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400190000000020,true⟩⟩,⟨⟨0x04000000001d3906,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q351xRight : Cubes := ⟨⟨⟨0x0400060000000000,true⟩,⟨0x04000c0000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400190000000020,true⟩⟩,⟨⟨0x04000000001d3906,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q351xCheck : Quick.ContractData.branchTo q351xContract 1 .long q351xInput .r ⟨0x040000f5c28f5c29,true⟩ ⟨0x0400008000000002,true⟩ q351xLeft q351xRight = true := by decide +kernel
theorem q351xDone (hl : Solved p13 .long 88 1 q351xLeft) (hr : Solved p13 .long 88 1 q351xRight) : Solved p13 .long 89 1 q351xInput := Quick.branchTo q351xContractValid q351xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13

import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.HighGrid.Tile49152
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q657xRead1 : Source := (Grid.page0.discount.slice 0 1)
private theorem q657xRead1Ok : q657xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q657xRead2 : Source := (Grid.page49152.discount.slice 0 1)
private theorem q657xRead2Ok : q657xRead2.Valid 1 Sample.v :=
  (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q657xRead3 : Source := (Grid.page0.discount.slice 1 1)
private theorem q657xRead3Ok : q657xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q657xRead4 : Source := (Grid.page47104.discount.slice 81 1)
private theorem q657xRead4Ok : q657xRead4.Valid 1 Sample.v :=
  (Grid.verified47104.1.slice (i:=81) (m:=1) (by decide +kernel))
private def q657xRead5 : Source := (Grid.aux1792.phi.slice 174 1)
private theorem q657xRead5Ok : q657xRead5.Valid 1 Sample.phi :=
  (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel))
private def q657xRead6 : Source := (Grid.aux1792.dphi.slice 174 1)
private theorem q657xRead6Ok : q657xRead6.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel))
private def q657xRead7 : Source := (Grid.aux1792.dphi.slice 175 1)
private theorem q657xRead7Ok : q657xRead7.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel))
private def q657xRead8 : Source := (Grid.aux49152.phi.slice 0 1)
private theorem q657xRead8Ok : q657xRead8.Valid 1 Sample.phi :=
  (Grid.certified49152.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q657xRead9 : Source := (Grid.aux49152.dphi.slice 0 1)
private theorem q657xRead9Ok : q657xRead9.Valid 1 Sample.dphi :=
  (Grid.certified49152.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q657xRead10 : Source := (Grid.aux49152.dphi.slice 1 1)
private theorem q657xRead10Ok : q657xRead10.Valid 1 Sample.dphi :=
  (Grid.certified49152.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q657xRead11 : Source := (Grid.aux1792.sinc.slice 174 1)
private theorem q657xRead11Ok : q657xRead11.Valid 1 Sample.sinc :=
  (Grid.certified1792.sinc.slice (i:=174) (m:=1) (by decide +kernel))
private def q657xRead12 : Source := (Grid.aux49152.sinc.slice 1 1)
private theorem q657xRead12Ok : q657xRead12.Valid 1 Sample.sinc :=
  (Grid.certified49152.sinc.slice (i:=1) (m:=1) (by decide +kernel))
private def q657xRead13 : Source := (Grid.aux1792.th.slice 174 1)
private theorem q657xRead13Ok : q657xRead13.Valid 1 Sample.th :=
  (Grid.certified1792.th.slice (i:=174) (m:=1) (by decide +kernel))
private def q657xRead14 : Source := (Grid.aux49152.th.slice 1 1)
private theorem q657xRead14Ok : q657xRead14.Valid 1 Sample.th :=
  (Grid.certified49152.th.slice (i:=1) (m:=1) (by decide +kernel))
def q657xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x04000c0000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400320000000040,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040004f3eec835e6,true⟩⟩⟩
def q657xContract : ContractData := ⟨⟨q657xRead1,q657xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q657xRead1,q657xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q657xRead1,q657xRead3⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q657xRead1,q657xRead4⟩,⟨⟨q657xRead5,⟨q657xRead6,q657xRead7⟩⟩,⟨q657xRead8,⟨q657xRead9,q657xRead10⟩⟩⟩,⟨q657xRead11,q657xRead12⟩,⟨q657xRead13,q657xRead14⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x0400021553fa468d⟩,⟨0x0400000a3d70a3d6,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040003809057d66e,true⟩⟩⟩
theorem q657xContractValid : q657xContract.Valid 1 := ⟨⟨q657xRead1Ok,q657xRead2Ok⟩,⟨q657xRead1Ok,q657xRead3Ok⟩,⟨q657xRead1Ok,q657xRead3Ok⟩,⟨q657xRead1Ok,q657xRead4Ok⟩,⟨⟨q657xRead5Ok,⟨q657xRead6Ok,q657xRead7Ok⟩⟩,⟨q657xRead8Ok,⟨q657xRead9Ok,q657xRead10Ok⟩⟩⟩,⟨q657xRead11Ok,q657xRead12Ok⟩,⟨q657xRead13Ok,q657xRead14Ok⟩⟩
def q657xLeft : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400060000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400190000000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040003808ff0c13f,true⟩⟩⟩
def q657xRight : Cubes := ⟨⟨⟨0x0400060000000000,true⟩,⟨0x04000c0000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400190000000020,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040003808ff0c13f,true⟩⟩⟩
theorem q657xCheck : q657xContract.branchTo 1 .post q657xInput .r ⟨0x040000f5c28f5c29,true⟩ ⟨0x0400008000000002,true⟩ q657xLeft q657xRight = true := by decide +kernel
theorem q657xDone (hl : Solved p13 .post 88 1 q657xLeft) (hr : Solved p13 .post 88 1 q657xRight) : Solved p13 .post 89 1 q657xInput := q657xContractValid.branchTo q657xCheck hl hr
end FreeOrder.FullInfo.Packed.GenPost13

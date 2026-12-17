import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.HighGrid.Tile98304
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page47
import FreeOrder.FullInfo.PriceGrid.Page48
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.WideContract
import FreeOrder.FullInfo.QuickChecks
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenLong13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q356xRead1 : Source := (Grid.page0.discount.slice 0 1)
private theorem q356xRead1Ok : q356xRead1.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q356xRead2 : Source := (Grid.page98304.discount.slice 0 1)
private theorem q356xRead2Ok : q356xRead2.Valid 1 Sample.v :=
  (Grid.verified98304.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q356xRead3 : Source := (Grid.page0.discount.slice 1 1)
private theorem q356xRead3Ok : q356xRead3.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel))
private def q356xRead4 : Source := (Grid.page96256.discount.slice 81 1)
private theorem q356xRead4Ok : q356xRead4.Valid 1 Sample.v :=
  (Grid.verified96256.1.slice (i:=81) (m:=1) (by decide +kernel))
private def q356xRead5 : Source := (Grid.aux1792.phi.slice 174 1)
private theorem q356xRead5Ok : q356xRead5.Valid 1 Sample.phi :=
  (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel))
private def q356xRead6 : Source := (Grid.aux1792.dphi.slice 174 1)
private theorem q356xRead6Ok : q356xRead6.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel))
private def q356xRead7 : Source := (Grid.aux1792.dphi.slice 175 1)
private theorem q356xRead7Ok : q356xRead7.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel))
private def q356xRead8 : Source := (Grid.aux98304.phi.slice 0 1)
private theorem q356xRead8Ok : q356xRead8.Valid 1 Sample.phi :=
  (Grid.certified98304.phi.slice (i:=0) (m:=1) (by decide +kernel))
private def q356xRead9 : Source := (Grid.aux98304.dphi.slice 0 1)
private theorem q356xRead9Ok : q356xRead9.Valid 1 Sample.dphi :=
  (Grid.certified98304.dphi.slice (i:=0) (m:=1) (by decide +kernel))
private def q356xRead10 : Source := (Grid.aux98304.dphi.slice 1 1)
private theorem q356xRead10Ok : q356xRead10.Valid 1 Sample.dphi :=
  (Grid.certified98304.dphi.slice (i:=1) (m:=1) (by decide +kernel))
private def q356xRead11 : Source := (Grid.aux1792.sinc.slice 174 1)
private theorem q356xRead11Ok : q356xRead11.Valid 1 Sample.sinc :=
  (Grid.certified1792.sinc.slice (i:=174) (m:=1) (by decide +kernel))
private def q356xRead12 : Source := (Grid.aux98304.sinc.slice 1 1)
private theorem q356xRead12Ok : q356xRead12.Valid 1 Sample.sinc :=
  (Grid.certified98304.sinc.slice (i:=1) (m:=1) (by decide +kernel))
private def q356xRead13 : Source := (Grid.aux1792.th.slice 174 1)
private theorem q356xRead13Ok : q356xRead13.Valid 1 Sample.th :=
  (Grid.certified1792.th.slice (i:=174) (m:=1) (by decide +kernel))
private def q356xRead14 : Source := (Grid.aux98304.th.slice 1 1)
private theorem q356xRead14Ok : q356xRead14.Valid 1 Sample.th :=
  (Grid.certified98304.th.slice (i:=1) (m:=1) (by decide +kernel))
def q356xInput : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x042ee00000000000,true⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q356xContract : ContractData := ⟨⟨q356xRead1,q356xRead2⟩,⟨⟨0x0400000000000000,true⟩,⟨q356xRead1,q356xRead3⟩⟩,⟨⟨0x0400000000000000,true⟩,⟨q356xRead1,q356xRead3⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q356xRead1,q356xRead4⟩,⟨⟨q356xRead5,⟨q356xRead6,q356xRead7⟩⟩,⟨q356xRead8,⟨q356xRead9,q356xRead10⟩⟩⟩,⟨q356xRead11,q356xRead12⟩,⟨q356xRead13,q356xRead14⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x04000215555554d1⟩,⟨0x040000051eb851eb,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040004f3eec8360e,true⟩⟩⟩
theorem q356xContractValid : q356xContract.Valid 1 := ⟨⟨q356xRead1Ok,q356xRead2Ok⟩,⟨q356xRead1Ok,q356xRead3Ok⟩,⟨q356xRead1Ok,q356xRead3Ok⟩,⟨q356xRead1Ok,q356xRead4Ok⟩,⟨⟨q356xRead5Ok,⟨q356xRead6Ok,q356xRead7Ok⟩⟩,⟨q356xRead8Ok,⟨q356xRead9Ok,q356xRead10Ok⟩⟩⟩,⟨q356xRead11Ok,q356xRead12Ok⟩,⟨q356xRead13Ok,q356xRead14Ok⟩⟩
def q356xLeft : Cubes := ⟨⟨⟨0x0400000000000000,true⟩,⟨0x04000c0000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400320000000040,true⟩⟩,⟨⟨0x040000000000000b,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q356xRight : Cubes := ⟨⟨⟨0x04000c0000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400320000000040,true⟩⟩,⟨⟨0x040000000000000b,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q356xCheck : Wide.branchTo q356xContract 1 .long q356xInput .r ⟨0x040000fae147ae14,true⟩ ⟨0x0400008000000002,true⟩ q356xLeft q356xRight = true := by decide +kernel
theorem q356xDone (hl : Solved p13 .long 89 1 q356xLeft) (hr : Solved p13 .long 89 1 q356xRight) : Solved p13 .long 90 1 q356xInput := Wide.branchTo_correct q356xContractValid q356xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13

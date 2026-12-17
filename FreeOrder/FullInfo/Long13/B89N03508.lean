import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.HighGrid.Tile97280
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page24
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
private def q353xRead1 : Source := (Grid.page49152.discount.slice 0 1)
private theorem q353xRead1Ok : q353xRead1.Valid 1 Sample.v :=
  (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q353xRead2 : Source := (Grid.page98304.discount.slice 0 1)
private theorem q353xRead2Ok : q353xRead2.Valid 1 Sample.v :=
  (Grid.verified98304.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q353xRead3 : Source := (Grid.page1024.discount.slice 315 1)
private theorem q353xRead3Ok : q353xRead3.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=315) (m:=1) (by decide +kernel))
private def q353xRead4 : Source := (Grid.page1024.discount.slice 316 1)
private theorem q353xRead4Ok : q353xRead4.Valid 1 Sample.v :=
  (Grid.verified1024.1.slice (i:=316) (m:=1) (by decide +kernel))
private def q353xRead5 : Source := (Grid.page512.discount.slice 160 1)
private theorem q353xRead5Ok : q353xRead5.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=160) (m:=1) (by decide +kernel))
private def q353xRead6 : Source := (Grid.page512.discount.slice 161 1)
private theorem q353xRead6Ok : q353xRead6.Valid 1 Sample.v :=
  (Grid.verified512.1.slice (i:=161) (m:=1) (by decide +kernel))
private def q353xRead7 : Source := (Grid.page0.discount.slice 0 1)
private theorem q353xRead7Ok : q353xRead7.Valid 1 Sample.v :=
  (Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel))
private def q353xRead8 : Source := (Grid.page96256.discount.slice 81 1)
private theorem q353xRead8Ok : q353xRead8.Valid 1 Sample.v :=
  (Grid.verified96256.1.slice (i:=81) (m:=1) (by decide +kernel))
private def q353xRead9 : Source := (Grid.aux1792.phi.slice 174 1)
private theorem q353xRead9Ok : q353xRead9.Valid 1 Sample.phi :=
  (Grid.certified1792.phi.slice (i:=174) (m:=1) (by decide +kernel))
private def q353xRead10 : Source := (Grid.aux1792.dphi.slice 174 1)
private theorem q353xRead10Ok : q353xRead10.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=174) (m:=1) (by decide +kernel))
private def q353xRead11 : Source := (Grid.aux1792.dphi.slice 175 1)
private theorem q353xRead11Ok : q353xRead11.Valid 1 Sample.dphi :=
  (Grid.certified1792.dphi.slice (i:=175) (m:=1) (by decide +kernel))
private def q353xRead12 : Source := (Grid.aux97536.phi.slice 96 1)
private theorem q353xRead12Ok : q353xRead12.Valid 1 Sample.phi :=
  (Grid.certified97536.phi.slice (i:=96) (m:=1) (by decide +kernel))
private def q353xRead13 : Source := (Grid.aux97536.dphi.slice 96 1)
private theorem q353xRead13Ok : q353xRead13.Valid 1 Sample.dphi :=
  (Grid.certified97536.dphi.slice (i:=96) (m:=1) (by decide +kernel))
private def q353xRead14 : Source := (Grid.aux97536.dphi.slice 97 1)
private theorem q353xRead14Ok : q353xRead14.Valid 1 Sample.dphi :=
  (Grid.certified97536.dphi.slice (i:=97) (m:=1) (by decide +kernel))
private def q353xRead15 : Source := (Grid.aux1792.sinc.slice 174 1)
private theorem q353xRead15Ok : q353xRead15.Valid 1 Sample.sinc :=
  (Grid.certified1792.sinc.slice (i:=174) (m:=1) (by decide +kernel))
private def q353xRead16 : Source := (Grid.aux97536.sinc.slice 97 1)
private theorem q353xRead16Ok : q353xRead16.Valid 1 Sample.sinc :=
  (Grid.certified97536.sinc.slice (i:=97) (m:=1) (by decide +kernel))
private def q353xRead17 : Source := (Grid.aux1792.th.slice 174 1)
private theorem q353xRead17Ok : q353xRead17.Valid 1 Sample.th :=
  (Grid.certified1792.th.slice (i:=174) (m:=1) (by decide +kernel))
private def q353xRead18 : Source := (Grid.aux97536.th.slice 97 1)
private theorem q353xRead18Ok : q353xRead18.Valid 1 Sample.th :=
  (Grid.certified97536.th.slice (i:=97) (m:=1) (by decide +kernel))
def q353xInput : Cubes := ⟨⟨⟨0x04000c0000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x0400320000000040,true⟩⟩,⟨⟨0x040000000000000b,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q353xContract : ContractData := ⟨⟨q353xRead1,q353xRead2⟩,⟨⟨0x04000053b0000000,true⟩,⟨q353xRead3,q353xRead4⟩⟩,⟨⟨0x0400002a00000000,true⟩,⟨q353xRead5,q353xRead6⟩⟩,⟨0x040001638e38e38d,0x0400021555555558⟩,⟨q353xRead7,q353xRead8⟩,⟨⟨q353xRead9,⟨q353xRead10,q353xRead11⟩⟩,⟨q353xRead12,⟨q353xRead13,q353xRead14⟩⟩⟩,⟨q353xRead15,q353xRead16⟩,⟨q353xRead17,q353xRead18⟩,⟨⟨0x0400010000000000,0x0400010000000000⟩,⟨0x040000b1c71c71c5,0x04000215555554d1⟩,⟨0x0400000527bdde30,0x0400010000000000⟩,⟨0x0400000000000000,true⟩,⟨0x040004ef97703aee,true⟩⟩⟩
theorem q353xContractValid : q353xContract.Valid 1 := ⟨⟨q353xRead1Ok,q353xRead2Ok⟩,⟨q353xRead3Ok,q353xRead4Ok⟩,⟨q353xRead5Ok,q353xRead6Ok⟩,⟨q353xRead7Ok,q353xRead8Ok⟩,⟨⟨q353xRead9Ok,⟨q353xRead10Ok,q353xRead11Ok⟩⟩,⟨q353xRead12Ok,⟨q353xRead13Ok,q353xRead14Ok⟩⟩⟩,⟨q353xRead15Ok,q353xRead16Ok⟩,⟨q353xRead17Ok,q353xRead18Ok⟩⟩
def q353xLeft : Cubes := ⟨⟨⟨0x04000c0000000000,true⟩,⟨0x0400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x040000000000000b,true⟩,⟨0x0400010000000000,true⟩⟩⟩
def q353xRight : Cubes := ⟨⟨⟨0x0400120000000000,true⟩,⟨0x0400180000000000,true⟩⟩,⟨⟨0x0400007ae147ae14,true⟩,⟨0x040000b851eb851f,true⟩⟩,⟨⟨0x0400010000000000,true⟩,⟨0x040031a880000040,true⟩⟩,⟨⟨0x040000000000000b,true⟩,⟨0x0400010000000000,true⟩⟩⟩
theorem q353xCheck : Wide.branchTo q353xContract 1 .long q353xInput .r ⟨0x040000fad84221cf,true⟩ ⟨0x0400008000000002,true⟩ q353xLeft q353xRight = true := by decide +kernel
theorem q353xDone (hl : Solved p13 .long 88 1 q353xLeft) (hr : Solved p13 .long 88 1 q353xRight) : Solved p13 .long 89 1 q353xInput := Wide.branchTo_correct q353xContractValid q353xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13

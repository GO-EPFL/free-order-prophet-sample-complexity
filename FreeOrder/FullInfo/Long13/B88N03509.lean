import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.HighGrid.Tile72704
import FreeOrder.FullInfo.HighGrid.Tile97280
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.PriceGrid.Page35
import FreeOrder.FullInfo.PriceGrid.Page36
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
private def q348xRead1 : Source := ((Grid.page49152.discount.slice 0 1).append 1 (Grid.page73728.discount.slice 0 1))
private theorem q348xRead1Ok : q348xRead1.Valid 2 Sample.v :=
  ((Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified73728.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q348xRead2 : Source := ((Grid.page73728.discount.slice 0 1).append 1 (Grid.page98304.discount.slice 0 1))
private theorem q348xRead2Ok : q348xRead2.Valid 2 Sample.v :=
  ((Grid.verified73728.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified98304.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q348xRead3 : Source := (Grid.page1024.discount.pull 2 0x2773b)
private theorem q348xRead3Ok : q348xRead3.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x2773b)
private def q348xRead4 : Source := (Grid.page1024.discount.pull 2 0x2793c)
private theorem q348xRead4Ok : q348xRead4.Valid 2 Sample.v :=
  (Grid.verified1024.1.pullFull 2 0x2793c)
private def q348xRead5 : Source := (Grid.page512.discount.pull 2 0x140a0)
private theorem q348xRead5Ok : q348xRead5.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x140a0)
private def q348xRead6 : Source := (Grid.page512.discount.pull 2 0x142a1)
private theorem q348xRead6Ok : q348xRead6.Valid 2 Sample.v :=
  (Grid.verified512.1.pullFull 2 0x142a1)
private def q348xRead7 : Source := (Grid.page0.discount.pull 2 0x0)
private theorem q348xRead7Ok : q348xRead7.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x0)
private def q348xRead8 : Source := ((Grid.page71680.discount.slice 81 1).append 1 (Grid.page96256.discount.slice 81 1))
private theorem q348xRead8Ok : q348xRead8.Valid 2 Sample.v :=
  ((Grid.verified71680.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified96256.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q348xRead9 : Source := (Grid.aux1792.phi.pull 2 0x15cae)
private theorem q348xRead9Ok : q348xRead9.Valid 2 Sample.phi :=
  (Grid.certified1792.phi.short 2 0x15cae (by decide +kernel))
private def q348xRead10 : Source := (Grid.aux1792.dphi.pull 2 0x15cae)
private theorem q348xRead10Ok : q348xRead10.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15cae (by decide +kernel))
private def q348xRead11 : Source := (Grid.aux1792.dphi.pull 2 0x15eaf)
private theorem q348xRead11Ok : q348xRead11.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15eaf (by decide +kernel))
private def q348xRead12 : Source := ((Grid.aux72960.phi.slice 96 1).append 1 (Grid.aux97536.phi.slice 96 1))
private theorem q348xRead12Ok : q348xRead12.Valid 2 Sample.phi :=
  ((Grid.certified72960.phi.slice (i:=96) (m:=1) (by decide +kernel)).append (Grid.certified97536.phi.slice (i:=96) (m:=1) (by decide +kernel)))
private def q348xRead13 : Source := ((Grid.aux72960.dphi.slice 96 1).append 1 (Grid.aux97536.dphi.slice 96 1))
private theorem q348xRead13Ok : q348xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified72960.dphi.slice (i:=96) (m:=1) (by decide +kernel)).append (Grid.certified97536.dphi.slice (i:=96) (m:=1) (by decide +kernel)))
private def q348xRead14 : Source := ((Grid.aux72960.dphi.slice 97 1).append 1 (Grid.aux97536.dphi.slice 97 1))
private theorem q348xRead14Ok : q348xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified72960.dphi.slice (i:=97) (m:=1) (by decide +kernel)).append (Grid.certified97536.dphi.slice (i:=97) (m:=1) (by decide +kernel)))
private def q348xRead15 : Source := (Grid.aux1792.sinc.pull 2 0x15cae)
private theorem q348xRead15Ok : q348xRead15.Valid 2 Sample.sinc :=
  (Grid.certified1792.sinc.short 2 0x15cae (by decide +kernel))
private def q348xRead16 : Source := ((Grid.aux72960.sinc.slice 97 1).append 1 (Grid.aux97536.sinc.slice 97 1))
private theorem q348xRead16Ok : q348xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified72960.sinc.slice (i:=97) (m:=1) (by decide +kernel)).append (Grid.certified97536.sinc.slice (i:=97) (m:=1) (by decide +kernel)))
private def q348xRead17 : Source := (Grid.aux1792.th.pull 2 0x15cae)
private theorem q348xRead17Ok : q348xRead17.Valid 2 Sample.th :=
  (Grid.certified1792.th.short 2 0x15cae (by decide +kernel))
private def q348xRead18 : Source := ((Grid.aux72960.th.slice 97 1).append 1 (Grid.aux97536.th.slice 97 1))
private theorem q348xRead18Ok : q348xRead18.Valid 2 Sample.th :=
  ((Grid.certified72960.th.slice (i:=97) (m:=1) (by decide +kernel)).append (Grid.certified97536.th.slice (i:=97) (m:=1) (by decide +kernel)))
def q348xInput : Cubes := ⟨⟨⟨0x0400120000000000000000000000000004000c0000000000,true⟩,⟨0x040018000000000000000000000000000400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040031a8800000400000000000000000040031a880000040,true⟩⟩,⟨⟨0x040000000000000b0000000000000000040000000000000b,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q348xContract : ContractData := ⟨⟨q348xRead1,q348xRead2⟩,⟨⟨0x04000053b0000000000000000000000004000053b0000000,true⟩,⟨q348xRead3,q348xRead4⟩⟩,⟨⟨0x0400002a0000000000000000000000000400002a00000000,true⟩,⟨q348xRead5,q348xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040002155555555800000000000000000400021555555558⟩,⟨q348xRead7,q348xRead8⟩,⟨⟨q348xRead9,⟨q348xRead10,q348xRead11⟩⟩,⟨q348xRead12,⟨q348xRead13,q348xRead14⟩⟩⟩,⟨q348xRead15,q348xRead16⟩,⟨q348xRead17,q348xRead18⟩,⟨⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000b1c71c71c50000000000000000040000b1c71c71c5,0x04000215555554d100000000000000000400021555547920⟩,⟨0x0400000527bdde30000000000000000004000006e3b3bb44,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x040004ef97703aee0000000000000000040004450bdbbb6d,true⟩⟩⟩
theorem q348xContractValid : q348xContract.Valid 2 := ⟨⟨q348xRead1Ok,q348xRead2Ok⟩,⟨q348xRead3Ok,q348xRead4Ok⟩,⟨q348xRead5Ok,q348xRead6Ok⟩,⟨q348xRead7Ok,q348xRead8Ok⟩,⟨⟨q348xRead9Ok,⟨q348xRead10Ok,q348xRead11Ok⟩⟩,⟨q348xRead12Ok,⟨q348xRead13Ok,q348xRead14Ok⟩⟩⟩,⟨q348xRead15Ok,q348xRead16Ok⟩,⟨q348xRead17Ok,q348xRead18Ok⟩⟩
def q348xLeft : Cubes := ⟨⟨⟨0x0400120000000000000000000000000004000c0000000000,true⟩,⟨0x0400150000000000000000000000000004000f0000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040031a88000004000000000000000000400252880000030,true⟩⟩,⟨⟨0x040000000000000b0000000000000000040000000000128b,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q348xRight : Cubes := ⟨⟨⟨0x0400150000000000000000000000000004000f0000000000,true⟩,⟨0x040018000000000000000000000000000400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040031a88000004000000000000000000400252880000030,true⟩⟩,⟨⟨0x040000000000000b0000000000000000040000000000128b,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
theorem q348xCheck : Wide.branchTo q348xContract 2 .long q348xInput .r ⟨0x040000fad84221cf0000000000000000040000f91c4c44bb,true⟩ ⟨0x040000800000000200000000000000000400008000000002,true⟩ q348xLeft q348xRight = true := by decide +kernel
theorem q348xDone (hl : Solved p13 .long 87 2 q348xLeft) (hr : Solved p13 .long 87 2 q348xRight) : Solved p13 .long 88 2 q348xInput := Wide.branchTo_correct q348xContractValid q348xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13

import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.HighGrid.Tile72704
import FreeOrder.FullInfo.HighGrid.Tile84992
import FreeOrder.FullInfo.HighGrid.Tile97280
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page30
import FreeOrder.FullInfo.PriceGrid.Page35
import FreeOrder.FullInfo.PriceGrid.Page36
import FreeOrder.FullInfo.PriceGrid.Page41
import FreeOrder.FullInfo.PriceGrid.Page42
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
private def q342xRead1 : Source := (((Grid.page61440.discount.slice 0 1).append 1 (Grid.page73728.discount.slice 0 1)).append 2 (Grid.page86016.discount.slice 0 1))
private theorem q342xRead1Ok : q342xRead1.Valid 3 Sample.v :=
  (((Grid.verified61440.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified73728.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified86016.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q342xRead2 : Source := (((Grid.page73728.discount.slice 0 1).append 1 (Grid.page86016.discount.slice 0 1)).append 2 (Grid.page98304.discount.slice 0 1))
private theorem q342xRead2Ok : q342xRead2.Valid 3 Sample.v :=
  (((Grid.verified73728.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified86016.1.slice (i:=0) (m:=1) (by decide +kernel))).append (Grid.verified98304.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q342xRead3 : Source := (Grid.page1024.discount.pull 3 0x4ee773b)
private theorem q342xRead3Ok : q342xRead3.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x4ee773b)
private def q342xRead4 : Source := (Grid.page1024.discount.pull 3 0x4f2793c)
private theorem q342xRead4Ok : q342xRead4.Valid 3 Sample.v :=
  (Grid.verified1024.1.pullFull 3 0x4f2793c)
private def q342xRead5 : Source := (Grid.page512.discount.pull 3 0x28140a0)
private theorem q342xRead5Ok : q342xRead5.Valid 3 Sample.v :=
  (Grid.verified512.1.pullFull 3 0x28140a0)
private def q342xRead6 : Source := (Grid.page512.discount.pull 3 0x28542a1)
private theorem q342xRead6Ok : q342xRead6.Valid 3 Sample.v :=
  (Grid.verified512.1.pullFull 3 0x28542a1)
private def q342xRead7 : Source := (Grid.page0.discount.pull 3 0x0)
private theorem q342xRead7Ok : q342xRead7.Valid 3 Sample.v :=
  (Grid.verified0.1.pullFull 3 0x0)
private def q342xRead8 : Source := (((Grid.page71680.discount.slice 81 1).append 1 (Grid.page83968.discount.slice 81 1)).append 2 (Grid.page96256.discount.slice 81 1))
private theorem q342xRead8Ok : q342xRead8.Valid 3 Sample.v :=
  (((Grid.verified71680.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified83968.1.slice (i:=81) (m:=1) (by decide +kernel))).append (Grid.verified96256.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q342xRead9 : Source := (Grid.aux1792.phi.pull 3 0x2b95cae)
private theorem q342xRead9Ok : q342xRead9.Valid 3 Sample.phi :=
  (Grid.certified1792.phi.short 3 0x2b95cae (by decide +kernel))
private def q342xRead10 : Source := (Grid.aux1792.dphi.pull 3 0x2b95cae)
private theorem q342xRead10Ok : q342xRead10.Valid 3 Sample.dphi :=
  (Grid.certified1792.dphi.short 3 0x2b95cae (by decide +kernel))
private def q342xRead11 : Source := (Grid.aux1792.dphi.pull 3 0x2bd5eaf)
private theorem q342xRead11Ok : q342xRead11.Valid 3 Sample.dphi :=
  (Grid.certified1792.dphi.short 3 0x2bd5eaf (by decide +kernel))
private def q342xRead12 : Source := (((Grid.aux72960.phi.slice 96 1).append 1 (Grid.aux85248.phi.slice 96 1)).append 2 (Grid.aux97536.phi.slice 96 1))
private theorem q342xRead12Ok : q342xRead12.Valid 3 Sample.phi :=
  (((Grid.certified72960.phi.slice (i:=96) (m:=1) (by decide +kernel)).append (Grid.certified85248.phi.slice (i:=96) (m:=1) (by decide +kernel))).append (Grid.certified97536.phi.slice (i:=96) (m:=1) (by decide +kernel)))
private def q342xRead13 : Source := (((Grid.aux72960.dphi.slice 96 1).append 1 (Grid.aux85248.dphi.slice 96 1)).append 2 (Grid.aux97536.dphi.slice 96 1))
private theorem q342xRead13Ok : q342xRead13.Valid 3 Sample.dphi :=
  (((Grid.certified72960.dphi.slice (i:=96) (m:=1) (by decide +kernel)).append (Grid.certified85248.dphi.slice (i:=96) (m:=1) (by decide +kernel))).append (Grid.certified97536.dphi.slice (i:=96) (m:=1) (by decide +kernel)))
private def q342xRead14 : Source := (((Grid.aux72960.dphi.slice 97 1).append 1 (Grid.aux85248.dphi.slice 97 1)).append 2 (Grid.aux97536.dphi.slice 97 1))
private theorem q342xRead14Ok : q342xRead14.Valid 3 Sample.dphi :=
  (((Grid.certified72960.dphi.slice (i:=97) (m:=1) (by decide +kernel)).append (Grid.certified85248.dphi.slice (i:=97) (m:=1) (by decide +kernel))).append (Grid.certified97536.dphi.slice (i:=97) (m:=1) (by decide +kernel)))
private def q342xRead15 : Source := (Grid.aux1792.sinc.pull 3 0x2b95cae)
private theorem q342xRead15Ok : q342xRead15.Valid 3 Sample.sinc :=
  (Grid.certified1792.sinc.short 3 0x2b95cae (by decide +kernel))
private def q342xRead16 : Source := (((Grid.aux72960.sinc.slice 97 1).append 1 (Grid.aux85248.sinc.slice 97 1)).append 2 (Grid.aux97536.sinc.slice 97 1))
private theorem q342xRead16Ok : q342xRead16.Valid 3 Sample.sinc :=
  (((Grid.certified72960.sinc.slice (i:=97) (m:=1) (by decide +kernel)).append (Grid.certified85248.sinc.slice (i:=97) (m:=1) (by decide +kernel))).append (Grid.certified97536.sinc.slice (i:=97) (m:=1) (by decide +kernel)))
private def q342xRead17 : Source := (Grid.aux1792.th.pull 3 0x2b95cae)
private theorem q342xRead17Ok : q342xRead17.Valid 3 Sample.th :=
  (Grid.certified1792.th.short 3 0x2b95cae (by decide +kernel))
private def q342xRead18 : Source := (((Grid.aux72960.th.slice 97 1).append 1 (Grid.aux85248.th.slice 97 1)).append 2 (Grid.aux97536.th.slice 97 1))
private theorem q342xRead18Ok : q342xRead18.Valid 3 Sample.th :=
  (((Grid.certified72960.th.slice (i:=97) (m:=1) (by decide +kernel)).append (Grid.certified85248.th.slice (i:=97) (m:=1) (by decide +kernel))).append (Grid.certified97536.th.slice (i:=97) (m:=1) (by decide +kernel)))
def q342xInput : Cubes := ⟨⟨⟨0x040015000000000000000000000000000400120000000000000000000000000004000f0000000000,true⟩,⟨0x04001800000000000000000000000000040015000000000000000000000000000400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x040031a8800000400000000000000000040031a88000004000000000000000000400252880000030,true⟩⟩,⟨⟨0x040000000000000b0000000000000000040000000000000b0000000000000000040000000000128b,true⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q342xContract : ContractData := ⟨⟨q342xRead1,q342xRead2⟩,⟨⟨0x04000053b0000000000000000000000004000053b0000000000000000000000004000053b0000000,true⟩,⟨q342xRead3,q342xRead4⟩⟩,⟨⟨0x0400002a0000000000000000000000000400002a0000000000000000000000000400002a00000000,true⟩,⟨q342xRead5,q342xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d,0x04000215555555580000000000000000040002155555555800000000000000000400021555555558⟩,⟨q342xRead7,q342xRead8⟩,⟨⟨q342xRead9,⟨q342xRead10,q342xRead11⟩⟩,⟨q342xRead12,⟨q342xRead13,q342xRead14⟩⟩⟩,⟨q342xRead15,q342xRead16⟩,⟨q342xRead17,q342xRead18⟩,⟨⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,0x04000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x040000b1c71c71c50000000000000000040000b1c71c71c50000000000000000040000b1c71c71c5,0x04000215555554d100000000000000000400021555554a6400000000000000000400021555547920⟩,⟨0x0400000527bdde30000000000000000004000005e5c2be8a000000000000000004000006e3b3bb44,0x04000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x04000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040004ef97703aee00000000000000000400049d66819cab0000000000000000040004450bdbbb6d,true⟩⟩⟩
theorem q342xContractValid : q342xContract.Valid 3 := ⟨⟨q342xRead1Ok,q342xRead2Ok⟩,⟨q342xRead3Ok,q342xRead4Ok⟩,⟨q342xRead5Ok,q342xRead6Ok⟩,⟨q342xRead7Ok,q342xRead8Ok⟩,⟨⟨q342xRead9Ok,⟨q342xRead10Ok,q342xRead11Ok⟩⟩,⟨q342xRead12Ok,⟨q342xRead13Ok,q342xRead14Ok⟩⟩⟩,⟨q342xRead15Ok,q342xRead16Ok⟩,⟨q342xRead17Ok,q342xRead18Ok⟩⟩
def q342xLeft : Cubes := ⟨⟨⟨0x040015000000000000000000000000000400120000000000000000000000000004000f0000000000,true⟩,⟨0x04001680000000000000000000000000040013800000000000000000000000000400108000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x040031a880000040000000000000000004002b688000003800000000000000000400252880000030,true⟩⟩,⟨⟨0x040000000000000b000000000000000004000000000000ec0000000000000000040000000000128b,true⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q342xRight : Cubes := ⟨⟨⟨0x04001680000000000000000000000000040013800000000000000000000000000400108000000000,true⟩,⟨0x04001800000000000000000000000000040015000000000000000000000000000400120000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x040031a880000040000000000000000004002b688000003800000000000000000400252880000030,true⟩⟩,⟨⟨0x040000000000000b000000000000000004000000000000ec0000000000000000040000000000128b,true⟩,⟨0x04000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩⟩⟩
theorem q342xCheck : Wide.branchTo q342xContract 3 .long q342xInput .r ⟨0x040000fad84221cf0000000000000000040000fa1a3d41750000000000000000040000f91c4c44bb,true⟩ ⟨0x04000080000000020000000000000000040000800000000200000000000000000400008000000002,true⟩ q342xLeft q342xRight = true := by decide +kernel
theorem q342xDone (hl : Solved p13 .long 86 3 q342xLeft) (hr : Solved p13 .long 86 3 q342xRight) : Solved p13 .long 87 3 q342xInput := Wide.branchTo_correct q342xContractValid q342xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13

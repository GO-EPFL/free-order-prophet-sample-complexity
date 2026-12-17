import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page24
import FreeOrder.FullInfo.AuxGrid.Page47
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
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
private def q346xRead1 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page24576.discount.slice 0 1))
private theorem q346xRead1Ok : q346xRead1.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q346xRead2 : Source := ((Grid.page24576.discount.slice 0 1).append 1 (Grid.page49152.discount.slice 0 1))
private theorem q346xRead2Ok : q346xRead2.Valid 2 Sample.v :=
  ((Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q346xRead3 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page1024.discount.slice 315 1))
private theorem q346xRead3Ok : q346xRead3.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=315) (m:=1) (by decide +kernel)))
private def q346xRead4 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page1024.discount.slice 316 1))
private theorem q346xRead4Ok : q346xRead4.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=316) (m:=1) (by decide +kernel)))
private def q346xRead5 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page512.discount.slice 160 1))
private theorem q346xRead5Ok : q346xRead5.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=160) (m:=1) (by decide +kernel)))
private def q346xRead6 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page512.discount.slice 161 1))
private theorem q346xRead6Ok : q346xRead6.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=161) (m:=1) (by decide +kernel)))
private def q346xRead7 : Source := (Grid.page0.discount.pull 2 0x0)
private theorem q346xRead7Ok : q346xRead7.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x0)
private def q346xRead8 : Source := ((Grid.page22528.discount.slice 81 1).append 1 (Grid.page47104.discount.slice 81 1))
private theorem q346xRead8Ok : q346xRead8.Valid 2 Sample.v :=
  ((Grid.verified22528.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified47104.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q346xRead9 : Source := (Grid.aux1792.phi.pull 2 0x15cae)
private theorem q346xRead9Ok : q346xRead9.Valid 2 Sample.phi :=
  (Grid.certified1792.phi.short 2 0x15cae (by decide +kernel))
private def q346xRead10 : Source := (Grid.aux1792.dphi.pull 2 0x15cae)
private theorem q346xRead10Ok : q346xRead10.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15cae (by decide +kernel))
private def q346xRead11 : Source := (Grid.aux1792.dphi.pull 2 0x15eaf)
private theorem q346xRead11Ok : q346xRead11.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15eaf (by decide +kernel))
private def q346xRead12 : Source := ((Grid.aux24576.phi.slice 0 1).append 1 (Grid.aux48384.phi.slice 96 1))
private theorem q346xRead12Ok : q346xRead12.Valid 2 Sample.phi :=
  ((Grid.certified24576.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified48384.phi.slice (i:=96) (m:=1) (by decide +kernel)))
private def q346xRead13 : Source := ((Grid.aux24576.dphi.slice 0 1).append 1 (Grid.aux48384.dphi.slice 96 1))
private theorem q346xRead13Ok : q346xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified24576.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified48384.dphi.slice (i:=96) (m:=1) (by decide +kernel)))
private def q346xRead14 : Source := ((Grid.aux24576.dphi.slice 1 1).append 1 (Grid.aux48384.dphi.slice 97 1))
private theorem q346xRead14Ok : q346xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified24576.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified48384.dphi.slice (i:=97) (m:=1) (by decide +kernel)))
private def q346xRead15 : Source := (Grid.aux1792.sinc.pull 2 0x15cae)
private theorem q346xRead15Ok : q346xRead15.Valid 2 Sample.sinc :=
  (Grid.certified1792.sinc.short 2 0x15cae (by decide +kernel))
private def q346xRead16 : Source := ((Grid.aux24576.sinc.slice 1 1).append 1 (Grid.aux48384.sinc.slice 97 1))
private theorem q346xRead16Ok : q346xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified24576.sinc.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified48384.sinc.slice (i:=97) (m:=1) (by decide +kernel)))
private def q346xRead17 : Source := (Grid.aux1792.th.pull 2 0x15cae)
private theorem q346xRead17Ok : q346xRead17.Valid 2 Sample.th :=
  (Grid.certified1792.th.short 2 0x15cae (by decide +kernel))
private def q346xRead18 : Source := ((Grid.aux24576.th.slice 1 1).append 1 (Grid.aux48384.th.slice 97 1))
private theorem q346xRead18Ok : q346xRead18.Valid 2 Sample.th :=
  ((Grid.certified24576.th.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified48384.th.slice (i:=97) (m:=1) (by decide +kernel)))
def q346xInput : Cubes := ⟨⟨⟨0x040006000000000000000000000000000400000000000000,true⟩,⟨0x04000c000000000000000000000000000400060000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040019000000002000000000000000000400190000000020,true⟩⟩,⟨⟨0x04000000001d3906000000000000000004000000001d3906,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q346xContract : ContractData := ⟨⟨q346xRead1,q346xRead2⟩,⟨⟨0x04000053b000000000000000000000000400000000000000,true⟩,⟨q346xRead3,q346xRead4⟩⟩,⟨⟨0x0400002a0000000000000000000000000400000000000000,true⟩,⟨q346xRead5,q346xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040002155555555800000000000000000400021555555558⟩,⟨q346xRead7,q346xRead8⟩,⟨⟨q346xRead9,⟨q346xRead10,q346xRead11⟩⟩,⟨q346xRead12,⟨q346xRead13,q346xRead14⟩⟩⟩,⟨q346xRead15,q346xRead16⟩,⟨q346xRead17,q346xRead18⟩,⟨⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000b1c71c71c50000000000000000040000b1c71c71c5,0x0400021553fa468d00000000000000000400021334957245⟩,⟨0x0400000a61c6dbd80000000000000000040000147ae147ad,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x0400037a69f4e874000000000000000004000279f7641b07,true⟩⟩⟩
theorem q346xContractValid : q346xContract.Valid 2 := ⟨⟨q346xRead1Ok,q346xRead2Ok⟩,⟨q346xRead3Ok,q346xRead4Ok⟩,⟨q346xRead5Ok,q346xRead6Ok⟩,⟨q346xRead7Ok,q346xRead8Ok⟩,⟨⟨q346xRead9Ok,⟨q346xRead10Ok,q346xRead11Ok⟩⟩,⟨q346xRead12Ok,⟨q346xRead13Ok,q346xRead14Ok⟩⟩⟩,⟨q346xRead15Ok,q346xRead16Ok⟩,⟨q346xRead17Ok,q346xRead18Ok⟩⟩
def q346xLeft : Cubes := ⟨⟨⟨0x040006000000000000000000000000000400000000000000,true⟩,⟨0x040009000000000000000000000000000400030000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040018a880000020000000000000000004000c8000000010,true⟩⟩,⟨⟨0x04000000001d39060000000000000000040000002e0d4db7,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
def q346xRight : Cubes := ⟨⟨⟨0x040009000000000000000000000000000400030000000000,true⟩,⟨0x04000c000000000000000000000000000400060000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040018a880000020000000000000000004000c8000000010,true⟩⟩,⟨⟨0x04000000001d39060000000000000000040000002e0d4db7,true⟩,⟨0x040001000000000000000000000000000400010000000000,true⟩⟩⟩
theorem q346xCheck : Quick.ContractData.branchTo q346xContract 2 .long q346xInput .r ⟨0x040000f59e3924270000000000000000040000eb851eb852,true⟩ ⟨0x040000800000000200000000000000000400008000000002,true⟩ q346xLeft q346xRight = true := by decide +kernel
theorem q346xDone (hl : Solved p13 .long 87 2 q346xLeft) (hr : Solved p13 .long 87 2 q346xRight) : Solved p13 .long 88 2 q346xInput := Quick.branchTo q346xContractValid q346xCheck hl hr
end FreeOrder.FullInfo.Packed.GenLong13

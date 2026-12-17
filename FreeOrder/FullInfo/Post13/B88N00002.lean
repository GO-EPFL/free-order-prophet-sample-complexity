import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page24
import FreeOrder.FullInfo.AuxGrid.Page47
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q649xRead1 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page24576.discount.slice 0 1))
private theorem q649xRead1Ok : q649xRead1.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q649xRead2 : Source := ((Grid.page24576.discount.slice 0 1).append 1 (Grid.page49152.discount.slice 0 1))
private theorem q649xRead2Ok : q649xRead2.Valid 2 Sample.v :=
  ((Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q649xRead3 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page1024.discount.slice 315 1))
private theorem q649xRead3Ok : q649xRead3.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=315) (m:=1) (by decide +kernel)))
private def q649xRead4 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page1024.discount.slice 316 1))
private theorem q649xRead4Ok : q649xRead4.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.slice (i:=316) (m:=1) (by decide +kernel)))
private def q649xRead5 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page512.discount.slice 160 1))
private theorem q649xRead5Ok : q649xRead5.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=160) (m:=1) (by decide +kernel)))
private def q649xRead6 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page512.discount.slice 161 1))
private theorem q649xRead6Ok : q649xRead6.Valid 2 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified512.1.slice (i:=161) (m:=1) (by decide +kernel)))
private def q649xRead7 : Source := (Grid.page0.discount.pull 2 0x0)
private theorem q649xRead7Ok : q649xRead7.Valid 2 Sample.v :=
  (Grid.verified0.1.pullFull 2 0x0)
private def q649xRead8 : Source := ((Grid.page22528.discount.slice 81 1).append 1 (Grid.page47104.discount.slice 81 1))
private theorem q649xRead8Ok : q649xRead8.Valid 2 Sample.v :=
  ((Grid.verified22528.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified47104.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q649xRead9 : Source := (Grid.aux1792.phi.pull 2 0x15cae)
private theorem q649xRead9Ok : q649xRead9.Valid 2 Sample.phi :=
  (Grid.certified1792.phi.short 2 0x15cae (by decide +kernel))
private def q649xRead10 : Source := (Grid.aux1792.dphi.pull 2 0x15cae)
private theorem q649xRead10Ok : q649xRead10.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15cae (by decide +kernel))
private def q649xRead11 : Source := (Grid.aux1792.dphi.pull 2 0x15eaf)
private theorem q649xRead11Ok : q649xRead11.Valid 2 Sample.dphi :=
  (Grid.certified1792.dphi.short 2 0x15eaf (by decide +kernel))
private def q649xRead12 : Source := ((Grid.aux24576.phi.slice 0 1).append 1 (Grid.aux48384.phi.slice 96 1))
private theorem q649xRead12Ok : q649xRead12.Valid 2 Sample.phi :=
  ((Grid.certified24576.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified48384.phi.slice (i:=96) (m:=1) (by decide +kernel)))
private def q649xRead13 : Source := ((Grid.aux24576.dphi.slice 0 1).append 1 (Grid.aux48384.dphi.slice 96 1))
private theorem q649xRead13Ok : q649xRead13.Valid 2 Sample.dphi :=
  ((Grid.certified24576.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified48384.dphi.slice (i:=96) (m:=1) (by decide +kernel)))
private def q649xRead14 : Source := ((Grid.aux24576.dphi.slice 1 1).append 1 (Grid.aux48384.dphi.slice 97 1))
private theorem q649xRead14Ok : q649xRead14.Valid 2 Sample.dphi :=
  ((Grid.certified24576.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified48384.dphi.slice (i:=97) (m:=1) (by decide +kernel)))
private def q649xRead15 : Source := (Grid.aux1792.sinc.pull 2 0x15cae)
private theorem q649xRead15Ok : q649xRead15.Valid 2 Sample.sinc :=
  (Grid.certified1792.sinc.short 2 0x15cae (by decide +kernel))
private def q649xRead16 : Source := ((Grid.aux24576.sinc.slice 1 1).append 1 (Grid.aux48384.sinc.slice 97 1))
private theorem q649xRead16Ok : q649xRead16.Valid 2 Sample.sinc :=
  ((Grid.certified24576.sinc.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified48384.sinc.slice (i:=97) (m:=1) (by decide +kernel)))
private def q649xRead17 : Source := (Grid.aux1792.th.pull 2 0x15cae)
private theorem q649xRead17Ok : q649xRead17.Valid 2 Sample.th :=
  (Grid.certified1792.th.short 2 0x15cae (by decide +kernel))
private def q649xRead18 : Source := ((Grid.aux24576.th.slice 1 1).append 1 (Grid.aux48384.th.slice 97 1))
private theorem q649xRead18Ok : q649xRead18.Valid 2 Sample.th :=
  ((Grid.certified24576.th.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified48384.th.slice (i:=97) (m:=1) (by decide +kernel)))
def q649xInput : Cubes := ⟨⟨⟨0x040006000000000000000000000000000400000000000000,true⟩,⟨0x04000c000000000000000000000000000400060000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040019000000002000000000000000000400190000000020,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040003808ff0c13f0000000000000000040003808ff0c13f,true⟩⟩⟩
def q649xContract : ContractData := ⟨⟨q649xRead1,q649xRead2⟩,⟨⟨0x04000053b000000000000000000000000400000000000000,true⟩,⟨q649xRead3,q649xRead4⟩⟩,⟨⟨0x0400002a0000000000000000000000000400000000000000,true⟩,⟨q649xRead5,q649xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d,0x040002155555555800000000000000000400021555555558⟩,⟨q649xRead7,q649xRead8⟩,⟨⟨q649xRead9,⟨q649xRead10,q649xRead11⟩⟩,⟨q649xRead12,⟨q649xRead13,q649xRead14⟩⟩⟩,⟨q649xRead15,q649xRead16⟩,⟨q649xRead17,q649xRead18⟩,⟨⟨0x040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000b1c71c71c50000000000000000040000b1c71c71c5,0x0400021553fa468d00000000000000000400021334957245⟩,⟨0x0400000a61c6dbd80000000000000000040000147ae147ad,0x040001000000000000000000000000000400010000000000⟩,⟨0x040000000000000000000000000000000400000000000000,true⟩,⟨0x0400037a69f4e874000000000000000004000279f7641b07,true⟩⟩⟩
theorem q649xContractValid : q649xContract.Valid 2 := ⟨⟨q649xRead1Ok,q649xRead2Ok⟩,⟨q649xRead3Ok,q649xRead4Ok⟩,⟨q649xRead5Ok,q649xRead6Ok⟩,⟨q649xRead7Ok,q649xRead8Ok⟩,⟨⟨q649xRead9Ok,⟨q649xRead10Ok,q649xRead11Ok⟩⟩,⟨q649xRead12Ok,⟨q649xRead13Ok,q649xRead14Ok⟩⟩⟩,⟨q649xRead15Ok,q649xRead16Ok⟩,⟨q649xRead17Ok,q649xRead18Ok⟩⟩
def q649xLeft : Cubes := ⟨⟨⟨0x040006000000000000000000000000000400000000000000,true⟩,⟨0x040009000000000000000000000000000400030000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040018a880000020000000000000000004000c8000000010,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x0400037a698dd34500000000000000000400027954f18bd6,true⟩⟩⟩
def q649xRight : Cubes := ⟨⟨⟨0x040009000000000000000000000000000400030000000000,true⟩,⟨0x04000c000000000000000000000000000400060000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x040018a880000020000000000000000004000c8000000010,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000,true⟩,⟨0x0400037a698dd34500000000000000000400027954f18bd6,true⟩⟩⟩
theorem q649xCheck : q649xContract.branchTo 2 .post q649xInput .r ⟨0x040000f59e3924270000000000000000040000eb851eb852,true⟩ ⟨0x040000800000000200000000000000000400008000000002,true⟩ q649xLeft q649xRight = true := by decide +kernel
theorem q649xDone (hl : Solved p13 .post 87 2 q649xLeft) (hr : Solved p13 .post 87 2 q649xRight) : Solved p13 .post 88 2 q649xInput := q649xContractValid.branchTo q649xCheck hl hr
end FreeOrder.FullInfo.Packed.GenPost13

import FreeOrder.FullInfo.AuxGrid.Page01
import FreeOrder.FullInfo.AuxGrid.Page12
import FreeOrder.FullInfo.AuxGrid.Page23
import FreeOrder.FullInfo.AuxGrid.Page35
import FreeOrder.FullInfo.AuxGrid.Page47
import FreeOrder.FullInfo.HighGrid.Tile60416
import FreeOrder.FullInfo.PriceGrid.Page00
import FreeOrder.FullInfo.PriceGrid.Page05
import FreeOrder.FullInfo.PriceGrid.Page06
import FreeOrder.FullInfo.PriceGrid.Page11
import FreeOrder.FullInfo.PriceGrid.Page12
import FreeOrder.FullInfo.PriceGrid.Page17
import FreeOrder.FullInfo.PriceGrid.Page18
import FreeOrder.FullInfo.PriceGrid.Page23
import FreeOrder.FullInfo.PriceGrid.Page24
import FreeOrder.FullInfo.PriceGrid.Page29
import FreeOrder.FullInfo.PriceGrid.Page30
import FreeOrder.FullInfo.ShortRead
import FreeOrder.FullInfo.PackedLeaves
import FreeOrder.Certificate.PanelData
open Cert Cert.Large
namespace FreeOrder.FullInfo.Packed.GenPost13
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
private def q637xRead1 : Source := ((((Grid.page0.discount.slice 0 1).append 1 (Grid.page12288.discount.slice 0 1)).append 2 ((Grid.page24576.discount.slice 0 1).append 1 (Grid.page36864.discount.slice 0 1))).append 4 (Grid.page49152.discount.slice 0 1))
private theorem q637xRead1Ok : q637xRead1.Valid 5 Sample.v :=
  ((((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified36864.1.slice (i:=0) (m:=1) (by decide +kernel)))).append (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q637xRead2 : Source := ((((Grid.page12288.discount.slice 0 1).append 1 (Grid.page24576.discount.slice 0 1)).append 2 ((Grid.page36864.discount.slice 0 1).append 1 (Grid.page49152.discount.slice 0 1))).append 4 (Grid.page61440.discount.slice 0 1))
private theorem q637xRead2Ok : q637xRead2.Valid 5 Sample.v :=
  ((((Grid.verified12288.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified24576.1.slice (i:=0) (m:=1) (by decide +kernel))).append ((Grid.verified36864.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified49152.1.slice (i:=0) (m:=1) (by decide +kernel)))).append (Grid.verified61440.1.slice (i:=0) (m:=1) (by decide +kernel)))
private def q637xRead3 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page1024.discount.pull 4 0x9dcee7731))
private theorem q637xRead3Ok : q637xRead3.Valid 5 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 4 0x9dcee7731))
private def q637xRead4 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page1024.discount.pull 4 0x9e4f27932))
private theorem q637xRead4Ok : q637xRead4.Valid 5 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified1024.1.pullFull 4 0x9e4f27932))
private def q637xRead5 : Source := ((Grid.page0.discount.slice 0 1).append 1 (Grid.page512.discount.pull 4 0x502814099))
private theorem q637xRead5Ok : q637xRead5.Valid 5 Sample.v :=
  ((Grid.verified0.1.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 4 0x502814099))
private def q637xRead6 : Source := ((Grid.page0.discount.slice 1 1).append 1 (Grid.page512.discount.pull 4 0x50a85429a))
private theorem q637xRead6Ok : q637xRead6.Valid 5 Sample.v :=
  ((Grid.verified0.1.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.verified512.1.pullFull 4 0x50a85429a))
private def q637xRead7 : Source := (Grid.page0.discount.pull 5 0x0)
private theorem q637xRead7Ok : q637xRead7.Valid 5 Sample.v :=
  (Grid.verified0.1.pullFull 5 0x0)
private def q637xRead8 : Source := ((((Grid.page10240.discount.slice 81 1).append 1 (Grid.page22528.discount.slice 81 1)).append 2 ((Grid.page34816.discount.slice 81 1).append 1 (Grid.page47104.discount.slice 81 1))).append 4 (Grid.page59392.discount.slice 81 1))
private theorem q637xRead8Ok : q637xRead8.Valid 5 Sample.v :=
  ((((Grid.verified10240.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified22528.1.slice (i:=81) (m:=1) (by decide +kernel))).append ((Grid.verified34816.1.slice (i:=81) (m:=1) (by decide +kernel)).append (Grid.verified47104.1.slice (i:=81) (m:=1) (by decide +kernel)))).append (Grid.verified59392.1.slice (i:=81) (m:=1) (by decide +kernel)))
private def q637xRead9 : Source := (Grid.aux1792.phi.pull 5 0xae572b95cae)
private theorem q637xRead9Ok : q637xRead9.Valid 5 Sample.phi :=
  (Grid.certified1792.phi.short 5 0xae572b95cae (by decide +kernel))
private def q637xRead10 : Source := (Grid.aux1792.dphi.pull 5 0xae572b95cae)
private theorem q637xRead10Ok : q637xRead10.Valid 5 Sample.dphi :=
  (Grid.certified1792.dphi.short 5 0xae572b95cae (by decide +kernel))
private def q637xRead11 : Source := (Grid.aux1792.dphi.pull 5 0xaf57abd5eaf)
private theorem q637xRead11Ok : q637xRead11.Valid 5 Sample.dphi :=
  (Grid.certified1792.dphi.short 5 0xaf57abd5eaf (by decide +kernel))
private def q637xRead12 : Source := ((((Grid.aux12288.phi.slice 0 1).append 1 (Grid.aux23808.phi.slice 103 1)).append 2 ((Grid.aux36096.phi.slice 96 1).append 1 (Grid.aux48384.phi.slice 96 1))).append 4 (Grid.aux60672.phi.slice 96 1))
private theorem q637xRead12Ok : q637xRead12.Valid 5 Sample.phi :=
  ((((Grid.certified12288.phi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified23808.phi.slice (i:=103) (m:=1) (by decide +kernel))).append ((Grid.certified36096.phi.slice (i:=96) (m:=1) (by decide +kernel)).append (Grid.certified48384.phi.slice (i:=96) (m:=1) (by decide +kernel)))).append (Grid.certified60672.phi.slice (i:=96) (m:=1) (by decide +kernel)))
private def q637xRead13 : Source := ((((Grid.aux12288.dphi.slice 0 1).append 1 (Grid.aux23808.dphi.slice 103 1)).append 2 ((Grid.aux36096.dphi.slice 96 1).append 1 (Grid.aux48384.dphi.slice 96 1))).append 4 (Grid.aux60672.dphi.slice 96 1))
private theorem q637xRead13Ok : q637xRead13.Valid 5 Sample.dphi :=
  ((((Grid.certified12288.dphi.slice (i:=0) (m:=1) (by decide +kernel)).append (Grid.certified23808.dphi.slice (i:=103) (m:=1) (by decide +kernel))).append ((Grid.certified36096.dphi.slice (i:=96) (m:=1) (by decide +kernel)).append (Grid.certified48384.dphi.slice (i:=96) (m:=1) (by decide +kernel)))).append (Grid.certified60672.dphi.slice (i:=96) (m:=1) (by decide +kernel)))
private def q637xRead14 : Source := ((((Grid.aux12288.dphi.slice 1 1).append 1 (Grid.aux23808.dphi.slice 104 1)).append 2 ((Grid.aux36096.dphi.slice 97 1).append 1 (Grid.aux48384.dphi.slice 97 1))).append 4 (Grid.aux60672.dphi.slice 97 1))
private theorem q637xRead14Ok : q637xRead14.Valid 5 Sample.dphi :=
  ((((Grid.certified12288.dphi.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified23808.dphi.slice (i:=104) (m:=1) (by decide +kernel))).append ((Grid.certified36096.dphi.slice (i:=97) (m:=1) (by decide +kernel)).append (Grid.certified48384.dphi.slice (i:=97) (m:=1) (by decide +kernel)))).append (Grid.certified60672.dphi.slice (i:=97) (m:=1) (by decide +kernel)))
private def q637xRead15 : Source := (Grid.aux1792.sinc.pull 5 0xae572b95cae)
private theorem q637xRead15Ok : q637xRead15.Valid 5 Sample.sinc :=
  (Grid.certified1792.sinc.short 5 0xae572b95cae (by decide +kernel))
private def q637xRead16 : Source := ((((Grid.aux12288.sinc.slice 1 1).append 1 (Grid.aux23808.sinc.slice 104 1)).append 2 ((Grid.aux36096.sinc.slice 97 1).append 1 (Grid.aux48384.sinc.slice 97 1))).append 4 (Grid.aux60672.sinc.slice 97 1))
private theorem q637xRead16Ok : q637xRead16.Valid 5 Sample.sinc :=
  ((((Grid.certified12288.sinc.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified23808.sinc.slice (i:=104) (m:=1) (by decide +kernel))).append ((Grid.certified36096.sinc.slice (i:=97) (m:=1) (by decide +kernel)).append (Grid.certified48384.sinc.slice (i:=97) (m:=1) (by decide +kernel)))).append (Grid.certified60672.sinc.slice (i:=97) (m:=1) (by decide +kernel)))
private def q637xRead17 : Source := (Grid.aux1792.th.pull 5 0xae572b95cae)
private theorem q637xRead17Ok : q637xRead17.Valid 5 Sample.th :=
  (Grid.certified1792.th.short 5 0xae572b95cae (by decide +kernel))
private def q637xRead18 : Source := ((((Grid.aux12288.th.slice 1 1).append 1 (Grid.aux23808.th.slice 104 1)).append 2 ((Grid.aux36096.th.slice 97 1).append 1 (Grid.aux48384.th.slice 97 1))).append 4 (Grid.aux60672.th.slice 97 1))
private theorem q637xRead18Ok : q637xRead18.Valid 5 Sample.th :=
  ((((Grid.certified12288.th.slice (i:=1) (m:=1) (by decide +kernel)).append (Grid.certified23808.th.slice (i:=104) (m:=1) (by decide +kernel))).append ((Grid.certified36096.th.slice (i:=97) (m:=1) (by decide +kernel)).append (Grid.certified48384.th.slice (i:=97) (m:=1) (by decide +kernel)))).append (Grid.certified60672.th.slice (i:=97) (m:=1) (by decide +kernel)))
def q637xInput : Cubes := ⟨⟨⟨0x04000c000000000000000000000000000400090000000000000000000000000004000600000000000000000000000000040003000000000000000000000000000400000000000000,true⟩,⟨0x04000f0000000000000000000000000004000c0000000000000000000000000004000900000000000000000000000000040006000000000000000000000000000400030000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x04002528800000300000000000000000040018a8800000200000000000000000040018a880000020000000000000000004000c8000000010000000000000000004000c8000000010,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x040004450bdb7a0500000000000000000400037a698dd34500000000000000000400037a698dd34500000000000000000400027954f18bd600000000000000000400027954f18bd6,true⟩⟩⟩
def q637xContract : ContractData := ⟨⟨q637xRead1,q637xRead2⟩,⟨⟨0x04000053b0000000000000000000000004000053b0000000000000000000000004000053b00000000000000000000000040000531000000000000000000000000400000000000000,true⟩,⟨q637xRead3,q637xRead4⟩⟩,⟨⟨0x0400002a0000000000000000000000000400002a0000000000000000000000000400002a000000000000000000000000040000299000000000000000000000000400000000000000,true⟩,⟨q637xRead5,q637xRead6⟩⟩,⟨0x040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d0000000000000000040001638e38e38d,0x040002155555555800000000000000000400021555555558000000000000000004000215555555580000000000000000040002155555555800000000000000000400021555555558⟩,⟨q637xRead7,q637xRead8⟩,⟨⟨q637xRead9,⟨q637xRead10,q637xRead11⟩⟩,⟨q637xRead12,⟨q637xRead13,q637xRead14⟩⟩⟩,⟨q637xRead15,q637xRead16⟩,⟨q637xRead17,q637xRead18⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x040000b1c71c71c50000000000000000040000b1c71c71c50000000000000000040000b1c71c71c50000000000000000040000b1c71c71c50000000000000000040000b1c71c71c5,0x0400021555440de800000000000000000400021553fa468d0000000000000000040002153a1bcf8e000000000000000004000213349572450000000000000000040001ed9dfa17c0⟩,⟨0x040000084857df8400000000000000000400000a61c6dbd800000000000000000400000de826e54c0000000000000000040000150cb13328000000000000000004000028f5c28f5b,0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000⟩,⟨0x040000000000000000000000000000000400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000,true⟩,⟨0x040003e4e457889d00000000000000000400037a69f4e8740000000000000000040003015667c84600000000000000000400027154905aae0000000000000000040001c0482beb37,true⟩⟩⟩
theorem q637xContractValid : q637xContract.Valid 5 := ⟨⟨q637xRead1Ok,q637xRead2Ok⟩,⟨q637xRead3Ok,q637xRead4Ok⟩,⟨q637xRead5Ok,q637xRead6Ok⟩,⟨q637xRead7Ok,q637xRead8Ok⟩,⟨⟨q637xRead9Ok,⟨q637xRead10Ok,q637xRead11Ok⟩⟩,⟨q637xRead12Ok,⟨q637xRead13Ok,q637xRead14Ok⟩⟩⟩,⟨q637xRead15Ok,q637xRead16Ok⟩,⟨q637xRead17Ok,q637xRead18Ok⟩⟩
def q637xLeft : Cubes := ⟨⟨⟨0x04000c000000000000000000000000000400090000000000000000000000000004000600000000000000000000000000040003000000000000000000000000000400000000000000,true⟩,⟨0x04000d8000000000000000000000000004000a8000000000000000000000000004000780000000000000000000000000040004800000000000000000000000000400018000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x04001ee8800000280000000000000000040018a88000002000000000000000000400126880000018000000000000000004000c296955556500000000000000000400064000000008,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x040003e4e45266c700000000000000000400037a698dd3450000000000000000040003014e514f3b000000000000000004000270b21dcb7d0000000000000000040001b389538861,true⟩⟩⟩
def q637xRight : Cubes := ⟨⟨⟨0x04000d8000000000000000000000000004000a8000000000000000000000000004000780000000000000000000000000040004800000000000000000000000000400018000000000,true⟩,⟨0x04000f0000000000000000000000000004000c0000000000000000000000000004000900000000000000000000000000040006000000000000000000000000000400030000000000,true⟩⟩,⟨⟨0x0400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae1400000000000000000400007ae147ae14,true⟩,⟨0x040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f0000000000000000040000b851eb851f,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x04001ee8800000280000000000000000040018a88000002000000000000000000400126880000018000000000000000004000c296955556500000000000000000400064000000008,true⟩⟩,⟨⟨0x040001000000000000000000000000000400010000000000000000000000000004000100000000000000000000000000040001000000000000000000000000000400010000000000,true⟩,⟨0x040003e4e45266c700000000000000000400037a698dd3450000000000000000040003014e514f3b000000000000000004000270b21dcb7d0000000000000000040001b389538861,true⟩⟩⟩
theorem q637xCheck : q637xContract.branchTo 5 .post q637xInput .r ⟨0x040000f7b7a8207b0000000000000000040000f59e3924270000000000000000040000f217d91ab30000000000000000040000eaf34eccd70000000000000000040000d70a3d70a4,true⟩ ⟨0x040000800000000200000000000000000400008000000002000000000000000004000080000000020000000000000000040000800000000200000000000000000400008000000002,true⟩ q637xLeft q637xRight = true := by decide +kernel
theorem q637xDone (hl : Solved p13 .post 86 5 q637xLeft) (hr : Solved p13 .post 86 5 q637xRight) : Solved p13 .post 87 5 q637xInput := q637xContractValid.branchTo q637xCheck hl hr
end FreeOrder.FullInfo.Packed.GenPost13
